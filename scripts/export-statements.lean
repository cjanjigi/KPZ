import Lean

/-!
# Export theorem statements with every definition they depend on

For each requested declaration this program follows the constants that occur in its type, then
the constants in the bodies of the definitions among those, and so on down through Mathlib and
core Lean, until only primitive constants remain (inductive types, constructors, recursors and
axioms). Theorems used inside a definition are proofs of side conditions; they are not followed.

Every declaration is pretty-printed with links. A piece of text produced by a constant carries the
identifier of that constant, so a notation such as `∫` or `≤` links to the definition behind it.
When the constant is an operation of a type class (for example `+` or `≤`), the link also records
the declaration that the operation reduces to for the type at hand. Every link to an applied constant
also records its arguments, in the order of the constant's parameters, so that a reader can see what
each parameter of the definition stands for at that place.

Usage: `lake env lean --run scripts/export-statements.lean ROOTS OUTPUT MODULE...`
where `ROOTS` lists one declaration name per line and `OUTPUT` receives one JSON object per line.
-/

open Lean Meta PrettyPrinter Widget

namespace ExportStatements

/-- Namespaces opened while printing, so that short names are used. Their notation is switched on
as well, except that of `ProbabilityTheory`: it would print Lebesgue measure `volume` as `ℙ`. -/
def openNamespaces : List Name :=
  [`MeasureTheory, `ProbabilityTheory, `Filter, `Topology, `Set, `ENNReal, `NNReal, `Function,
   `BigOperators, `CompactlySupported]

structure State where
  /-- Links of the declaration being printed: JSON records, indexed by their serialized form. -/
  links : Array Json := #[]
  linkIndex : Std.HashMap String Nat := {}
  /-- Libraries whose own topologies, σ-algebras and similar structures are always shown. -/
  libraries : Array Name := #[]
  /-- The parameters of the definition whose body is being printed. -/
  parameters : Array FVarId := #[]

abbrev M := StateRefT State MetaM

def isTheorem (env : Environment) (name : Name) : Bool :=
  match env.find? name with
  | some (.thmInfo _) => true
  | _ => false

/-- The class whose operation `name` is, if `name` is a projection of a type class. -/
def classOfProjection? (env : Environment) (name : Name) : Option ProjectionFunctionInfo :=
  match env.getProjectionFnInfo? name with
  | some info => if info.fromClass then some info else none
  | none => none

/-- The arguments of an application that a reader sees as operands. -/
def operands (e : Expr) : MetaM (Array Expr) := do
  let .const name _ := e.getAppFn | return #[]
  let some info := (← getEnv).find? name | return #[]
  let mut type := info.type
  let mut out := #[]
  for arg in e.getAppArgs do
    if let .forallE _ _ body bi := type then
      if bi.isExplicit then out := out.push arg
      type := body
    else out := out.push arg
  return out

/-- Follow a class operation through its instances to the declaration that implements it on the same
operands. For `a + b` in `ℝ` this is the addition of real numbers. For `a - b` in `ℝ` the instance
says `a + -b`, which is another operation on other operands, so there is no such declaration and the
reader is sent to the instance instead. The result is the application of that declaration. -/
partial def implementation? (e : Expr) (fuel : Nat := 12) : MetaM (Option Expr) := do
  let .const name _ := e.getAppFn | return none
  if (classOfProjection? (← getEnv) name).isNone || fuel = 0 then return some e
  let next? ← try withDefault <| unfoldProjInst? e catch _ => pure none
  let some next := next? | return some e
  let next := next.headBeta
  let args := next.getAppArgs
  let expected ← operands e
  if args.extract (args.size - expected.size) args.size != expected then return none
  implementation? next (fuel - 1)

/-- The structures an application uses through instance arguments: for each one its type, such as
`TopologicalSpace ℝ`, and the named instances that supply it. Structures that come only from the
hypotheses of the declaration are omitted. -/
def suppliedStructures (e : Expr) : MetaM (Array Json) := do
  let mut out := #[]
  let env ← getEnv
  let .const name _ := e.getAppFn | return out
  let some info := env.find? name | return out
  let mut type := info.type
  for arg in e.getAppArgs do
    let .forallE _ _ body bi := type | break
    if bi.isInstImplicit then
      let mut suppliers := #[]
      for c in arg.getUsedConstants do
        if (env.getProjectionFnInfo? c).isNone && !isTheorem env c then
          if ← isInstance c then suppliers := suppliers.push c.toString
      unless suppliers.isEmpty do
        let shown ← PrettyPrinter.ppExpr (← inferType arg)
        out := out.push (toJson (#[shown.pretty 1000] ++ suppliers))
    type := body
  return out

/-- The arguments of an application as text, in the order of the parameters. A proof is recorded as
`0`: which proof it is does not matter. -/
def argumentsOf (e : Expr) : MetaM (Array Json) :=
  e.getAppArgs.mapM fun arg => do
    if ← Meta.isProof arg then return toJson (0 : Nat)
    return toJson ((← PrettyPrinter.ppExpr arg).pretty 1000)

/-- What a link records about an application: the declaration that implements a class operation with
its arguments, the supplied structures, and the arguments of the application itself. -/
structure Details where
  implementation : Option (Name × Array Json) := none
  structures : Array Json := #[]
  arguments : Array Json := #[]

def details (name : Name) (e : Expr) : MetaM Details := do
  let mut implementation := none
  if (classOfProjection? (← getEnv) name).isSome then
    if let some impl ← implementation? e then
      if let .const c _ := impl.getAppFn then
        if c != name && !isTheorem (← getEnv) c then
          implementation := some (c, ← argumentsOf impl)
  return { implementation, structures := ← suppliedStructures e, arguments := ← argumentsOf e }

/-- The details of the application of `name` whose bare head function is printed at `path` in `root`.
The head of an application with `n` arguments sits `n` steps along coordinate `0` below it. Since `0`
is also the coordinate of a binder's domain, ancestors are tried from the furthest one down. -/
partial def detailsAround (name : Name) (root : Expr) (path : Array Nat) :
    MetaM Details := do
  let zeros := path.toList.reverse.takeWhile (· == 0) |>.length
  for k in [0:zeros] do
    let ancestor := path.extract 0 (path.size - zeros + k)
    let found? ← viewSubexpr (SubExpr.Pos.ofArray ancestor) root (visit := fun _ app => do
      if app.isApp && app.getAppFn.isConstOf name then some <$> details name app else pure none)
    if let some found := found? then return found
  return {}

/-- The link for the piece printed at `pos` in `root`. The symbol of an operator is printed from the
bare function, so its arguments are read from the application around it. -/
def linkFor (root : Expr) (inType : Bool) (pos : SubExpr.Pos) (info : Elab.TermInfo) : M (Option Json) := do
  let e := info.expr.consumeMData
  let .const name _ := e.getAppFn | return none
  if isTheorem (← getEnv) name then return none
  let mut fields : List (String × Json) := [("c", toJson name.toString)]
  let found ← try
      if e.isConst then
        -- In a signature the type is printed at coordinate `1` of the constant.
        let path := pos.toArray
        detailsAround name root (if inType then path.extract 1 path.size else path)
      else
        withLCtx info.lctx {} do
          withLocalInstances (info.lctx.decls.toList.filterMap id) do details name e
    catch err => throwError "link {name}: {err.toMessageData}"
  if let some (impl, arguments) := found.implementation then
    fields := fields ++ [("m", toJson impl.toString), ("ma", Json.arr arguments)]
  unless found.structures.isEmpty do fields := fields ++ [("i", Json.arr found.structures)]
  unless found.arguments.isEmpty do fields := fields ++ [("a", Json.arr found.arguments)]
  return some (Json.mkObj fields)

def internLink (link : Json) : M Nat := do
  let key := link.compress
  if let some i := (← get).linkIndex[key]? then return i
  let i := (← get).links.size
  modify fun s => { s with links := s.links.push link, linkIndex := s.linkIndex.insert key i }
  return i

/-- Expressions built only from registered instances, which Lean finds by itself. -/
partial def isAutomatic (e : Expr) : MetaM Bool := do
  let env ← getEnv
  let .const c _ := e.consumeMData.getAppFn | return false
  unless (← isInstance c) || (env.getProjectionFnInfo? c).any (·.fromClass) do return false
  let some info := env.find? c | return false
  let mut type := info.type
  for a in e.consumeMData.getAppArgs do
    let .forallE _ _ body bi := type | break
    if bi.isInstImplicit then unless ← isAutomatic a do return false
    type := body
  return true

/-- Whether `e` involves a structure that is a named variable, such as `m` in `(m : MeasurableSpace Ω)`
or a local definition, or one of several structures of the same type, or a structure that this
project defines. The reader has to be told which one is meant, even when Lean would find it. -/
partial def usesNamedStructure (e : Expr) : M Bool := do
  match e.consumeMData.getAppFn with
  | .fvar id =>
    let decl ← id.getDecl
    if decl.isLet || decl.binderInfo.isExplicit then return true
    let type ← instantiateMVars decl.type
    for other in ← getLCtx do
      if other.fvarId != id && (← instantiateMVars other.type) == type then return true
    return false
  | .const c _ =>
    let env ← getEnv
    let some info := env.find? c | return false
    let library? := ((env.getModuleIdxFor? c).bind fun i => env.allImportedModuleNames[i.toNat]?).map (·.getRoot)
    if library?.any (← get).libraries.contains && (env.getProjectionFnInfo? c).isNone &&
        !isTheorem env c then return true
    let mut type := info.type
    for a in e.consumeMData.getAppArgs do
      let .forallE _ _ body bi := type | break
      if bi.isInstImplicit then if ← usesNamedStructure a then return true
      type := body
    return false
  | _ => return false

/-- Whether `arg`, passed for an instance parameter, is something other than the structure Lean finds
by itself. An example is the first argument in `Measurable[m] f`. Lean's printer omits it, which
would leave out part of the mathematical content. -/
def isChosen (arg : Expr) : M Bool := do
  if !(← usesNamedStructure arg) then if ← isAutomatic arg then return false
  let type ← inferType arg
  let some className ← isClass? type | return false
  -- Decision procedures and proofs carry no mathematical content of their own.
  if className == ``Decidable || className == ``DecidableEq || className == ``DecidablePred ||
    className == ``DecidableRel then return false
  if ← Meta.isProp type then return false
  if ← usesNamedStructure arg then return true
  match ← trySynthInstance type with
  | .some found =>
    if ← withDefault <| isDefEq found arg then return false
    -- Bodies hidden by the module system can prevent the comparison. Nothing is left out for the
    -- reader when the two structures have the same description.
    return (← PrettyPrinter.ppExpr found).pretty != (← PrettyPrinter.ppExpr arg).pretty
  | _ => return true

/-- The structures of an application that were chosen by hand, as `none` or `some structure` for each
instance parameter up to the last chosen one. -/
def chosenStructures (e : Expr) : M (Array (Option Expr)) := do
  let .const name _ := e.getAppFn | return #[]
  let some info := (← getEnv).find? name | return #[]
  -- For the parts and the constructor of a structure, the structure is the subject, not a choice.
  if ((← getEnv).getProjectionFnInfo? name).isSome || info.isCtor then return #[]
  let mut type := info.type
  let mut out := #[]
  for arg in e.getAppArgs do
    let .forallE _ _ body bi := type | break
    if bi.isInstImplicit then
      out := out.push (← if ← isChosen arg then pure (some arg) else pure none)
    type := body
  while out.back? == some none do out := out.pop
  return out

/-- Whether some piece below carries a link to `name`. -/
partial def mentions (links : Array Json) (name : String) : Json → Bool
  | .arr parts =>
    ((parts[0]?.bind fun i => i.getNat?.toOption).any fun i =>
      ((links[i]?).bind fun l => (l.getObjValAs? String "c").toOption) == some name) || (parts.extract 1 parts.size).any (mentions links name)
  | _ => false

mutual

/-- Text is a string, linked text is `[link, piece, ...]`, a sequence is `[-1, piece, ...]`, a
structure chosen by hand is `[-2, piece, ...]`, and an occurrence of the parameter number `i` of the
definition being printed is `[-3, i, piece]`. -/
partial def encode (root : Expr) (inType : Bool) (infos : SubExpr.PosMap Elab.Info) :
    TaggedText (Nat × Nat) → M Json
  | .text s => return toJson s
  | .append parts => do
    return Json.arr (#[toJson (-1 : Int)] ++ (← parts.mapM (encode root inType infos)))
  | .tag (pos, _) inner => do
    let info? := match infos.get? pos with
      | some (.ofTermInfo info) => some info
      | some (.ofDelabTermInfo info) => some info.toTermInfo
      | _ => none
    let inner ← encode root inType infos inner
    let some info := info? | return inner
    if let .fvar id := info.expr.consumeMData then
      if let some i := (← get).parameters.idxOf? id then
        return Json.arr #[toJson (-3 : Int), toJson i, inner]
    let some link ← linkFor root inType pos info | return inner
    let i ← internLink link
    let e := info.expr.consumeMData
    let .const name _ := e.getAppFn | return inner
    -- An application of a named function was completed when its name was printed.
    let chosen ← if !e.isConst && mentions (← get).links name.toString inner then pure #[]
      else chosenAt root inType pos info
    let inner := if chosen.isEmpty then inner else Json.arr #[toJson (-1 : Int), inner, Json.arr (#[toJson (-2 : Int)] ++ chosen)]
    match inner with
    | .arr parts =>
      if parts[0]? == some (toJson (-1 : Int)) then return Json.arr (parts.set! 0 (toJson i))
      return Json.arr #[toJson i, inner]
    | _ => return Json.arr #[toJson i, inner]

/-- The structures chosen by hand for the application printed at `pos`, ready to be shown. -/
partial def chosenAt (root : Expr) (inType : Bool) (pos : SubExpr.Pos) (info : Elab.TermInfo) :
    M (Array Json) := do
  let print (app : Expr) : M (Array Json) := do
    let mut out := #[]
    for s in ← chosenStructures app do
      unless out.isEmpty do out := out.push (toJson ", ")
      match s with
      | none => out := out.push (toJson "_")
      | some s =>
        let shown ← PrettyPrinter.ppExprWithInfos s
        out := out.push (← encode s false shown.infos (TaggedText.prettyTagged shown.fmt (w := 1000)))
    return out
  let e := info.expr.consumeMData
  let .const name _ := e.getAppFn | return #[]
  if e.isConst then
    let path := if inType then pos.toArray.extract 1 pos.toArray.size else pos.toArray
    let zeros := path.toList.reverse.takeWhile (· == 0) |>.length
    for k in [0:zeros] do
      let found? : Option (Array Json) ←
        viewSubexpr (SubExpr.Pos.ofArray (path.extract 0 (path.size - zeros + k))) root
          (visit := fun _ app => do
            if app.isApp && app.getAppFn.isConstOf name then some <$> print app else pure none)
      if let some found := found? then return found
    return #[]
  else
    withLCtx info.lctx {} do withLocalInstances (info.lctx.decls.toList.filterMap id) do print e

end

def printed (root : Expr) (inType : Bool) (f : FormatWithInfos) : M Json :=
  encode root inType f.infos (TaggedText.prettyTagged f.fmt (w := 74))

def printSignature (name : Name) : M Json := do
  printed (← getConstInfo name).type true (← ppSignature name)

def printExpr (e : Expr) : M Json := do printed e false (← PrettyPrinter.ppExprWithInfos e)

/-- The value of a definition as its author wrote it. Mathlib's `irreducible_def` hides the value
behind an auxiliary constant `wrapped : Subtype (Eq definition)`; this recovers `definition`. -/
def writtenValue (env : Environment) (value : Expr) : Expr := Id.run do
  let rec body : Expr → Expr
    | .lam _ _ b _ => body b
    | e => e
  let wrapped? : Option (Name × List Level) := match (body value).getAppFn with
    | .proj ``Subtype 0 (.const w us) => some (w, us)
    | .const ``Subtype.val _ => match ((body value).getAppArgs[2]? : Option Expr) with
      | some (.const w us) => some (w, us)
      | _ => none
    | _ => none
  let some (w, us) := wrapped? | return value
  let some info := env.find? w | return value
  -- The type is `Subtype (Eq definition)`, so the definition is the last argument of `Eq`.
  let some predicate := (info.type.getAppArgs[1]? : Option Expr) | return value
  let some (.const c vs) := (predicate.getAppArgs[1]? : Option Expr) | return value
  let some (.defnInfo d) := env.find? c | return value
  return (d.value.instantiateLevelParams d.levelParams vs).instantiateLevelParams info.levelParams us

/-- Whether the theorem `equation` says that `name` equals `value`. -/
def confirms (equation name : Name) (value : Expr) : MetaM Bool := do
  let some info := (← getEnv).find? equation | return false
  let (_, _, statement) ← forallMetaTelescope info.type
  let some (_, lhs, rhs) := statement.eq? | return false
  unless lhs.getAppFn.isConstOf name do return false
  let value := value.instantiateLevelParams
    (← getConstInfo name).levelParams lhs.getAppFn.constLevels!
  isDefEq rhs (value.beta lhs.getAppArgs)

/-- Check a value recovered by `writtenValue` against the equation `name = value` that Mathlib proves
for it, so that a reader is never shown the body of another declaration. -/
def checkWrittenValue (name : Name) (value : Expr) : MetaM Unit := do
  for suffix in ["_def", "_def'"] do
    if ← confirms (name.appendAfter suffix) name value then return
  throwError "no theorem confirms the recovered value of {name}"

/-- A definition by recursion is shown by its defining equations. -/
def isCompiledRecursion (value : Expr) : Bool :=
  (value.find? fun e : Expr => match e with
    | .const (.str _ "brecOn") _ => true
    | .const n _ => n == ``WellFounded.fix || n == ``WellFounded.Nat.fix
    | _ => false).isSome

def equations? (name : Name) (value : Expr) : M (Option Json) := do
  unless isCompiledRecursion value do return none
  try
    let some eqs ← getEqnsFor? name | return none
    let mut out := #[]
    for eq in eqs do
      let info ← getConstInfo eq
      out := out.push (← forallTelescope info.type fun _ body => printExpr body)
    return some (Json.arr out)
  catch _ => return none

/-- The body of a definition, with the parameters named in its signature left implicit. -/
def printBody (type value : Expr) : M Json := do
  let arity := type.getForallBinderNames.length
  -- Use the parameter names and binder kinds of the signature.
  let rec rename : Expr → Expr → Expr
    | .forallE n _ tb bi, .lam m d vb _ =>
      .lam (if n.hasMacroScopes then m else n) d (rename tb vb) bi
    | _, v => v
  lambdaBoundedTelescope (rename type value) arity fun parameters body => do
    modify fun s => { s with parameters := parameters.map (·.fvarId!) }
    printExpr body

/-- The parameters of a constant: name, type and the way an argument is supplied. The kind is `e` when
it is written by the user, `i` when Lean infers it from the other arguments and `c` when Lean looks up a
structure on a type. A parameter that is a hypothesis is marked. A parameter without a name in the type
takes the one used in the body. -/
def printParameters (info : ConstantInfo) : MetaM (Array Json) := do
  let rec names : Expr → List Name
    | .lam n _ b _ => n :: names b
    | .mdata _ b => names b
    | _ => []
  let inBody := match info with
    | .defnInfo d => (names d.value).toArray
    | _ => #[]
  forallBoundedTelescope info.type info.type.getForallBinderNames.length fun parameters _ => do
    let mut out := #[]
    for h : i in [0:parameters.size] do
      let decl ← parameters[i].fvarId!.getDecl
      let named := [some decl.userName, inBody[i]?].filterMap id |>.filter fun n =>
        !n.hasMacroScopes && !n.isAnonymous
      let type := decl.type.cleanupAnnotations
      out := out.push <| Json.mkObj <|
        (named.head?.map fun n => ("n", toJson n.toString)).toList
        ++ [("t", toJson ((← PrettyPrinter.ppExpr type).pretty 1000))]
        ++ (if decl.binderInfo.isInstImplicit then [("k", toJson "c")]
            else if decl.binderInfo.isExplicit then [] else [("k", toJson "i")])
        ++ (if ← Meta.isProp type then [("p", toJson true)] else [])
    return out

def docOf (name : Name) : MetaM (List (String × Json)) := do
  match ← findDocString? (← getEnv) name with
  | some doc => return [("doc", toJson doc.trimAscii.toString)]
  | none => return []

/-- Fields of a structure or class, read from its constructor. -/
def printFields (info : InductiveVal) : M (Array Json) := do
  let env ← getEnv
  let ctor ← getConstInfoCtor info.ctors.head!
  let parents := ((getStructureInfo? env info.name).map (·.parentInfo)).getD #[]
  forallBoundedTelescope ctor.type info.numParams fun parameters type => do
    modify fun s => { s with parameters := parameters.map (·.fvarId!) }
    forallTelescope type fun fields _ => do
      let mut out := #[]
      for field in fields do
        let decl ← field.fvarId!.getDecl
        let proj := info.name ++ decl.userName.eraseMacroScopes
        let isParent := parents.any (·.projFn == proj)
        let type := decl.type.cleanupAnnotations
        let isProof ← Meta.isProp type
        out := out.push <| Json.mkObj <|
          [("name", toJson decl.userName.toString), ("type", ← printExpr type)]
          ++ (if isParent then [("parent", toJson true)] else [])
          ++ (if isProof then [("prop", toJson true)] else [])
          ++ (← docOf proj)
      return out

/-- Where a reader should be sent for a constructor or a field: the type that declares it. -/
def owner? (env : Environment) (info : ConstantInfo) : Option Name :=
  match info with
  | .ctorInfo c => some c.induct
  | .recInfo r => some r.getMajorInduct
  | _ =>
    match env.getProjectionFnInfo? info.name with
    | some p => (env.find? p.ctorName).bind fun
        | .ctorInfo c => some c.induct
        | _ => none
    | none => none

def kindOf (info : ConstantInfo) : MetaM String := do
  let env ← getEnv
  match info with
  | .thmInfo _ => return "theorem"
  | .axiomInfo _ => return "axiom"
  | .quotInfo _ => return "primitive"
  | .ctorInfo _ => return "constructor"
  | .recInfo _ => return "recursor"
  | .opaqueInfo _ => return "opaque"
  | .inductInfo _ =>
    if isClass env info.name then return "class"
    if isStructure env info.name then return "structure"
    return "inductive"
  | .defnInfo d =>
    if (env.getProjectionFnInfo? info.name).isSome then return "field"
    if ← isInstance info.name then return "instance"
    if d.hints.isAbbrev then return "abbreviation"
    return "definition"

/-- Constants that a reader needs next: those of the type and, for definitions, of the body. -/
def dependencies (env : Environment) (info : ConstantInfo) : Array Name := Id.run do
  let mut used := info.type.getUsedConstantsAsSet
  match info with
  | .defnInfo d => used := used ++ (writtenValue env d.value).getUsedConstantsAsSet
  | .opaqueInfo d => used := used ++ d.value.getUsedConstantsAsSet
  | .inductInfo d =>
    for ctor in d.ctors do
      if let some c := env.find? ctor then used := used ++ c.type.getUsedConstantsAsSet
  | _ => pure ()
  if let some owner := owner? env info then used := used.insert owner
  -- A default tactic for a field is not part of the mathematics.
  let isDefaultTactic : Name → Bool
    | .str _ s => s == "_autoParam" || s == "autoParam"
    | _ => false
  return used.toArray.filter fun n => n != info.name && !isTheorem env n && !isDefaultTactic n

def moduleOf (env : Environment) (name : Name) : Option Name :=
  (env.getModuleIdxFor? name).bind fun i => env.allImportedModuleNames[i.toNat]?

def exportConstant (libraries : Array Name) (info : ConstantInfo) : M Json := do
  set ({ libraries } : State)
  let env ← getEnv
  let name := info.name
  let kind ← kindOf info
  let mut fields : List (String × Json) := [("name", toJson name.toString), ("kind", toJson kind)]
  if let some mod := moduleOf env name then fields := fields ++ [("module", toJson mod.toString)]
  if let some r ← findDeclarationRanges? name then
    fields := fields ++ [("lines", toJson #[r.range.pos.line, r.range.endPos.line])]
  fields := fields ++ (← docOf name)
  if let some owner := owner? env info then
    fields := fields ++ [("owner", toJson owner.toString)]
  let ns := name.getPrefix
  let result ← withTheReader Core.Context (fun c => { c with
      currNamespace := ns, openDecls := openNamespaces.map (.simple · []) }) do
    let mut out : List (String × Json) := [("sig", ← printSignature name)]
    unless kind == "theorem" do
      let parameters ← printParameters info
      unless parameters.isEmpty do out := out ++ [("params", Json.arr parameters)]
    match info with
    | .defnInfo d =>
      if kind != "field" then
        if let some eqs ← equations? name d.value then out := out ++ [("eqs", eqs)]
        else
          let value := writtenValue env d.value
          if value != d.value then checkWrittenValue name value
          out := out ++ [("body", ← printBody d.type value)]
    | .inductInfo d =>
      if isStructure env name then
        out := out ++ [("fields", Json.arr (← printFields d))]
      else
        let mut ctors := #[]
        for ctor in d.ctors do
          ctors := ctors.push <| Json.mkObj <|
            [("sig", ← printSignature ctor)] ++ (← docOf ctor)
        out := out ++ [("ctors", Json.arr ctors)]
    | .thmInfo _ => out := out ++ [("axioms", toJson ((← collectAxioms name).map Name.toString))]
    | _ => pure ()
    return out
  let links := (← get).links
  return Json.mkObj <| fields ++ result ++ [("links", Json.arr links),
    ("uses", toJson ((dependencies env info).map Name.toString))]

/-- Breadth-first order from the roots, so declarations close to a statement come first. -/
def closure (env : Environment) (roots : Array Name) : Array Name := Id.run do
  let mut seen : NameSet := roots.foldl (·.insert ·) {}
  let mut queue := roots
  let mut i := 0
  while h : i < queue.size do
    if let some info := env.find? queue[i] then
      for next in dependencies env info do
        unless seen.contains next do
          seen := seen.insert next
          queue := queue.push next
    i := i + 1
  return queue

end ExportStatements

open ExportStatements

unsafe def main (args : List String) : IO Unit := do
  let rootsFile :: output :: modules := args
    | throw (IO.userError "Expected a file of declaration names, an output file and modules")
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let imports := modules.toArray.map fun module => ({ module := module.toName } : Import)
  -- Private data is needed for the bodies of definitions that a module does not expose.
  let env ← importModules imports {} (level := .private) (loadExts := true)
  let mut roots := #[]
  for line in (← IO.FS.lines rootsFile) do
    let line := line.trimAscii.toString
    if line.isEmpty then continue
    let name := line.toName
    if env.contains name then roots := roots.push name
    else throw (IO.userError s!"The imported modules do not contain {line}")
  let names := closure env roots
  let libraries := (roots.filterMap (moduleOf env)).map (·.getRoot)
  let handle ← IO.FS.Handle.mk output .write
  let options : Options := ({} : Options)
    |>.setBool `pp.proofs false |>.set `pp.maxSteps (20000 : Nat) |>.setBool `pp.funBinderTypes true
    |>.set `maxRecDepth (4000 : Nat) |>.setBool `pp.tagAppFns true
  let context : Core.Context :=
    { fileName := "<export>", fileMap := default, options, maxHeartbeats := 0, maxRecDepth := 4000 }
  let prepare : CoreM Unit := do 
    for ns in openNamespaces do unless ns == `ProbabilityTheory do activateScoped ns
  let (_, start) ← prepare.toIO context { env }
  let mut failures := 0
  for name in names do
    let some info := env.find? name | continue
    try
      let (json, _) ← ((exportConstant libraries info).run' {} |>.run' {}).toIO context start
      handle.putStrLn json.compress
    catch error =>
      failures := failures + 1
      IO.eprintln s!"{name}: {error}"
  IO.println s!"{roots.size} roots, {names.size} declarations, {failures} failures"
  if failures > 0 then IO.Process.exit 1
