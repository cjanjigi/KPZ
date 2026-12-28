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

For the declarations of the project the program also records the structure of each statement: its
objects, hypotheses, quantifiers and conclusions as a tree, the definitions behind the types of its
objects, and every formula as a term. scripts/reading/ turns this into the reading guides.

Usage: `lake env lean --run scripts/export-statements.lean ROOTS OUTPUT MODULE...`
where `OUTPUT` receives one JSON object per line and each line of `ROOTS` names a declaration in one of
these ways: `Full.name`; `Module:120` for the declaration at or after that line of the source;
`Module:name` for a declaration in the module whose name ends in `name`; `Module:` for the only
declaration of the module. The output starts with the declaration found for each line, or with none.

Set `EXPORT_WITHOUT_PROOFS` if the library was compiled without proofs. Axioms are then not collected.
Set `EXPORT_PART` to `i/n`, with `i` from 0 to `n - 1`, to export every `n`-th declaration only.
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
  /-- Whether proofs are available, so that the axioms of a theorem can be collected. -/
  proofs : Bool := true
  /-- Results for expressions that occur several times in one declaration. -/
  texts : Std.HashMap Expr String := {}
  chosen : Std.HashMap (Expr × Nat) (Array (Option Expr)) := {}

abbrev M := StateRefT State MetaM

def isTheorem (env : Environment) (name : Name) : Bool :=
  match env.find? name with
  | some (.thmInfo _) => true
  -- Without the private data of its module, a theorem is imported as an axiom.
  | some (.axiomInfo _) => wasOriginallyTheorem env name
  | _ => false

/-- An expression as text on one line. -/
def textOf (e : Expr) : M String := do
  if let some text := (← get).texts[e]? then return text
  let text := (← PrettyPrinter.ppExpr e).pretty 1000
  modify fun s => { s with texts := s.texts.insert e text }
  return text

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
def suppliedStructures (e : Expr) : M (Array Json) := do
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
        out := out.push (toJson (#[← textOf (← inferType arg)] ++ suppliers))
    type := body
  return out

/-- The arguments of an application as text, in the order of the parameters. A proof is recorded as
`0`: which proof it is does not matter. -/
def argumentsOf (e : Expr) : M (Array Json) :=
  e.getAppArgs.mapM fun arg => do
    if ← Meta.isProof arg then return toJson (0 : Nat)
    return toJson (← textOf arg)

/-- What a link records about an application: the declaration that implements a class operation with
its arguments, the supplied structures, and the arguments of the application itself. -/
structure Details where
  implementation : Option (Name × Array Json) := none
  structures : Array Json := #[]
  arguments : Array Json := #[]

def details (name : Name) (e : Expr) : M Details := do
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
    M Details := do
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
  -- The answer depends on the structures in scope.
  let key := (e, (← getLocalInstances).size)
  if let some known := (← get).chosen[key]? then return known
  let found ← find
  modify fun s => { s with chosen := s.chosen.insert key found }
  return found
where find := do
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

/-! ## The structure of a statement -/

/-- A name for a new variable that is not in use, as Lean's printer would show it. -/
def freshName (n : Name) (fallback : Name) : MetaM Name := do
  let n := if n.isAnonymous || n.hasMacroScopes then fallback else n
  return (← getLCtx).getUnusedName n

/-- The name of the type at the head of `e`, such as `Real` or `ENNReal`. -/
def headName? (e : Expr) : Option Name :=
  match e.consumeMData.getAppFn with
  | .const c _ => some c
  | _ => none

/-- A formula as nested arrays. The first entry says what it is:
`v` variable (with the number of the parameter, if it is one), `n` number, `s` sort, `l` function
`x ↦ e`, `a` "for all", `i` implication, `f` function type, `d` dependent function type, `w` local
definition, `j` component of a structure, `@` application of a variable, and `c` application of a
constant to its written arguments. The last entry of `c` can hold the type on which an operation of a type
class acts (`y`), the type of an exponent (`z`), the structures chosen by hand (`s`) and the arguments that Lean fills in and that no
written argument shows (`h`). An example of the last is the set in `indicatorConstLp p hs hμs c`. A proof
is `0`. -/
partial def term (e : Expr) (depth : Nat := 60) : M Json := do
  let e := e.consumeMData
  if depth == 0 then return Json.arr #["…"]
  if ← Meta.isProof e then return toJson (0 : Nat)
  let next := fun x => term x (depth - 1)
  match e with
  | .fvar id =>
    let name := (← id.getUserName).eraseMacroScopes.toString
    match (← get).parameters.idxOf? id with
    | some i => return Json.arr #["v", toJson name, toJson i]
    | none => return Json.arr #["v", toJson name]
  | .lit (.natVal n) => return Json.arr #["n", toJson (toString n)]
  | .lit (.strVal s) => return Json.arr #["n", toJson s!"\"{s}\""]
  | .sort u => return Json.arr #["s", toJson (if u.isZero then "Prop" else "Type")]
  | .lam n t b bi =>
    withLocalDecl (← freshName n `x) bi t fun x => do
      return Json.arr #["l", toJson (← x.fvarId!.getUserName).toString, ← next t, ← next (b.instantiate1 x)]
  | .forallE n t b bi =>
    let isProp ← Meta.isProp e
    if !b.hasLooseBVars then
      let tag := if isProp && (← Meta.isProp t) then "i" else if isProp then "a" else "f"
      if tag != "a" then return Json.arr #[toJson tag, ← next t, ← next b]
    withLocalDecl (← freshName n `x) bi t fun x => do
      return Json.arr #[toJson (if isProp then "a" else "d"), toJson (← x.fvarId!.getUserName).toString,
        ← next t, ← next (b.instantiate1 x)]
  | .letE n t v b _ =>
    withLetDecl (← freshName n `x) t v fun x => do
      return Json.arr #["w", toJson (← x.fvarId!.getUserName).toString, ← next v, ← next (b.instantiate1 x)]
  | .proj S i b =>
    let field := ((getStructureFields (← getEnv) S)[i]?).getD `component
    return Json.arr #["j", toJson S.toString, toJson field.toString, ← next b]
  | _ =>
    let .const c _ := e.getAppFn |
      return Json.arr #["@", ← next e.getAppFn, Json.arr (← e.getAppArgs.mapM next)]
    let args := e.getAppArgs
    if c == ``OfNat.ofNat then if let some (.lit (.natVal n)) := (args[1]? : Option Expr) then
      return Json.arr #["n", toJson (toString n)]
    let some info := (← getEnv).find? c | return Json.arr #["c", toJson c.toString, Json.arr #[]]
    let mut type := info.type
    let mut out := #[]
    let mut acts : Option Name := none
    let mut written : Array Expr := #[]
    let mut inferred : Array Expr := #[]
    for arg in args do
      if let .forallE _ d body bi := type then
        if bi.isExplicit then
          out := out.push (← next arg)
          unless ← Meta.isProof arg do written := (written.push arg).push (← inferType arg)
        else if acts.isNone && d.isSort then acts := headName? arg
        else if !d.getForallBody.isSort && !bi.isInstImplicit && !(← Meta.isProof arg) && !(← Meta.isType arg) then
          inferred := inferred.push arg
        type := body
      else out := out.push (← next arg)
    let mut extra : List (String × Json) := []
    if let some a := acts then extra := [("y", toJson a.toString)]
    if c == ``HPow.hPow then if let some b := args[1]?.bind headName? then extra := extra ++ [("z", toJson b.toString)]
    let chosen := (← chosenStructures e).filterMap id
    unless chosen.isEmpty do extra := extra ++ [("s", Json.arr (← chosen.mapM next))]
    let hidden := inferred.filter fun a => !(args.back! == a) && !written.any fun w => (w.find? (· == a)).isSome
    unless hidden.isEmpty do extra := extra ++ [("h", Json.arr (← hidden.mapM next))]
    let head := #[toJson "c", toJson c.toString, Json.arr out]
    return Json.arr (if extra.isEmpty then head else head.push (Json.mkObj extra))

/-- Whether `c` belongs to the project. -/
def isOwn (c : Name) : M Bool := do
  let env ← getEnv
  return (((env.getModuleIdxFor? c).bind fun i => env.allImportedModuleNames[i.toNat]?).map (·.getRoot)).any
    (← get).libraries.contains

/-- Visit the applications of the project's definitions and structures in the type `e`, outermost first,
with the variables bound around them in scope. Conditions are left out, except for `x ∈ S`, where `S` is
part of the type. Structures that Lean fills in are left out as well. -/
partial def forOwnParts (e : Expr) (visit : Expr → M Unit) : M Unit := do
  let e := e.consumeMData
  if e.isFVar || e.isSort || e.isLit then return
  if e.isAppOf `Membership.mem then
    if let some S := (e.getAppArgs[3]? : Option Expr) then forOwnParts S visit
    return
  match e with
  | .lam n t b bi | .forallE n t b bi =>
    forOwnParts t visit
    withLocalDecl (← freshName n `x) bi t fun x => forOwnParts (b.instantiate1 x) visit
  | .letE _ _ v b _ => forOwnParts v visit; forOwnParts (b.instantiate1 v) visit
  | .proj _ _ b => forOwnParts b visit
  | .app .. | .const .. =>
    let .const c _ := e.getAppFn | forOwnParts e.getAppFn visit
    let some info := (← getEnv).find? c | return
    let mut type := info.type
    if (type.getForallBody).isProp then return
    if ← isOwn c then visit e
    for a in e.getAppArgs do
      let .forallE _ _ body bi := type | break
      unless bi.isInstImplicit do forOwnParts a visit
      type := body
  | _ => return

/-- The definitions of the project behind a type, each with what it stands for there. For example
`GreenField Ω` stands for `Ω → GreenRatio`, and `GreenRatio` for a space of continuous functions. -/
def typeParts (type : Expr) : M (Array Json) := do
  let env ← getEnv
  let seen ← IO.mkRef (∅ : Std.HashSet String)
  let visited ← IO.mkRef (∅ : Std.HashSet Expr)
  let out ← IO.mkRef (#[] : Array Json)
  let rec visit (fuel : Nat) (e : Expr) : M Unit := do
    let fuel + 1 := fuel | return
    if (← visited.get).contains e then return
    visited.modify (·.insert e)
    let some c := headName? e | return
    -- Functions and numbers that occur in a type are not types themselves.
    let kind ← inferType e
    if kind.isForall && !kind.getForallBody.isSort || kind.isConst then return
    if (env.getProjectionFnInfo? c).isSome || (← isInstance c) || (← out.get).size ≥ 16 then return
    let key := (← PrettyPrinter.ppExpr e).pretty
    if (← seen.get).contains key then return
    seen.modify (·.insert key)
    let shown ← printExpr e
    match env.find? c with
    | some (.defnInfo _) =>
      let some value ← delta? e | return
      let value := value.headBeta
      out.modify (·.push <| Json.mkObj [("c", toJson c.toString), ("lean", shown), ("is", ← printExpr value)])
      forOwnParts value (visit fuel)
    | some (.inductInfo _) =>
      out.modify (·.push <| Json.mkObj [("c", toJson c.toString), ("lean", shown)])
    | _ => return
  forOwnParts type (visit 8)
  out.get

/-- A type as the reader sees it: its text, its formula and the definitions behind it. -/
def typeRecord (type : Expr) : M (List (String × Json)) := do
  let type := type.cleanupAnnotations
  let parts ← typeParts type
  return [("lean", ← printExpr type), ("term", ← term type)]
    ++ (if parts.isEmpty then [] else [("parts", Json.arr parts)])

/-- The structure of a proposition: quantifiers, hypotheses and connectives, down to propositions
without such structure, which are recorded with their text and their formula. -/
partial def outline (e : Expr) : M Json := do
  let e := e.consumeMData.headBeta
  let bind := fun (kind : String) (n : Name) (t b : Expr) (bi : BinderInfo) (more : List (String × Json)) => do
    withLocalDecl (← freshName n (if bi.isInstImplicit then `inst else `x)) bi t fun x => do
      let name := (← x.fvarId!.getUserName).toString
      let type ← typeRecord t
      let rest ← outline (b.instantiate1 x)
      return Json.mkObj <| [("k", toJson kind), ("n", toJson name), ("type", Json.mkObj type)] ++ more ++ [("then", rest)]
  match e with
  | .forallE n t b bi =>
    if ← Meta.isProp t then
      let condition ← outline t
      withLocalDecl (← freshName n `h) bi t fun x => do
        let name := (← x.fvarId!.getUserName).toString
        let named := if n.hasMacroScopes || n.isAnonymous then [] else [("n", toJson name)]
        return Json.mkObj <| [("k", toJson "if")] ++ named ++ [("p", condition), ("then", ← outline (b.instantiate1 x))]
    else
      bind (if bi.isInstImplicit then "structure" else "all") n t b bi
        (if bi.isExplicit || bi.isInstImplicit then [] else [("implicit", toJson true)])
  | .letE n t v b _ =>
    withLetDecl (← freshName n `x) t v fun x => do
      return Json.mkObj [("k", "let"), ("n", toJson (← x.fvarId!.getUserName).toString),
        ("value", Json.mkObj [("lean", ← printExpr v), ("term", ← term v)]), ("then", ← outline (b.instantiate1 x))]
  | _ =>
    let args := e.getAppArgs
    match headName? e, args with
    | some ``And, #[a, b] =>
      let parts := fun j => match j.getObjVal? "k", j.getObjVal? "parts" with
        | .ok (.str "and"), .ok (.arr ps) => ps
        | _, _ => #[j]
      return Json.mkObj [("k", "and"), ("parts", Json.arr (parts (← outline a) ++ parts (← outline b)))]
    | some ``Or, #[a, b] => return Json.mkObj [("k", "or"), ("parts", Json.arr #[← outline a, ← outline b])]
    | some ``Iff, #[a, b] => return Json.mkObj [("k", "iff"), ("parts", Json.arr #[← outline a, ← outline b])]
    | some ``Exists, #[_, .lam n t b bi] =>
      if ← Meta.isProp t then
        let a ← outline t
        withLocalDecl (← freshName n `h) bi t fun x => do
          return Json.mkObj [("k", "and"), ("parts", Json.arr #[a, ← outline (b.instantiate1 x)])]
      else bind "exists" n t b bi []
    | some `ExistsUnique, #[_, .lam n t b bi] => bind "unique" n t b bi []
    | some `Filter.Eventually, #[_, .lam n t b bi, filter] =>
      match headName? filter, filter.getAppArgs with
      | some `MeasureTheory.ae, fargs =>
        let μ := fargs.back!
        bind "almost" n t b bi [("measure", Json.mkObj [("lean", ← printExpr μ), ("term", ← term μ)])]
      | _, _ => bind "eventually" n t b bi [("filter", Json.mkObj [("lean", ← printExpr filter), ("term", ← term filter)])]
    | _, _ => return Json.mkObj [("k", "leaf"), ("lean", ← printExpr e), ("term", ← term e)]

/-- What a guide needs about a definition of the project: the definitions behind the types of its
arguments, and its body as an outline if it is a proposition and as a formula otherwise. -/
def guideOfDefinition (info : ConstantInfo) : M (List (String × Json)) := do
  let env ← getEnv
  let arity := info.type.getForallBinderNames.length
  let mut out := []
  let behind ← forallBoundedTelescope info.type arity fun parameters _ =>
    parameters.mapM fun p => do typeParts (← p.fvarId!.getType)
  if behind.any (!·.isEmpty) then out := out ++ [("behind", toJson (behind.map Json.arr))]
  match info with
  | .defnInfo d =>
    let value := writtenValue env d.value
    if isCompiledRecursion value then return out
    let rec rename : Expr → Expr → Expr
      | .forallE n _ tb bi, .lam m t vb _ => .lam (if n.hasMacroScopes then m else n) t (rename tb vb) bi
      | _, v => v
    let body ← lambdaBoundedTelescope (rename d.type value) arity fun parameters body => do
      modify fun s => { s with parameters := parameters.map (·.fvarId!) }
      if ← Meta.isProp body then return ("outline", ← outline body) else return ("term", ← term body)
    return out ++ [body]
  | .inductInfo d =>
    unless isStructure env info.name do return out
    let ctor ← getConstInfoCtor d.ctors.head!
    let fields ← forallBoundedTelescope ctor.type d.numParams fun parameters type => do
      modify fun s => { s with parameters := parameters.map (·.fvarId!) }
      forallTelescope type fun fields _ => fields.mapM fun field => do
        let type := (← field.fvarId!.getType).cleanupAnnotations
        if ← Meta.isProp type then return Json.mkObj [("outline", ← outline type)]
        else return Json.mkObj [("type", Json.mkObj (← typeRecord type))]
    return out ++ [("parts", Json.arr fields)]
  | _ => return out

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
  | .axiomInfo _ =>
    if wasOriginallyTheorem env info.name then return "theorem"
    return if (getOriginalConstKind? env info.name).any (· matches .axiom) then "axiom" else "hidden"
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

def exportConstant (libraries : Array Name) (proofs : Bool) (info : ConstantInfo) : M Json := do
  set ({ libraries, proofs } : State)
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
    | .thmInfo _ => if (← get).proofs then out := out ++ [("axioms", toJson ((← collectAxioms name).map Name.toString))]
    | _ => pure ()
    if ← isOwn name then
      if kind == "theorem" then out := out ++ [("outline", ← outline info.type)]
      else unless kind == "field" do out := out ++ (← guideOfDefinition info)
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


/-- The declarations that a reader finds in the source of a module, with their lines. -/
def writtenDeclarations (env : Environment) (module : Name) : CoreM (Array (Name × Nat × Nat)) := do
  let some i := env.getModuleIdx? module | return #[]
  let some data := env.header.moduleData[i.toNat]? | return #[]
  let mut out := #[]
  for name in data.constNames do
    if (env.getProjectionFnInfo? name).isSome then continue
    match env.find? name with
    | some (.ctorInfo _) | some (.recInfo _) | none => continue
    -- Notation and macros are declarations of types such as `Lean.ParserDescr`.
    | some info => if (headName? info.type.getForallBody).any (·.getRoot == `Lean) then continue
    if let some r ← findDeclarationRanges? name then
      out := out.push (name, r.range.pos.line, r.range.endPos.line)
  -- Of several constants made by one declaration, the one with the shortest name was written.
  let mut first : Std.HashMap Nat (Name × Nat × Nat) := {}
  for entry in out do
    match first[entry.2.1]? with
    | some other => if entry.1.toString.length < other.1.toString.length then first := first.insert entry.2.1 entry
    | none => first := first.insert entry.2.1 entry
  return first.toArray.map (·.2) |>.qsort fun a b => a.2.1 < b.2.1

/-- The declaration that a line of `ROOTS` names. -/
def resolveRoot (env : Environment) (line : String) : CoreM (Option Name) := do
  match line.splitOn ":" with
  | [name] => return if env.contains name.toName then some name.toName else none
  | [module, place] =>
    let written ← writtenDeclarations env module.toName
    if place.isEmpty then return if written.size == 1 then written[0]?.map (·.1) else none
    if let some n := place.toNat? then
      let at? := written.find? (fun (_, a, b) => a ≤ n && n ≤ b)
      return (at? <|> written.find? (fun (_, a, _) => n ≤ a && a ≤ n + 3)).map (·.1)
    let suffix := place.toName
    let named := written.filter fun (name, _, _) => name == suffix || suffix.isSuffixOf (privateToUserName name)
    if h : named.size = 1 then return some named[0].1
    return if written.size == 1 then written[0]?.map (·.1) else none
  | _ => return none

end ExportStatements

open ExportStatements

unsafe def main (args : List String) : IO Unit := do
  let rootsFile :: output :: modules := args
    | throw (IO.userError "Expected a file of declaration names, an output file and modules")
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let withoutProofs := (← IO.getEnv "EXPORT_WITHOUT_PROOFS").isSome
  let imports := modules.toArray.map fun module => ({ module := module.toName } : Import)
  -- Private data is needed for the bodies of definitions that a module does not expose.
  let env ← importModules imports {} (level := .private) (loadExts := true)
  let handle ← IO.FS.Handle.mk output .write
  let options : Options := ({} : Options)
    |>.setBool `pp.proofs false |>.set `pp.maxSteps (20000 : Nat) |>.setBool `pp.funBinderTypes true
    |>.set `maxRecDepth (4000 : Nat) |>.setBool `pp.tagAppFns true
  let context : Core.Context :=
    { fileName := "<export>", fileMap := default, options, maxHeartbeats := 0, maxRecDepth := 4000 }
  let prepare : CoreM Unit := do 
    for ns in openNamespaces do unless ns == `ProbabilityTheory do activateScoped ns
  let (_, start) ← prepare.toIO context { env }
  let mut roots := #[]
  for line in (← IO.FS.lines rootsFile) do
    let line := line.trimAscii.toString
    if line.isEmpty then continue
    let (found?, _) ← (resolveRoot env line).toIO context start
    handle.putStrLn (Json.mkObj [("root", toJson line), ("found", toJson (found?.map Name.toString))]).compress
    if let some name := found? then unless roots.contains name do roots := roots.push name
  let names := closure env roots
  let libraries := (roots.filterMap (moduleOf env)).map (·.getRoot)
  let (part, parts) := match ((← IO.getEnv "EXPORT_PART").getD "0/1").splitOn "/" with
    | [i, n] => (i.toNat?.getD 0, max 1 (n.toNat?.getD 1))
    | _ => (0, 1)
  let mut failures := 0
  for h : i in [0:names.size] do
    if i % parts != part then continue
    let name := names[i]
    let some info := env.find? name | continue
    let before ← IO.monoMsNow
    try
      let (json, _) ← ((exportConstant libraries (!withoutProofs) info).run' {} |>.run' {}).toIO context start
      handle.putStrLn json.compress
      let time := (← IO.monoMsNow) - before
      if time > 20000 then IO.eprintln s!"{name} took {time / 1000} seconds"
    catch error =>
      failures := failures + 1
      IO.eprintln s!"{name}: {error}"
  IO.println s!"{roots.size} roots, {names.size} declarations, {failures} failures"
  if failures > 0 then IO.Process.exit 1
