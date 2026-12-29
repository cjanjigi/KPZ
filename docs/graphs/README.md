# Interactive graph and Lean guide

**[Open the interactive graph and Lean guide](https://cjanjigi.github.io/KPZ/docs/)**. This is the recommended way to read the Lean statements of a paper.

Select a result to see its Lean status, links to the declarations where available, and the recorded results it uses or is used by. The page has a searchable list and expandable sections. Arrows show selected uses in the written proofs.

The [Lean import map](https://cjanjigi.github.io/KPZ/docs/import-map.html) traces direct imports and importers for individual modules. Use it to find the implementation behind a paper result or the files that rely on a module. For results used across papers, see the [result-by-result dependencies](../dependencies.md).

| Paper | Interactive graph and Lean guide | Static map | Coverage table |
| --- | --- | --- | --- |
| The directed landscape | [Open](https://cjanjigi.github.io/KPZ/docs/?paper=directed-landscape) | [Dependence map](paper-results/directed-landscape.md) | [Coverage](../coverage/directed-landscape.md) |
| The Green’s function of the parabolic Anderson model and the continuum directed polymer | [Open](https://cjanjigi.github.io/KPZ/docs/?paper=greens-cdrp) | [Dependence map](paper-results/greens-cdrp.md) | [Coverage](../coverage/greens-cdrp.md) |
| Ergodicity and synchronization of the Kardar–Parisi–Zhang equation | [Open](https://cjanjigi.github.io/KPZ/docs/?paper=kpz-ergodicity) | [Dependence map](paper-results/kpz-ergodicity.md) | [Coverage](../coverage/kpz-ergodicity.md) |
| Jointly invariant measures for the Kardar–Parisi–Zhang equation | [Open](https://cjanjigi.github.io/KPZ/docs/?paper=kpz-horizon) | [Dependence map](paper-results/kpz-horizon.md) | [Coverage](../coverage/kpz-horizon.md) |
| Integration by parts and invariant measure for KPZ | [Open](https://cjanjigi.github.io/KPZ/docs/?paper=brownian-invariance) | [Dependence map](paper-results/brownian-invariance.md) | [Coverage](../coverage/brownian-invariance.md) |
| Sufficient statistics and extreme points | [Open](https://cjanjigi.github.io/KPZ/docs/?paper=dynkin) | [Dependence map](paper-results/dynkin.md) | [Coverage](../coverage/dynkin.md) |
| Directed polymers and the quantum Toda lattice | [Open](https://cjanjigi.github.io/KPZ/docs/?paper=oconnell-toda) | [Dependence map](paper-results/oconnell-toda.md) | [Coverage](../coverage/oconnell-toda.md) |
| Brownian Gibbs property for Airy line ensembles | [Open](https://cjanjigi.github.io/KPZ/docs/?paper=corwin-hammond-airy) | [Dependence map](paper-results/corwin-hammond-airy.md) | [Coverage](../coverage/corwin-hammond-airy.md) |
| KPZ line ensemble | [Open](https://cjanjigi.github.io/KPZ/docs/?paper=corwin-hammond-kpz) | [Dependence map](paper-results/corwin-hammond-kpz.md) | [Coverage](../coverage/corwin-hammond-kpz.md) |
| Viscous shock fluctuations in KPZ | [Open](https://cjanjigi.github.io/KPZ/docs/?paper=kpz-shocks) | [Dependence map](paper-results/kpz-shocks.md) | [Coverage](../coverage/kpz-shocks.md) |

The interactive graphs open on GitHub Pages. The static maps show the same coverage descriptions and Lean links beside each result, and GitHub renders them directly. To open the page from a clone, run the following command.

```sh
node scripts/serve-docs.mjs
```

Open [the local copy](http://127.0.0.1:4173/). It loads Cytoscape and MathJax from the CDN. The accessible result list and detailed connections also work when those scripts are unavailable. The `docs/` directory has a static landing page and can be served directly.

## The Lean guide

Every result with a link to Lean has a Lean guide, generated from the compiled statement. Select the result, then open one of its statements. *Reading view* uses the whole width of the page.

1. **Objects.** What the statement quantifies over. A type defined here is followed by what it stands for, down to Mathlib.
2. **Hypotheses**, in words next to the Lean text.
3. **Conclusion**, in the order of the quantifiers. A note says what an exceptional null set can depend on.
4. **Definitions** below the statement, each after the ones it uses. Select one to see its content, its arguments and its Lean text.
5. **Conventions of Lean.** The places where Lean gives a value to an expression that has none in mathematics, for example $x/0=0$. Check that the case is excluded or that the value is intended.
6. **Notions from Mathlib** that are used by name.

To verify a statement, read its definitions first, in the order given, and compare each with the paper. Then compare the objects, hypotheses and conclusion with the printed statement, clause by clause. Look for a hypothesis that the paper does not have, a quantifier in another place, and an equality that holds only almost everywhere. Finally go through the conventions of Lean. The [errata](../errata.md) list the corrections to printed statements that the formalization uses.

The wording is generated with one template for each notion and can be compared with the Lean text next to it. Definitions with a name and a notation from the paper are shown with them, and the others with their Lean names. [scripts/README.md](../../scripts/README.md) explains how the guides are made and how to add a notation.

## Statements and definitions

For the Green's function paper, the result panel shows a plain-text statement of each theorem beside the Lean statement. Select a name or symbol in the Lean text to open its definition below it, and continue in the same way through this project, Mathlib and core Lean until only inductive types and axioms remain. **Reading view** gives the statement the full width of the page.

An opened definition starts with a table of its arguments. For `IsPointPolymer (E.Z ω) β s y t x h Q` it gives the symbol used for each argument inside the definition, what stands in its place in the text that was selected, and what the argument is. Pointing at a row marks the argument in the body of the definition. Arguments that Lean fills in are listed separately. **How to read Lean notation** explains the parts of the syntax that are not names, such as `fun x => e` and `⟨a, b⟩`.

Lean's printer omits a σ-algebra or topology that is passed by hand. The statement view shows it in square brackets, as in `Measurable[m] f`. It also shows, for an operation such as `<`, the definition used for the type at hand.

The plain-text statements are in [docs/statements](../statements/). The Lean text and the definitions are exported from the compiled library.

## GitHub Pages hosting

GitHub Pages serves the root of `main`. The page is under [`/KPZ/docs/`](https://cjanjigi.github.io/KPZ/docs/). Its links to paper guides and Lean declarations open their GitHub pages. [GitHub Pages instructions](https://docs.github.com/en/pages/getting-started-with-github-pages/configuring-a-publishing-source-for-your-github-pages-site)

## Update the maps

Edit the numbered coverage tables in `docs/coverage/` to update result titles, Lean scope and declaration links. Start every scope cell with a label from the coverage key, in bold and followed by the mathematical scope. The generator requires a declaration link for every formalized, restricted or supporting result. The interactive graph and the static map use the same labels and titles. The script records the sections and selected proof dependencies. Regenerate the interactive data and static maps after a coverage or dependency change.

```sh
node scripts/build-paper-maps.mjs
node scripts/build-paper-maps.mjs --check
```

After imports or module paths change, regenerate and check the module map with `node scripts/build-import-map.mjs` and `node scripts/build-import-map.mjs --check`.

Use the [coverage key](../status.md) for status definitions and the [continuation guide](../continuation.md) to pick up open proof work.

## Update the statements and Lean guides

Edit `docs/statements/PAPER.md` for theorems and `docs/statements/PAPER-definitions.md` for definitions. Each section starts with the Lean name. The **Paper** field links a theorem to its result in the map. The section **Arguments** at the top of the definitions file describes the arguments that have the same role everywhere, by name and type. A definition that uses a letter differently has its own **Arguments** field. An argument without a name is listed by its position. To add a paper, create the two files. After a change there or in the Lean sources, build the linked modules and regenerate the data.

```sh
lake build
node scripts/build-statements.mjs
node scripts/check-statements.mjs
```

The build stops if a definition explained in these files has an argument that is not described, if a notation leaves out an argument, if a theorem depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`, or if the value of an irreducible definition is not confirmed by the theorem that states it. The check follows every link and compares the σ-algebras and topologies named in the Lean sources with those shown.
