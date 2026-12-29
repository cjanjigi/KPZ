# Documentation scripts

These scripts build the [interactive graph and Lean guide](../docs/README.md) from the compiled library and the Markdown sources in `docs/`. None of them changes a Lean file. They need Node 20 or later and, except for `check-pages.mjs`, no other package.

```
docs/repository.json
        ▼
docs/coverage/PAPER.md ──────► build-paper-maps ──► docs/graphs/paper-results/PAPER.json, papers.json
        │ links to declarations                                   │
        ▼                                                         ▼
compiled library ──► export-statements.lean ──► build-statements ──► docs/graphs/statements/PAPER.json
                                                   ▲     ▲           docs/graphs/library/NN.json
        docstrings, docs/statements/ ──────────────┘     │                       │
        reading/phrases.json, conventions.json ──────────┘                       ▼
                                                                 docs/paper-map.html

paper-results, statements ──► build-descriptions ──► docs/graphs/descriptions/PAPER.json, docs/guides/PAPER.md
```

| Command | Purpose | Needs Lean |
| --- | --- | --- |
| `node scripts/build-paper-maps.mjs` | List of papers, results and arrows, from `docs/coverage/` and `docs/repository.json` | no |
| `node scripts/build-import-map.mjs` | Graph of module imports | no |
| `node scripts/build-statements.mjs` | Statements, guides and definitions. Run `lake build` first. `--save FILE` keeps the export. | yes |
| `node scripts/build-statements.mjs --export FILE` | The same from an earlier export, after a change of wording only | no |
| `node scripts/build-descriptions.mjs` | Description of the formalization of each paper: coverage, definitions, conventions of Lean. Run it last. | no |
| `node scripts/check-statements.mjs` | Consistency of the generated data | no |
| `node scripts/check-docs.mjs [--write]` | Links of the Markdown files. A link to a theorem has to lead to its Lean guide. `--write` corrects links. | no |
| `node scripts/update-links.mjs REF [--write]` | Corrects the line numbers in links after a change of Lean files. `REF` is a revision with correct links. | no |
| `node scripts/compare-results.mjs REF` | Results, labels and declarations that differ from an earlier revision | no |
| `node scripts/reading-gaps.mjs [PAPER]` | Definitions without a name, meaning or notation, most used first | no |
| `node scripts/check-pages.mjs` | Opens every page of the graph and Lean guide in a browser and looks for errors. Needs Playwright. | no |
| `node scripts/serve-docs.mjs` | Local preview | no |

After a change of a Markdown source, run `build-paper-maps`, `build-statements`, `build-descriptions` and `check-docs`.

## Addresses

| Address | Page |
| --- | --- |
| `docs/` | List of papers |
| `docs/?paper=PAPER` | Description of the formalization of a paper beside the graph of its results |
| `docs/?paper=PAPER&result=ID` | A result beside the graph |
| `docs/?paper=PAPER&result=ID&view=reading` | The same in the reader view, where the text has the whole window |
| `…&statement=LEAN.NAME` | One Lean statement of the result, opened |

`ID` is the label of the result in small letters, with a hyphen for each space or bracket: `theorem-1.6`. Links in Markdown files use the reader view.

## How a Lean guide is made

1. **Which declarations.** Every link to a Lean file in a coverage table is resolved to the declaration at its line. A link to a whole file is resolved only if the file has one declaration. The guide and the map follow the coverage table, so nothing has to be listed twice.
2. **Structure.** `export-statements.lean` reads each statement as Lean has elaborated it: the quantifiers in their order, the hypotheses, the connectives, and every formula as a term with its arguments. For each type it records the definitions of the project behind it.
3. **Wording.** `reading/verbalise.mjs` turns terms into formulas and sentences with one template for each constant. Templates for Mathlib are in `reading/phrases.json` and can be used in any repository. Templates for the project come from the metadata below. A constant without a template is written as a function with its Lean name, so nothing is left out. The build counts the variables in each term and in its wording, and stops when a variable or an argument is missing in the wording.
4. **Conventions.** `reading/conventions.json` lists the places where Lean assigns a value to an expression that has none in mathematics, such as $x/0=0$. Each occurrence is listed in the guide.
5. **Shared content.** If two definitions of the project have the same content up to names, the metadata of one is used for both, and the guide says so.
6. **Docstrings** are shown below the statement. Sentences with labels of a LaTeX source, line numbers or references to private lists are left out.

The wording is generated from the formal statement and cannot differ from it by an oversight in writing. A wrong template in `phrases.json` or in a `Notation` would affect every guide that uses it. For this reason the Lean text stands next to every sentence, and templates are reviewed like definitions.

## Metadata of a definition

The metadata of a definition is written once and used in every guide. It is part of the docstring:

```lean
/-- The mass that `μ` gives to the numbers of absolute value above `r`.

Name: tail $T_\mu(r)$
Notation: T_{ {μ} }({r})
Arguments:
- `r`: the level, included in the complement -/
def tail (μ : Measure ℝ) (r : ℝ) : ℝ≥0∞ := μ {x | r < |x|}
```

| Field | For | Content |
| --- | --- | --- |
| description | every definition | One to three sentences in words, before the fields. This is the *Meaning*. |
| `Name:` | every definition | A noun phrase with the symbol of the paper, without a full stop |
| `Notation:` | functions, sets, types | The TeX of the object, with `{x}` for the argument `x` |
| `Reads:` | definitions that are statements (`Prop`) | A sentence without a full stop, with `{x}` for the argument `x`: `{μ} is symmetric` |
| `Arguments:` | arguments whose role is not clear from the letter | One line for each |
| `Example:` | structures and hypotheses | The name of a theorem that says such an object exists |
| `Paper:` | theorems | The number in the paper |

Rules for templates:

- `{β}` is the argument with this name. It must be an argument that a user writes, so give every argument a name. `{f:71}` puts parentheses around `f` if it is a sum or anything weaker than a product. The levels are 65 for sums, 70 for products, 90 for applications, 95 for powers.
- `{f|x}` and `{f|body}` are the variable and the value of an argument that is a function.
- TeX needs its own braces around an argument in a subscript: `_{ {β} }`. Keep the space between the braces. GitHub Pages reads two adjacent braces in a Markdown file as a command.
- Every argument that is not a proof has to appear. The structure to which a field belongs may be left out.
- Use the notation of the paper. The order of precedence between papers is at the top of `docs/notation.md`.

If a docstring cannot be changed, for example because the file is sealed by a hash, the same fields can be written in `docs/statements/PAPER-definitions.md`, in a section with the full Lean name as its title and the fields in bold: `**Name.**`, `**Meaning.**`, `**Notation.**`, `**Reads.**`, `**Arguments.**`. If both exist, the docstring is used.

Metadata has no effect on proofs. A change of docstrings does change the source files, so collect such changes and commit them together with other work on the library.

## Using the scripts in another repository

Copy `scripts/`, `docs/assets/`, `docs/paper-map.html`, `docs/import-map.html` and `docs/index.html` without changes. They contain nothing about a particular library. Then write

- `docs/repository.json`, with the settings below;
- `docs/coverage/PAPER.md` for each paper, with links to the declarations.

This is enough for the graph and the Lean guides. `check-docs.mjs --write` adds the links of the coverage tables to the site. Metadata and plain-text statements improve them and can be added over time, in the order that `reading-gaps.mjs` gives.

| Setting | Content |
| --- | --- |
| `name`, `repository`, `site` | Name, address on GitHub, address of `docs/` on the web |
| `snapshot` | Commit of the Lean development that is published |
| `startModule` | Module at which the import map opens. Optional. |
| `papers` | For each paper, under its short name: `title`, `authors`, `reference` (journal and link, in Markdown), `columns`, `sections` (titles in order), `dependencies`, and optionally `version` and `groupBySection` |

`columns` names the columns of the coverage table in order, without the title, which is always the second column. The first is `label`, then come `topic` (a description, optional), `scope` (label and scope) and `links` (optional, if the links stand in the scope). The header row of the table begins with `Paper` or `Source`. `dependencies` maps the number of a result to the numbers of the results that its printed proof uses, separated by spaces, or as a list if a label contains a space.

The libraries are read from `lakefile.lean` or `lakefile.toml`. The namespaces whose notation is used in the Lean text are listed in `openNamespaces` at the top of `export-statements.lean`.
