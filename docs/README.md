# Documentation

**Read the Lean statements in the [interactive graph and Lean guide](https://cjanjigi.github.io/KPZ/docs/).** The files in this folder are the sources of that site, and a few pages about all papers together.

## How to verify a statement

Choose a paper and a result. The page shows the scope of the formalization and each Lean statement with its **Lean guide**:

1. **Objects.** What the statement quantifies over. A type defined here is followed by what it stands for, down to Mathlib.
2. **Hypotheses**, in words next to the Lean text.
3. **Conclusion**, in the order of the quantifiers. A note says what an exceptional null set can depend on.
4. **Definitions** below the statement, each after the ones it uses. Select one to see its content, its arguments and its Lean text.
5. **Conventions of Lean.** The places where Lean gives a value to an expression that has none in mathematics, for example $x/0=0$.
6. **Notions from Mathlib** that are used by name.

Read the definitions first, in the order given, and compare each with the paper. Then compare the objects, hypotheses and conclusion with the printed statement, clause by clause. Look for a hypothesis that the paper does not have, a quantifier in another place, and an equality that holds only almost everywhere. Finally go through the conventions of Lean, and check that the exceptional case is excluded or that the value is intended. The [errata](errata.md) list the corrections to printed statements that the formalization uses.

The words are generated from the compiled statement, with one template for each notion, and never from a comment in the source. A definition that has a name and a notation from the paper is shown with them, and any other with its Lean name. **Address of this statement**, below each Lean text, gives a link for a paper or an email.

## Coverage labels

- **Formalized** means the linked declarations prove the paper result. The scope states any corrections to the printed statement and the hypotheses used in Lean.
- **Restricted** means a stated part or a more specialized version of the paper result is proved. The scope gives the restriction.
- **Supporting Lean** points to a construction or estimate used in the proof, or a closely related theorem. The full statement needs a further proof or a comparison with the paper.
- **Unfinished** marks a specific proof obligation. **Not in this snapshot** identifies a result outside the published formalization. **Not assessed** means the correspondence has not been determined.

## Pages about all papers

| Page | Content |
| --- | --- |
| [Errata](errata.md) | Corrections to printed statements |
| [Notation](notation.md) | Notation shared by the papers |
| [Dependencies between papers](dependencies.md) | Results of one paper used in another |
| [Third-party code](third-party.md) | Adapted Lean code and its licences |

## Sources of the site

These files are written by hand, except for `guides/`, and are easier to read on the site.

| Source | Shown as |
| --- | --- |
| `guides/PAPER.md`, generated | Description of the formalization of a paper: coverage, definitions, conventions of Lean |
| `coverage/PAPER.md` | Results of a paper with their scope and Lean declarations |
| `statements/PAPER.md`, `PAPER-definitions.md` | Plain-text statements, names and notation |
| `repository.json` | Papers, sections and arrows between results |

Everything in `graphs/` and `guides/` is generated. [scripts/README.md](../scripts/README.md) has the commands.
