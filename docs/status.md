# Reading the formalization guides

[Paper catalogue](../README.md#paper-catalogue) · [Notation](notation.md) · [Interactive maps](graphs/README.md) · [Dependencies between papers](dependencies.md)

The guides cover the Lean source update from development snapshot `8436b871f`. Each guide links the main Lean declarations, describes coverage of the numbered paper results where established, and records remaining mathematical work.

**Certified** names a linked Lean proof for the stated scope. **Restricted** gives the exact limitation. **Supporting Lean** links relevant declarations where the full source result still needs a correspondence check. **Unfinished** marks a recorded proof obligation. **Sealed** records the development status of the listed declaration. A sealed declaration can prove an auxiliary result or take an unproved mathematical premise as an ordinary hypothesis. **Not in this snapshot** records an absent result, including deferred targets. **Not assessed** means that the full source-to-Lean correspondence is still open.

The 64 proof placeholders listed in the first public snapshot now have proof bodies with the same frozen theorem headers. The [historical declaration index](coverage/declarations.md) retains the first snapshot’s labels. For current scope, consult the paper guides and the exact theorem types they link.

To verify a declaration in your checkout, follow the [build instructions](../README.md#build-and-inspect) and inspect its axiom closure and hypotheses. The presence of a linked supporting declaration gives the scope displayed in the coverage table.
