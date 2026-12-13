# Reading the formalization guides

[Paper catalogue](../README.md#paper-catalogue) · [Notation](notation.md) · [Interactive maps](graphs/README.md) · [Dependencies between papers](dependencies.md) · [Frozen declaration index](coverage/declarations.md)

The guides cover the 13 December 2026 Lean snapshot at [`83ea996`](https://github.com/cjanjigi/KPZ/tree/83ea99685e3882836ca01efc9af37edb7784da4f). Each guide gives the precise interface of the main Lean results, coverage by source-paper result where available, and remaining mathematical work.

**Certified** names a linked Lean proof for the stated scope. **Restricted** gives the exact limitation. **Supporting Lean** links relevant declarations where the full source result still needs a correspondence check. **Unfinished** marks a recorded proof obligation. **Sealed** records the development status of the listed declaration. A sealed declaration can prove an auxiliary result or take an unproved mathematical premise as an ordinary hypothesis. **Not in this snapshot** records an absent result, including deferred targets. **Not assessed** means that the full source-to-Lean correspondence is still open.

The [unfinished-statement inventory](open-statements.md) lists 64 frozen statements with proof holes. Some unfinished arguments have a Lean declaration with additional premises or have no statement in the repository yet. Read the corresponding guide to determine which case applies.

The DOV subsequential metric composition and slab independence theorem, the adjacent-dyadic conditional uniqueness theorem, and the fixed-rank coalesced bridge path-law convergence theorem all built at the pinned revision. Their axiom closures are `propext`, `Classical.choice`, and `Quot.sound`. For the remaining papers the coverage notes draw on the development statement and proof records. A source association in a coverage table does not by itself certify an entire numbered paper result.
