# Continuing the formalization

Start with the [paper catalogue](../README.md#paper-catalogue) and the guide for the result you want. The Lean work at this checkpoint is reproducible in an independent clone or fork. The published code revision is [`83ea996`](https://github.com/cjanjigi/KPZ/tree/83ea99685e3882836ca01efc9af37edb7784da4f).

## Open work by paper

| Target | Where to pick up |
| --- | --- |
| The directed landscape | Read the [original handoff](directed-landscape.md#where-to-resume), [merged work index](directed-landscape-index.md), [finite-slice specification](finite-slice.md), and [source checks](source-checks.md). Start with the large-rank bridge edge limit and Airy identification. Reuse the existing finite-rank coalescence and Brownian bridge-to-motion edge transfer. The separately proved subsequential composition, independence and conditional uniqueness will consume the Airy-sheet marginal identification. |
| Green’s function and continuum directed polymers | Use the [source coverage](coverage/greens-cdrp.md) and [guide](guides/greens-cdrp.md#remaining-scope) to compare the remaining source interfaces. For whole-field uniqueness, begin with fixed-data mild uniqueness and the joint continuity statement. For the Feller corollary, begin with the continuous KPZ solution map on the Gaussian-integrability state space. |
| KPZ ergodicity and synchronization | Use the [numbered coverage](coverage/kpz-ergodicity.md), [unfinished statement list](open-statements.md#kpzergodicity), and [continuation notes](guides/kpz-ergodicity.md#foundations-and-continuation) together. The line-source limits and original-noise Busemann properties are separate interfaces. For the backward polymer, preserve the continuous-window gluing result and continue with projective consistency of the finite-window path laws, Hölder support for the stated exponents, and the final exact existence theorem. |
| KPZ horizon | The [guide](guides/kpz-horizon.md) links to the finite-projection SHE invariance theorem. Continue the Busemann-field identification and dense-jump arguments using the rational jump-set lemmas. The all-edge and reflection declarations in the [draft list](open-statements.md#kpzhorizon) give the exact remaining frozen interfaces. |
| Brownian invariance | The pinned theorem and restart outputs are already sealed. For source-facing extensions, compare the integration-by-parts and moment interfaces identified in the [guide](guides/brownian-invariance.md) against the corresponding source propositions. |
| Dynkin decomposition | Use the regular continuous-path stationary decomposition and its extreme-point criterion for the KPZ applications. The [guide](guides/dynkin.md#remaining-scope) identifies the paper's additional generality if needed. |
| O’Connell’s quantum Toda lattice | Start from the [zero-drift Markov theorem and first-coordinate identity](guides/oconnell-toda.md). The existing compact-window entrance construction can support the general-drift extension and the explicit entrance-density comparison. |
| Viscous shocks | Begin with the [coverage and input inventory](coverage/kpz-shocks.md) and the [guide](guides/kpz-shocks.md). The deterministic projected evolution and static two-drift law adapters can reuse the Green and horizon libraries. The stationary, tilted and flat fluctuation branches have different missing inputs. |

## Carry a proof into another checkout

1. Pin your checkout or dependency to the snapshot above. Use [the build instructions](../README.md#build-and-inspect) and import the specific file in the guide. Identify the exact paper version before comparing printed theorem numbers.
2. Inspect the Lean declaration and its mathematical assumptions. Run `#check @Namespace.theoremName` and `#print axioms Namespace.theoremName` in a small importer. If a proof depends on `sorryAx`, follow the dependency back to the unfinished statement. If it takes a missing result as a hypothesis, record that proof obligation explicitly.
3. For a frozen declaration, keep its existing type while working on the proof. Use a separate implementation module for the supporting results and make the proof of the frozen theorem call that implementation. A deliberate change to hypotheses or scope deserves a separate source comparison.
4. Rebuild the declaration and its importers. Save its source result number and version, exact Lean name, axiom output and any scope change in your own repository. The public coverage tables and proof notes provide entry points for this record.
