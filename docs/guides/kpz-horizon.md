# Jointly invariant measures for the Kardar–Parisi–Zhang equation

Sean Groathouse, Firas Rassoul-Agha, Timo Seppäläinen, and Evan Sorensen. *Probability Theory and Related Fields* (2025). [Published paper](https://doi.org/10.1007/s00440-025-01362-z) · [Numbering version](https://arxiv.org/abs/2309.17276v3)

[Interactive map](https://cjanjigi.github.io/KPZ/docs/?paper=kpz-horizon) · [Static dependence map](../graphs/paper-results/kpz-horizon.md) · [Paper coverage](../coverage/kpz-horizon.md) · [Frozen declarations](../coverage/kpz-horizon-declarations.md) · [Notation](../notation.md)

## Main results and scope

The horizon couples Brownian profiles of different drifts for KPZ evolutions driven by the same noise. Theorem 1.1 identifies the unique jointly stationary and ergodic pinned KPZ law with ordered asymptotic slopes and gives its Brownian marginals through finite queue maps. The snapshot contains the following pieces.

| Paper result | What Lean proves and what remains |
| --- | --- |
| Theorems 1.1 and 4.2 | For a given horizon law, a measurable sample independent of the Green field, fixed positive time and finite ordered drift list, the normalized SHE boundary evolution has the same finite-projection law. The theorem constructs a measurable version on a full-measure subtype. This supplies finite-projection invariance. The proof of the full uniqueness and ergodicity classification requires the SHE Busemann and attraction results. [SHE invariance](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/KPZHorizon/Frozen/SHE/HorizonInvariant/SheHorizonInvariant.lean) |
| Theorem 1.2 | Full-line difference law for two ordered drifts and the positive half-line representation using the independent Gamma factor and Brownian exponential-integral process. [Difference laws](https://github.com/cjanjigi/KPZ/tree/83ea99685e3882836ca01efc9af37edb7784da4f/KPZHorizon/Frozen/DifferenceLaw) |
| Theorems 1.3–1.4 | The all-edge dense-jumps statement is present with an unfinished proof. There are sealed rational-jump measurability and edge-readout results. Applying the all-edge result to the space-time SHE Busemann field also requires identification of the horizon law and the field. [Draft](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/KPZHorizon/Frozen/HorizonJumps/HorizonJumpsEveryEdge.lean) |
| Theorem 1.5 | For finite ordered drifts, the positive-temperature law converges in the high-temperature scaling to a tuple of affine shifts of one Brownian path. The associated rescaled-law theorem is also present. The zero-temperature stationary-horizon limit remains outside this campaign. [High-temperature theorems](https://github.com/cjanjigi/KPZ/tree/83ea99685e3882836ca01efc9af37edb7784da4f/KPZHorizon/Frozen/HighTemperatureLimit) |
| Corollary 1.6 and Appendix B | The KPZ fixed-point convergence, directed-landscape Busemann identification and zero-temperature stationary-horizon results were deferred. See the [directed landscape handoff](../directed-landscape.md) for the construction needed downstream. |

## Supporting results

The queue-map identities, preservation of left slopes and increment order, continuity and consistency of finite-drift laws, and the semi-discrete invariant laws are implemented across §§2 and 4. Appendix A has Brownian Burke product laws, the reciprocal exponential-functional Gamma law, extended intertwining and multiline invariance. The cut identity also has a sealed declaration. Alongside these paper results the repository develops Zhang's multi-level positive-temperature Burke law and its stationary Brownian LPP counterpart. [Queue and path-law declarations](https://github.com/cjanjigi/KPZ/tree/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/Frozen/KH) · [Appendix A cut theorem](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/KPZHorizon/Frozen/BurkeCut/BurkeCutIndependence.lean)

The main continuation is to connect the positive-temperature horizon law with the original-noise SHE Busemann construction and finish the discontinuity and classification arguments. The other frozen draft concerns horizon reflection invariance. [Unfinished frozen statements](../open-statements.md#kpzhorizon)
