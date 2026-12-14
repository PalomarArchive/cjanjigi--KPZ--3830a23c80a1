# The Green’s function of the parabolic Anderson model and the continuum directed polymer

Tom Alberts, Christopher Janjigian, Firas Rassoul-Agha, and Timo Seppäläinen. [arXiv:2208.11255v3](https://arxiv.org/html/2208.11255v3)

[Interactive map](https://cjanjigi.github.io/KPZ/docs/?paper=greens-cdrp) · [Static dependence map](../graphs/paper-results/greens-cdrp.md) · [Paper coverage](../coverage/greens-cdrp.md) · [Frozen declarations](../coverage/greens-cdrp-declarations.md) · [Notation](../notation.md)

## Main results

The paper constructs a single regular stochastic heat kernel for all initial and terminal points and all inverse temperatures, on the same noise space. It uses this kernel to propagate initial measures and to construct quenched positive-temperature polymer laws.

| Paper result | What Lean proves |
| --- | --- |
| Theorem 2.1 | Given real isonormal space-time white noise, a continuous normalized field exists on ordered space-time pairs and all real temperatures. It is jointly measurable from the noise, is measurable on each fixed time slab with the spatial and temperature parameters, and on a common full event is positive, has diagonal and zero-temperature value one, and agrees with the dyadic chaos construction. [Existence](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/GreensCDRP/Frozen/Setting/ExistsRegularNormalizedGreenField.lean) |
| Theorem 2.5 and Corollary 2.9 | The superposition theory establishes finite positive partition functions on the admissible initial-measure class, preservation, sharp Gaussian integrability thresholds, composition, and initial-boundary limits. The Hopf–Cole height has a joint continuity statement in temperature, initial data and ordered times. [Initial conditions](https://github.com/cjanjigi/KPZ/tree/83ea99685e3882836ca01efc9af37edb7784da4f/GreensCDRP/Frozen/InitialConditions) · [Height continuity](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/GreensCDRP/Frozen/KPZ/HeightContinuity.lean) |
| Theorem 2.13 | On a common full event, the Green field determines a unique continuous path law for each positive time interval, pair of endpoints and temperature. The path law has the prescribed Green-kernel finite-dimensional laws. Separate declarations give path Hölder support, conditional segment laws and continuity in the parameters. [Point-to-point polymer](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/GreensCDRP/Frozen/Polymer/P2PExistsUnique.lean) |
| Theorems 2.14–2.15 | The endpoint-measure construction has a uniqueness theorem with its finite-dimensional law. Continuity declarations cover the Dirac case, interior and boundary integral tests, weak convergence, and total variation under the corresponding endpoint hypotheses. [Endpoint-measure law](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/GreensCDRP/Frozen/Polymer/M2MExistsUniqueWithFiniteDimLaw.lean) · [Polymer declarations](https://github.com/cjanjigi/KPZ/tree/83ea99685e3882836ca01efc9af37edb7784da4f/GreensCDRP/Frozen/Polymer) |
| Theorem 2.16 | For every finite rank, strictly ordered starting and ending vectors, $s<t$, and any real temperature, the determinant of the Green matrix is positive, simultaneously on one full event. The combined statement includes the nonintersection identity that yields strict positivity. [Karlin–McGregor and strict positivity](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/GreensCDRP/Frozen/KMG/KarlinMcgregorAndStrictTotalPositivityAe.lean) |

The field existence theorem already supplies the regular normalized field. The mild-solution identification is a separate assertion for fixed data and belongs with the corresponding appendix result. The canonical-noise construction realizes the required white-noise model and its symmetries. [Mild solutions](https://github.com/cjanjigi/KPZ/tree/83ea99685e3882836ca01efc9af37edb7784da4f/GreensCDRP/Frozen/MildSolutions) · [Canonical noise](https://github.com/cjanjigi/KPZ/tree/83ea99685e3882836ca01efc9af37edb7784da4f/GreensCDRP/Frozen/CanonicalNoise)

## Remaining scope

- The Bertini–Cancrini branch cited in Appendix A was outside the campaign. The formalization follows the admissible deterministic-measure and continuous random-data branches.
- The exact interfaces for whole-field Hopf–Cole uniqueness and the KPZ Feller statement in Remarks 2.10–2.11 still need a source-to-Lean check. Fixed-data mild uniqueness and continuity of the solution map are available.
- The development review still calls for author validation of selected statement comparisons. See the [coverage table](../coverage/greens-cdrp.md) for individual results and links to the Lean statements.
