# Sufficient statistics and extreme points

E. B. Dynkin. *The Annals of Probability* **6** (1978), 705–730. [Paper](https://www.stat.cmu.edu/~cshalizi/754/2006/dynkin-on-sufficiency-and-extremes.pdf)

[Interactive map](https://cjanjigi.github.io/KPZ/docs/?paper=dynkin) · [Static dependence map](../graphs/paper-results/dynkin.md) · [Paper coverage](../coverage/dynkin.md) · [Frozen declarations](../coverage/dynkin-declarations.md)

## Main results

Dynkin uses a common conditional-probability kernel to represent laws in a convex class as unique mixtures of extreme laws. The Lean development covers the general decomposition and its stationary Markov and Gibbs applications.

| Paper result | Formalized scope |
| --- | --- |
| Theorem 3.1 | A separable convex measurable class with an H-sufficient statistic has measurable extreme points and a unique extreme-supported representing probability for each member. The accompanying criterion characterizes extreme laws by triviality on the sufficient field. [Decomposition](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/ExtremeDecomposition/Frozen/Core/Decomposition/DecompositionOfHsufficient.lean) · [Extremality criterion](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/ExtremeDecomposition/Frozen/Core/Decomposition/IsExtremePointIffIsTrivialOn.lean) |
| Theorems 3.2–3.4 | The sufficient-field equivalence and invariant-kernel results include the measurable real-time kernel setting. The formal forward direction uses an explicit common measurable full set for the averaging kernel. [Core](https://github.com/cjanjigi/KPZ/tree/83ea99685e3882836ca01efc9af37edb7784da4f/ExtremeDecomposition/Frozen/Core) |
| Theorem 5.1 | Tail H-sufficiency for a specification with a countable cofinal family on the stated B-space carrier. The companion decomposition gives the Gibbs simplex, the unique mixture of extremal Gibbs states, and extremality exactly when the Gibbs tail is trivial. Standard Borel specializations are present. [Specifications](https://github.com/cjanjigi/KPZ/tree/83ea99685e3882836ca01efc9af37edb7784da4f/ExtremeDecomposition/Frozen/Spec) · [Gibbs decomposition](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/ExtremeDecomposition/Frozen/Gibbs/GibbsDecomposition/SpecificationGibbsStateExistsUniqueExtremeRepresentation.lean) |
| Lemma 6.1 and its corollary | The single-map invariant-law decomposition and its sufficient-field tools are available. The countable-group theorem remains outside the selected implementation. [Shift results](https://github.com/cjanjigi/KPZ/tree/83ea99685e3882836ca01efc9af37edb7784da4f/ExtremeDecomposition/Frozen/Shift) |
| Theorem 9.1 and §12.1–12.2 | Countable-index Markov laws and stationary path-law decomposition. The real-time version passes through a rational skeleton with a common representative for the relevant field. On continuous stationary Markov path space the development proves the equivalence of extreme stationary path law and ergodicity, with a stationary distribution version. [Continuous path-law equivalence](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/ExtremeDecomposition/Frozen/RealTime/RegularPathMarkov/ContinuousStationaryMarkovLawIsExtremePointIffErgodic.lean) · [Stationary distributions](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/ExtremeDecomposition/Frozen/RealTime/RegularPathMarkov/StationaryDistributionIsExtremePointIffContinuousFlowErgodic.lean) |

## Remaining scope

The proof campaign finished its selected decomposition targets. It deferred general intersections of sufficient fields and the countable-group theorem (§§3.5, 4.5 and 6.1), symmetric and stochastic-field applications (§§7–8), and arbitrary-index extensions of §9. Weighted shifts, entrance and exit laws, and excessive measures and functions (§§6.2–6.3, 10–11 and 12.3) were outside the final scope. Identification of the exact paper formulations used by the continuous-path and real-time extensions still merits author validation.
