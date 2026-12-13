# Sufficient statistics and extreme points coverage

[Formalization guide](../guides/dynkin.md) · [Frozen declarations](dynkin-declarations.md) · [Paper](https://www.stat.cmu.edu/~cshalizi/754/2006/dynkin-on-sufficiency-and-extremes.pdf)

| Paper result | Coverage |
| --- | --- |
| §§2.1–2.4 | Core definitions for barycentres, convex classes, extreme points, simplexes and measure-class field equivalence. For the all-probabilities examples, the point-mass and simplex direction uses countable generation, with more general zero–one probability statements available separately. |
| Theorem 3.1 | H-sufficient decomposition with extreme support, uniqueness and a criterion for extremality. [Decomposition of H-sufficient laws](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/ExtremeDecomposition/Frozen/Core/Decomposition/DecompositionOfHsufficient.lean) |
| Theorem 3.2 | Equivalence with the field of events that are zero–one under all extreme laws, given H-sufficiency. [Characterization of the H-sufficient field](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/ExtremeDecomposition/Frozen/Core/SufficientField/HsufficientIffEquivalentExtremeZeroOneField.lean) |
| Lemma 3.1 | The invariant-field pullout and conditional-expectation identities. [Invariant-field conditional expectations](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/ExtremeDecomposition/Frozen/Core/KernelInvariance/InvariantFieldPreservesConditionalExpectations.lean) |
| Theorem 3.3 | Averaging-kernel characterization, with an explicit common measurable full set in the forward direction. |
| Theorem 3.4 | Finite and countable kernel families and measurable real-parameter Markov semigroups and groups. The general group remark was outside the campaign. |
| §3.5 | General composition of sufficient statistics deferred. |
| §§4.1–4.4 and Lemma 4.1 | Support systems, asymptotic sufficiency and sufficient limit kernel. A standard Borel specialization supplies support systems for the applications. |
| Lemma 4.2 and its corollary | The general alternating-conditional-expectation argument and countable intersection were deferred. |
| Theorem 5.1 | Tail H-sufficiency and asymptotic cutoff kernels for specifications with a countable cofinal family. Unique extremal Gibbs mixtures and the tail-triviality criterion are companion results. |
| Lemma 6.1 and its corollary | Cesàro orbit kernels for one shift, with sufficient-field and invariant-law decomposition applications. |
| Theorem 6.1 and the group remark | Countable-group and locally compact group extensions are outside the finished scope. |
| Theorems 6.2–6.3 | Weighted shifts and cone fixed points are outside the selected scope. |
| §7 and Theorem 7.1 | Symmetric laws and their exchangeable decompositions were deferred. |
| §8 | Stochastic fields and interaction potentials were deferred. |
| Theorem 9.1 | Countable-index Markov law and initial-germ results. Arbitrary-index extensions were deferred. |
| §10 | Entrance and exit law theory is outside the selected scope. |
| §11 and Theorem 11.1 | Excessive measures, random birth and death, and their decomposition are outside the selected scope. |
| Theorem 12.1 and §12.2 | Discrete-time stationary Markov decomposition, and real-time and continuous-path forms via the rational skeleton. See the guide for exact source and Lean assumptions. |
| §12.3 and Theorems 12.2–12.3 | Stationary excessive functions are outside the selected scope. |
