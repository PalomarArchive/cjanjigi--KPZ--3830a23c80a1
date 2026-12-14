# Brownian Gibbs property for Airy line ensembles

Ivan Corwin and Alan Hammond. [arXiv:1108.2291v2](https://arxiv.org/abs/1108.2291v2)

[Interactive map](https://cjanjigi.github.io/KPZ/docs/?paper=corwin-hammond-airy) · [Static dependence map](../graphs/paper-results/corwin-hammond-airy.md) · [Coverage](../coverage/corwin-hammond-airy.md)

Theorem 3.1 constructs the parabolic Airy line ensemble as the edge limit of nonintersecting Brownian bridges and establishes its Brownian Gibbs property. Lean supplies a fixed-rank precursor. For each positive duration, the strictly ordered bridge laws with equally spaced endpoints converge weakly on the full continuous path space as the spacing goes to zero. Lean also gives a finite-block scaling transfer conditional on bridge edge convergence. [Fixed-rank coalescence](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/BrownianCoalescedBridgeWeakLimit.lean) · [Edge scaling transfer](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/BrownianBridgeEdgeLawTransfer.lean)

The large-rank Airy edge convergence and Gibbs property of the limiting ensemble remain open. For the normalization and the use of this limit in the landscape proof, see the [directed landscape continuation notes](../directed-landscape.md#where-to-resume).
