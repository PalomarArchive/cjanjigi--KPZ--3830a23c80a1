# KPZ line ensemble

Ivan Corwin and Alan Hammond. [arXiv:1312.2600v3](https://arxiv.org/abs/1312.2600v3)

[Interactive map](https://cjanjigi.github.io/KPZ/docs/?paper=corwin-hammond-kpz) · [Static dependence map](../graphs/paper-results/corwin-hammond-kpz.md) · [Coverage](../coverage/corwin-hammond-kpz.md)

The snapshot proves the **first-curve case of the finite-ensemble resampling** in Proposition 3.4. For the zero-drift O’Connell–Yor ensemble in any finite rank and a fixed interval $[a,b]$ with $0<a<b$, condition on the exterior of the first curve’s segment. Its law is the free Brownian bridge with the prescribed endpoints, tilted by the exponential interaction with the neighboring curve and normalized. Lean also proves that this conditional law stochastically dominates the corresponding free bridge. [Conditional Gibbs law](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/Frozen/KM/OCYGibbs/OcyTopCurveGibbs.lean) · [Bridge domination](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/Frozen/KM/OCYGibbs/OcyFirstCurveDominatesFreeBridge.lean)

The [Toda guide](oconnell-toda.md) describes the diffusion input. To extend the Gibbs result, the existing bridge disintegration and interaction-weight proofs provide the first-curve case. Resampling arbitrary blocks and constructing the limiting infinite KPZ line ensemble in Theorem 2.15 remain open here.
