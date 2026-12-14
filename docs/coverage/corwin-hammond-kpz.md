# KPZ line ensemble coverage

[Formalization guide](../guides/corwin-hammond-kpz.md) · [Paper](https://arxiv.org/abs/1312.2600v3)

| Source result | Mathematical topic | Coverage | Lean source |
| --- | --- | --- | --- |
| Theorem 2.15 | Infinite KPZ line ensemble and Gibbs property | Not in this snapshot. | — |
| Proposition 3.2 | Finite Toda diffusion input | Supporting Lean. All-finite-rank zero-drift Markov theorem and Whittaker generator. See [O’Connell’s paper guide](../guides/oconnell-toda.md) for the precise scope. | [Markov theorem](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/Frozen/KM/OCYEnsemble/OcyTodaMarkov.lean) |
| Proposition 3.4 | Finite-ensemble exponential Brownian Gibbs resampling | Restricted. Fixed compact interval at positive times and first-curve resampling of the zero-drift ensemble. Arbitrary blocks of lines remain open. | [Conditional Gibbs law](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/Frozen/KM/OCYGibbs/OcyTopCurveGibbs.lean) |
| Proposition 3.7 | Top-curve convergence to the narrow-wedge solution | Not assessed as a standalone source correspondence. See the [KPZ horizon guide](../guides/kpz-horizon.md) for semi-discrete-to-SHE inputs. | — |
