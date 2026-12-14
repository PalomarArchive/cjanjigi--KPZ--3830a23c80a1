# Dependence map for KPZ line ensemble

[Formalization guide](../../guides/corwin-hammond-kpz.md) · [Coverage table](../../coverage/corwin-hammond-kpz.md) · [Interactive map](https://cjanjigi.github.io/KPZ/docs/?paper=corwin-hammond-kpz)

An arrow means that a result in the first section is used in the second. The result lists give the selected source dependencies behind the diagram.

```mermaid
flowchart LR
    S0["KPZ line ensemble"]
    S1["Semi-discrete approximation"]
    S1 --> S0
```

## KPZ line ensemble

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-theorem-2.15"></a>Theorem 2.15 · Infinite KPZ line ensemble and Gibbs property | Not in this snapshot | [Proposition 3.4](#result-proposition-3.4), [Proposition 3.7](#result-proposition-3.7) |

## Semi-discrete approximation

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-proposition-3.2"></a>Proposition 3.2 · Finite Toda diffusion input | Supporting Lean<br>[Markov theorem](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/Frozen/KM/OCYEnsemble/OcyTodaMarkov.lean) | — |
| <a name="result-proposition-3.4"></a>Proposition 3.4 · Finite-ensemble exponential Brownian Gibbs resampling | Restricted<br>[Conditional Gibbs law](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/Frozen/KM/OCYGibbs/OcyTopCurveGibbs.lean) | [Proposition 3.2](#result-proposition-3.2) |
| <a name="result-proposition-3.7"></a>Proposition 3.7 · Top-curve convergence to the narrow-wedge solution | Not assessed | — |
