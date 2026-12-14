# Dependence map for Integration by parts and invariant measure for KPZ

[Formalization guide](../../guides/brownian-invariance.md) · [Coverage table](../../coverage/brownian-invariance.md) · [Interactive map](https://cjanjigi.github.io/KPZ/docs/?paper=brownian-invariance)

An arrow means that a result in the first section is used in the second. The result lists give the selected source dependencies behind the diagram.

```mermaid
flowchart LR
    S0["Invariance and integration by parts"]
    S1["Forcing integration by parts"]
    S2["First-meeting estimates"]
    S1 --> S0
    S2 --> S1
```

## Invariance and integration by parts

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-theorem-2.1"></a>Theorem 2.1 · White-noise invariance and pinned Brownian heights | Restricted<br>[Pinned-height law](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/KPZInvariance/Frozen/BI/K18MainTheorem/BrownianNormalizedSuperpositionIdentDistrib.lean) | [Proposition 2.2](#result-proposition-2.2), [Proposition 2.3](#result-proposition-2.3) |
| <a name="result-proposition-2.2"></a>Proposition 2.2 · Integration by parts for KPZ | Supporting Lean<br>[Approximate Stein identity](https://github.com/cjanjigi/KPZ/tree/83ea99685e3882836ca01efc9af37edb7784da4f/KPZInvariance/Frozen/BI/K7BApproximateStein) | [Proposition 3.1](#result-proposition-3.1), [Proposition 3.2](#result-proposition-3.2) |
| <a name="result-proposition-2.3"></a>Proposition 2.3 · Initial-noise integration by parts | Supporting Lean<br>[Initial-slope identity](https://github.com/cjanjigi/KPZ/tree/83ea99685e3882836ca01efc9af37edb7784da4f/KPZInvariance/Frozen/BI/K6InitialSlope) | — |
| <a name="result-remark-2.4"></a>Remark 2.4 | Not assessed | — |
| <a name="result-remark-2.5"></a>Remark 2.5 | Not assessed | — |

## Forcing integration by parts

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-proposition-3.1"></a>Proposition 3.1 · Integration by parts for mollified forcing | Supporting Lean<br>[Forcing identity](https://github.com/cjanjigi/KPZ/tree/83ea99685e3882836ca01efc9af37edb7784da4f/KPZInvariance/Frozen/BI/K5Forcing) | — |
| <a name="result-proposition-3.2"></a>Proposition 3.2 · Normalized first-meeting error | Supporting Lean<br>[Normalized error bound](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/KPZInvariance/Frozen/BI/K13NormalizedError/NormalizedErrorBound.lean) | [Lemma 4.1](#result-lemma-4.1), [Lemma 4.2](#result-lemma-4.2), [Lemma 4.3](#result-lemma-4.3), [Lemma 4.4](#result-lemma-4.4) |

## First-meeting estimates

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-lemma-4.1"></a>Lemma 4.1 · Inverse moments | Supporting Lean<br>[Inverse moments](https://github.com/cjanjigi/KPZ/tree/83ea99685e3882836ca01efc9af37edb7784da4f/KPZInvariance/Frozen/BI/K12CSuperpositionInverse) | — |
| <a name="result-lemma-4.2"></a>Lemma 4.2 · Four-path second moment | Supporting Lean<br>[Second moment](https://github.com/cjanjigi/KPZ/tree/83ea99685e3882836ca01efc9af37edb7784da4f/KPZInvariance/Frozen/BI/K9BSecondMoment) | — |
| <a name="result-lemma-4.3"></a>Lemma 4.3 · Gibbs path identity | Supporting Lean<br>[Gibbs path identity](https://github.com/cjanjigi/KPZ/tree/83ea99685e3882836ca01efc9af37edb7784da4f/KPZInvariance/Frozen/BI/K10Gibbs) | — |
| <a name="result-lemma-4.4"></a>Lemma 4.4 · Heat-potential and drift estimates | Supporting Lean<br>[Drift estimates](https://github.com/cjanjigi/KPZ/tree/83ea99685e3882836ca01efc9af37edb7784da4f/KPZInvariance/Frozen/BI/K11BDriftUniform) | — |
