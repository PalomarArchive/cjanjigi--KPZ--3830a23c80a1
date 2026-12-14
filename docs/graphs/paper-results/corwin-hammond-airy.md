# Dependence map for Brownian Gibbs property for Airy line ensembles

[Formalization guide](../../guides/corwin-hammond-airy.md) · [Coverage table](../../coverage/corwin-hammond-airy.md) · [Interactive map](https://cjanjigi.github.io/KPZ/docs/?paper=corwin-hammond-airy)

An arrow means that a result in the first section is used in the second. The result lists give the selected source dependencies behind the diagram.

```mermaid
flowchart LR
    S0["Brownian Gibbs and Dyson bridge setup"]
    S1["Airy ensemble construction"]
    S0 --> S1
```

## Brownian Gibbs and Dyson bridge setup

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-definition-2.13"></a>Definition 2.13 · Finite Dyson bridge ensemble and edge scaling | Supporting Lean<br>[Ordered bridge law](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/BrownianOrderedBridgeLaw.lean)<br>[Coalescence](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/BrownianCoalescedBridgeWeakLimit.lean)<br>[Scaling](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/BrownianBridgeEdgeLawTransfer.lean) | — |

## Airy ensemble construction

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-theorem-3.1"></a>Theorem 3.1 · Airy edge limit and Brownian Gibbs property | Not in this snapshot | [Definition 2.13](#result-definition-2.13), [Theorem 3.8](#result-theorem-3.8) |
| <a name="result-proposition-3.6"></a>Proposition 3.6 · Weak convergence and nonintersection of the limiting ensemble | Not in this snapshot | — |
| <a name="result-proposition-3.7"></a>Proposition 3.7 · Brownian Gibbs property of the limiting ensemble | Not in this snapshot | [Proposition 3.6](#result-proposition-3.6) |
| <a name="result-theorem-3.8"></a>Theorem 3.8 · General limiting line ensemble construction | Not assessed | [Proposition 3.6](#result-proposition-3.6), [Proposition 3.7](#result-proposition-3.7) |
