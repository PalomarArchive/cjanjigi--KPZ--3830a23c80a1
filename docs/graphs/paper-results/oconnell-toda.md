# Dependence map for Directed polymers and the quantum Toda lattice

[Formalization guide](../../guides/oconnell-toda.md) · [Coverage table](../../coverage/oconnell-toda.md) · [Interactive map](https://cjanjigi.github.io/KPZ/docs/?paper=oconnell-toda)

An arrow means that a result in the first section is used in the second. The result lists give the selected source dependencies behind the diagram.

```mermaid
flowchart LR
    S0["Whittaker functions"]
    S1["Diffusion and path transform"]
    S2["Partition function"]
    S3["Matsumoto–Yor theorem"]
    S4["Zero-temperature limit"]
    S5["Intertwining"]
    S6["Entrance law"]
    S0 --> S1
    S6 --> S1
    S5 --> S6
    S1 --> S2
```

## Whittaker functions

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-2"></a>§2 · Whittaker integral and quantum Toda ground state | Supporting Lean<br>[Whittaker integral](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/Polymer/OCY/TodaWhittaker.lean)<br>[Ground state](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/Polymer/OCY/TodaGroundState.lean) | — |

## Diffusion and path transform

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-3-path-transform"></a>§3, path transform · O’Connell path transform on continuous paths | Supporting Lean<br>[Existence and uniqueness](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/Frozen/KM/OCYEnsemble/ExistsUniqueOcyTransform.lean)<br>[Measurability](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/Frozen/KM/OCYEnsemble/MeasurableOcyTransform.lean) | — |
| <a name="result-theorem-3.1-1"></a>Theorem 3.1(1) · Markov property and Toda generator | Restricted<br>[Markov theorem](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/Frozen/KM/OCYEnsemble/OcyTodaMarkov.lean) | [§2](#result-2), [§3, path transform](#result-3-path-transform), [§8](#result-8) |
| <a name="result-theorem-3.1-2"></a>Theorem 3.1(2) · Hidden triangle conditioned on the transformed history | Supporting Lean<br>[Finite-start hidden history](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/Polymer/OCY/TodaFiniteStartObservedHistory.lean) | — |
| <a name="result-theorem-3.1-3"></a>Theorem 3.1(3) · Conditional law of the Brownian endpoint and Whittaker transform ratio | Not in this snapshot | — |
| <a name="result-theorem-3.1-4"></a>Theorem 3.1(4) · Spectral formula for the one-time entrance density | Not in this snapshot | — |

## Partition function

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-4-first-coordinate-identity"></a>§4, first-coordinate identity · Unit-temperature polymer partition function | Supporting Lean<br>[First-coordinate identity](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/Frozen/KM/OCYEnsemble/OcyFirstCurveEqLogZSd.lean) | — |
| <a name="result-corollary-4.1"></a>Corollary 4.1 · Partition function as a coordinate of the Toda diffusion | Restricted<br>[First-coordinate identity](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/Frozen/KM/OCYEnsemble/OcyFirstCurveEqLogZSd.lean)<br>[Markov theorem](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/Frozen/KM/OCYEnsemble/OcyTodaMarkov.lean) | [Theorem 3.1(1)](#result-theorem-3.1-1), [Theorem 3.1(4)](#result-theorem-3.1-4), [§4, first-coordinate identity](#result-4-first-coordinate-identity) |
| <a name="result-corollary-4.2"></a>Corollary 4.2 · Contour-integral Laplace transform | Not in this snapshot | [Corollary 4.1](#result-corollary-4.1) |

## Matsumoto–Yor theorem

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-theorem-5.1"></a>Theorem 5.1 · Two-dimensional Matsumoto–Yor specialization | Not assessed | — |

## Zero-temperature limit

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-theorem-6.1"></a>Theorem 6.1 · Brownian path transform and Dyson Brownian motion | Not assessed | — |

## Intertwining

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-7"></a>§7 · Generator intertwining | Supporting Lean<br>[Toda link](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/Polymer/OCY/TodaIntertwining.lean)<br>[Joint row lift](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/Polymer/OCY/TodaJointIntertwining.lean) | — |

## Entrance law

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-8"></a>§8 · Finite-start Markov law and entrance limit | Supporting Lean<br>[Entrance law](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/Polymer/OCY/TodaEntranceCompactMarkov.lean) | [§7](#result-7) |
