# Dependence map for The directed landscape

[Formalization guide](../../directed-landscape.md) · [Coverage table](../../coverage/directed-landscape.md) · [Interactive map](https://cjanjigi.github.io/KPZ/docs/?paper=directed-landscape)

An arrow means that a result in the first section is used in the second. The result lists give the selected source dependencies behind the diagram.

```mermaid
flowchart LR
    S0["Main results"]
    S1["Brownian melon and Airy inputs"]
    S2["Finite last-passage paths"]
    S3["Melon transform"]
    S4["Reversal and multipaths"]
    S5["Airy last passage"]
    S6["Path localization"]
    S7["The Airy sheet"]
    S8["Sheet composition"]
    S9["Landscape law"]
    S10["Brownian convergence"]
    S11["Landscape geodesics"]
    S12["Geodesic convergence"]
    S7 --> S0
    S10 --> S0
    S11 --> S0
    S12 --> S0
    S2 --> S3
    S3 --> S4
    S1 --> S5
    S4 --> S5
    S5 --> S6
    S1 --> S6
    S3 --> S6
    S2 --> S6
    S1 --> S7
    S6 --> S7
    S7 --> S8
    S2 --> S8
    S1 --> S8
    S7 --> S9
    S8 --> S9
    S1 --> S9
    S7 --> S10
    S8 --> S10
    S9 --> S10
    S1 --> S10
    S2 --> S10
    S8 --> S11
    S10 --> S12
```

## Main results

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-1.1"></a>1.1 | Not in this snapshot | — |
| <a name="result-1.2"></a>1.2 | Not in this snapshot | — |
| <a name="result-1.3"></a>1.3 | Not in this snapshot | [8.2](#result-8.2), [8.3](#result-8.3) |
| <a name="result-1.4"></a>1.4 | Not assessed | — |
| <a name="result-1.5"></a>1.5 | Not assessed | [11.1](#result-11.1) |
| <a name="result-1.6"></a>1.6 | Not assessed | — |
| <a name="result-1.7"></a>1.7 | Not in this snapshot | [12.1](#result-12.1), [12.3](#result-12.3) |
| <a name="result-1.8"></a>1.8 | Not in this snapshot | [11.1](#result-11.1), [13.5](#result-13.5) |

## Brownian melon and Airy inputs

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-2.1"></a>2.1 · Airy line ensemble convergence | Restricted<br>[RescaledBrownianMelon](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/RescaledBrownianMelon.lean)<br>[BrownianBridgeEdgeLawTransfer](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/BrownianBridgeEdgeLawTransfer.lean)<br>[BrownianCoalescedBridgeWeakLimit](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/BrownianCoalescedBridgeWeakLimit.lean) | — |
| <a name="result-2.2"></a>2.2 | Not in this snapshot | — |
| <a name="result-2.3"></a>2.3 | Not in this snapshot | — |
| <a name="result-2.4"></a>2.4 · The centered top Airy line has Gaussian increment tails at square-root scale. | Not in this snapshot | — |
| <a name="result-2.5"></a>2.5 · Brownian edge tails | Supporting Lean<br>[BrownianGeneralOnePointTail](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/BrownianGeneralOnePointTail.lean) | — |
| <a name="result-2.6"></a>2.6 | Restricted<br>[BrownianGeneralIncrementTail](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/BrownianGeneralIncrementTail.lean) | — |
| <a name="result-2.7"></a>2.7 | Supporting Lean<br>[BrownianGlobalLogTimeBarrier](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/BrownianGlobalLogTimeBarrier.lean) | — |
| <a name="result-2.8"></a>2.8 | Supporting Lean<br>[BrownianPublicLongModulusEstimates](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/BrownianPublicLongModulusEstimates.lean) | — |

## Finite last-passage paths

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-3.1"></a>3.1 · A maximizing path also maximizes between points along it. | Not assessed | — |
| <a name="result-3.2"></a>3.2 · Finite metric composition | Certified<br>[LastPassageCompCommonRow](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/Frozen/DL/FiniteComposition/LastPassageCompCommonRow.lean)<br>[LastPassageCompAdjacentRows](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/Frozen/DL/FiniteComposition/LastPassageCompAdjacentRows.lean) | [3.1](#result-3.1) |
| <a name="result-3.3"></a>3.3 | Not assessed | [3.2](#result-3.2) |
| <a name="result-3.4"></a>3.4 · The optimizer set is closed in jump-time coordinates. | Supporting Lean<br>[FiniteExtrema](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/FiniteExtrema.lean)<br>[FiniteSimplex](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/FiniteSimplex.lean) | — |
| <a name="result-3.5"></a>3.5 · Leftmost and rightmost maximizing paths exist. | Not assessed | [3.4](#result-3.4) |
| <a name="result-3.6"></a>3.6 | Not assessed | [3.5](#result-3.5) |
| <a name="result-3.7"></a>3.7 | Not assessed | [3.1](#result-3.1), [3.5](#result-3.5), [3.6](#result-3.6) |
| <a name="result-3.8"></a>3.8 · Ordered endpoints satisfy the LPP quadrangle inequality. | Not assessed | — |

## Melon transform

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-4.1"></a>4.1 · Melon invariance | Supporting Lean<br>[PitmanGreeneEndpoint](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/PitmanGreeneEndpoint.lean)<br>[AdjacentPitmanManyRowMultipath](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/AdjacentPitmanManyRowMultipath.lean) | [4.2](#result-4.2), [4.3](#result-4.3), [4.4](#result-4.4) |
| <a name="result-4.2"></a>4.2 · The two-line transform preserves single-path bottom-to-top LPP. | Not assessed | — |
| <a name="result-4.3"></a>4.3 · Two-line preservation extends to disjoint multipaths. | Supporting Lean<br>[AdjacentPitmanTwoRowMultipath](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/AdjacentPitmanTwoRowMultipath.lean) | [4.2](#result-4.2) |
| <a name="result-4.4"></a>4.4 · Multipath LPP splits at a level interface along ordered crossing times. | Supporting Lean<br>[FiniteDisjointFamilyRowSplit](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/FiniteDisjointFamilyRowSplit.lean)<br>[FiniteDisjointFamilyVariationalSplit](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/FiniteDisjointFamilyVariationalSplit.lean) | [3.2](#result-3.2) |
| <a name="result-4.5"></a>4.5 · Melonization preserves disjointness of the selected opposite extremal paths. | Not assessed | [3.5](#result-3.5), [4.1](#result-4.1) |

## Reversal and multipaths

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-5.1"></a>5.1 | Not assessed | — |
| <a name="result-5.2"></a>5.2 | Not assessed | [4.1](#result-4.1) |
| <a name="result-5.3"></a>5.3 | Not assessed | [4.1](#result-4.1), [5.1](#result-5.1), [5.2](#result-5.2) |

## Airy last passage

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-6.1"></a>6.1 | Not assessed | [6.2](#result-6.2), [6.3](#result-6.3) |
| <a name="result-6.2"></a>6.2 | Not assessed | [2.1](#result-2.1), [5.3](#result-5.3) |
| <a name="result-6.3"></a>6.3 · Airy last-passage asymptotics | Not in this snapshot | [2.5](#result-2.5), [6.4](#result-6.4), [6.5](#result-6.5), [6.6](#result-6.6), [6.7](#result-6.7), [6.8](#result-6.8), [6.9](#result-6.9) |
| <a name="result-6.4"></a>6.4 · Connects adjacent lines when a grid endpoint gap is below the threshold. | Not assessed | — |
| <a name="result-6.5"></a>6.5 | Not assessed | [6.4](#result-6.4) |
| <a name="result-6.6"></a>6.6 | Not in this snapshot | [6.5](#result-6.5) |
| <a name="result-6.7"></a>6.7 | Not in this snapshot | — |
| <a name="result-6.8"></a>6.8 | Not assessed | — |
| <a name="result-6.9"></a>6.9 | Not assessed | — |

## Path localization

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-7.1"></a>7.1 · Jump localization | Not assessed | [6.1](#result-6.1), [2.5](#result-2.5), [4.1](#result-4.1), [3.2](#result-3.2), [3.6](#result-3.6) |
| <a name="result-7.2"></a>7.2 · Path intersection | Not assessed | [7.1](#result-7.1), [2.1](#result-2.1), [2.2](#result-2.2), [4.5](#result-4.5), [3.6](#result-3.6) |

## The Airy sheet

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-8.1"></a>8.1 | Not in this snapshot | — |
| <a name="result-8.2"></a>8.2 · Uniqueness of the Airy sheet | Not in this snapshot | [8.1](#result-8.1) |
| <a name="result-8.3"></a>8.3 · Existence of the Airy sheet | Not in this snapshot | [8.2](#result-8.2), [8.4](#result-8.4), [8.5](#result-8.5) |
| <a name="result-8.4"></a>8.4 · Tightness of sheet approximations | Supporting Lean<br>[BrownianTemporalGridTightness](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/BrownianTemporalGridTightness.lean)<br>[BrownianTemporalGridGlobalLimit](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/BrownianTemporalGridGlobalLimit.lean) | [2.5](#result-2.5), [2.6](#result-2.6), [2.8](#result-2.8) |
| <a name="result-8.5"></a>8.5 · Airy difference identity | Not in this snapshot | [8.1](#result-8.1), [8.4](#result-8.4), [7.1](#result-7.1), [7.2](#result-7.2), [2.1](#result-2.1) |

## Sheet composition

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-9.1"></a>9.1 | Not assessed | [8.3](#result-8.3), [3.8](#result-3.8) |
| <a name="result-9.2"></a>9.2 · Composition of Airy sheets | Restricted<br>[BrownianContinuumMetricComposition](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/BrownianContinuumMetricComposition.lean) | [8.3](#result-8.3), [9.3](#result-9.3), [3.2](#result-3.2), [3.6](#result-3.6) |
| <a name="result-9.3"></a>9.3 | Supporting Lean<br>[BrownianSliceLocalization](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/BrownianSliceLocalization.lean)<br>[BrownianPublicSeamTail](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/BrownianPublicSeamTail.lean) | [9.4](#result-9.4), [2.5](#result-2.5), [2.7](#result-2.7) |
| <a name="result-9.4"></a>9.4 | Supporting Lean<br>[BrownianSliceDeficit](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/BrownianSliceDeficit.lean)<br>[BrownianSliceSeparation](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/BrownianSliceSeparation.lean) | — |
| <a name="result-9.5"></a>9.5 | Not assessed | — |

## Landscape law

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-10.1"></a>10.1 · Definition of the directed landscape | Restricted<br>[BrownianContinuumLimitMetricComposition](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/BrownianContinuumLimitMetricComposition.lean) | — |
| <a name="result-10.2"></a>10.2 · Uniqueness gives translation, flip, shear and scaling symmetries. | Restricted<br>[BrownianContinuumLimitSpatialStationarity](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/BrownianContinuumLimitSpatialStationarity.lean) | — |
| <a name="result-10.3"></a>10.3 · Dyadic landscape | Not assessed | [10.1](#result-10.1), [8.3](#result-8.3), [9.2](#result-9.2) |
| <a name="result-10.4"></a>10.4 | Not assessed | [10.3](#result-10.3), [9.5](#result-9.5) |
| <a name="result-10.5"></a>10.5 · Compact moduli have logarithmic corrections and controlled random constants. | Not assessed | [10.4](#result-10.4), [2.8](#result-2.8) |
| <a name="result-10.6"></a>10.6 · The centered landscape decays uniformly at short durations on bounded sets. | Not assessed | [10.5](#result-10.5) |
| <a name="result-10.7"></a>10.7 · A box exhaustion gives a global bound on the centered landscape. | Restricted<br>[BrownianContinuumLimitParabolicTail](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/BrownianContinuumLimitParabolicTail.lean)<br>[BrownianContinuumLimitCompactSupremum](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/BrownianContinuumLimitCompactSupremum.lean) | [10.6](#result-10.6) |
| <a name="result-10.8"></a>10.8 · All-time metric composition | Restricted<br>[BrownianContinuumLimitMetricComposition](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/BrownianContinuumLimitMetricComposition.lean) | [10.3](#result-10.3), [10.4](#result-10.4), [10.5](#result-10.5), [10.7](#result-10.7) |
| <a name="result-10.9"></a>10.9 · Existence and uniqueness of the landscape | Restricted<br>[ContinuumLandscapeLawUniqueness](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/ContinuumLandscapeLawUniqueness.lean)<br>[BrownianContinuumFixedSlabLimit](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/BrownianContinuumFixedSlabLimit.lean) | [10.1](#result-10.1), [10.3](#result-10.3), [10.8](#result-10.8) |

## Brownian convergence

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-11.1"></a>11.1 · Brownian LPP convergence | Restricted<br>[BrownianTemporalGridGlobalLimit](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/BrownianTemporalGridGlobalLimit.lean)<br>[BrownianTemporalGridContinuumUniform](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/BrownianTemporalGridContinuumUniform.lean) | [8.3](#result-8.3), [9.3](#result-9.3), [10.9](#result-10.9), [11.2](#result-11.2) |
| <a name="result-11.2"></a>11.2 · Grid time-increment bound | Supporting Lean<br>[BrownianPublicTimeTail](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/BrownianPublicTimeTail.lean)<br>[BrownianPublicTwoTimeTail](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/BrownianPublicTwoTimeTail.lean) | [2.5](#result-2.5), [2.6](#result-2.6), [2.7](#result-2.7), [2.8](#result-2.8), [9.3](#result-9.3), [3.2](#result-3.2) |

## Landscape geodesics

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-12.1"></a>12.1 · Each fixed pair has an almost-sure unique directed geodesic. | Not in this snapshot | [9.5](#result-9.5), [12.2](#result-12.2) |
| <a name="result-12.2"></a>12.2 | Not in this snapshot | — |
| <a name="result-12.3"></a>12.3 | Not in this snapshot | [12.2](#result-12.2) |

## Geodesic convergence

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-13.1"></a>13.1 | Not in this snapshot | [13.2](#result-13.2), [13.3](#result-13.3) |
| <a name="result-13.2"></a>13.2 | Not in this snapshot | — |
| <a name="result-13.3"></a>13.3 | Not in this snapshot | — |
| <a name="result-13.4"></a>13.4 | Not in this snapshot | — |
| <a name="result-13.5"></a>13.5 | Not in this snapshot | [11.1](#result-11.1), [13.1](#result-13.1), [13.4](#result-13.4) |
