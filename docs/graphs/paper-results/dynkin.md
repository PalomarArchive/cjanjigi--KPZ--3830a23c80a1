# Dependence map for Sufficient statistics and extreme points

[Formalization guide](../../guides/dynkin.md) · [Coverage table](../../coverage/dynkin.md) · [Interactive map](https://cjanjigi.github.io/KPZ/docs/?paper=dynkin)

An arrow means that a result in the first section is used in the second. The result lists give the selected source dependencies behind the diagram.

```mermaid
flowchart LR
    S0["Convex measurable spaces"]
    S1["H-sufficiency"]
    S2["Limits of kernels"]
    S3["Gibbs states"]
    S4["Shift laws"]
    S5["Symmetric laws"]
    S6["Further results"]
    S7["Markov laws"]
    S8["Excessive measures"]
    S9["Stationary laws"]
    S2 --> S3
    S1 --> S3
    S2 --> S4
    S1 --> S4
    S3 --> S7
    S7 --> S9
    S4 --> S9
```

## Convex measurable spaces

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-2.1-2.4"></a>§§2.1–2.4 | Not assessed | — |

## H-sufficiency

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-theorem-3.1"></a>Theorem 3.1 | Certified<br>[Decomposition of H-sufficient laws](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/ExtremeDecomposition/Frozen/Core/Decomposition/DecompositionOfHsufficient.lean) | — |
| <a name="result-theorem-3.2"></a>Theorem 3.2 | Certified<br>[Characterization of the H-sufficient field](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/ExtremeDecomposition/Frozen/Core/SufficientField/HsufficientIffEquivalentExtremeZeroOneField.lean) | [Theorem 3.1](#result-theorem-3.1) |
| <a name="result-lemma-3.1"></a>Lemma 3.1 | Certified<br>[Invariant-field conditional expectations](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/ExtremeDecomposition/Frozen/Core/KernelInvariance/InvariantFieldPreservesConditionalExpectations.lean) | — |
| <a name="result-theorem-3.3"></a>Theorem 3.3 | Not assessed | — |
| <a name="result-theorem-3.4"></a>Theorem 3.4 | Not in this snapshot | [Lemma 3.1](#result-lemma-3.1) |
| <a name="result-3.5"></a>§3.5 | Not in this snapshot | — |

## Limits of kernels

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-4.1-4.4-and-lemma-4.1"></a>§§4.1–4.4 and Lemma 4.1 | Not assessed | — |
| <a name="result-lemma-4.2-and-its-corollary"></a>Lemma 4.2 and its corollary | Not in this snapshot | — |

## Gibbs states

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-theorem-5.1"></a>Theorem 5.1 | Not assessed | [§§4.1–4.4 and Lemma 4.1](#result-4.1-4.4-and-lemma-4.1), [Theorem 3.4](#result-theorem-3.4) |

## Shift laws

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-lemma-6.1-and-its-corollary"></a>Lemma 6.1 and its corollary | Not assessed | [§§4.1–4.4 and Lemma 4.1](#result-4.1-4.4-and-lemma-4.1), [Theorem 3.4](#result-theorem-3.4) |
| <a name="result-theorem-6.1-and-the-group-remark"></a>Theorem 6.1 and the group remark | Not in this snapshot | [Lemma 6.1 and its corollary](#result-lemma-6.1-and-its-corollary), [Lemma 4.2 and its corollary](#result-lemma-4.2-and-its-corollary) |
| <a name="result-theorems-6.2-6.3"></a>Theorems 6.2–6.3 | Not in this snapshot | — |

## Symmetric laws

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-7-and-theorem-7.1"></a>§7 and Theorem 7.1 | Not in this snapshot | — |

## Further results

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-8"></a>§8 | Not in this snapshot | — |
| <a name="result-10"></a>§10 | Not in this snapshot | — |

## Markov laws

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-theorem-9.1"></a>Theorem 9.1 | Not in this snapshot | [Theorem 5.1](#result-theorem-5.1) |

## Excessive measures

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-11-and-theorem-11.1"></a>§11 and Theorem 11.1 | Not in this snapshot | — |

## Stationary laws

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-theorem-12.1-and-12.2"></a>Theorem 12.1 and §12.2 | Not assessed | [Theorem 9.1](#result-theorem-9.1), [Lemma 6.1 and its corollary](#result-lemma-6.1-and-its-corollary) |
| <a name="result-12.3-and-theorems-12.2-12.3"></a>§12.3 and Theorems 12.2–12.3 | Not in this snapshot | — |
