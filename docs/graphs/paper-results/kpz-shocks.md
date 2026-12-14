# Dependence map for Viscous shock fluctuations in KPZ

[Formalization guide](../../guides/kpz-shocks.md) · [Coverage table](../../coverage/kpz-shocks.md) · [Interactive map](https://cjanjigi.github.io/KPZ/docs/?paper=kpz-shocks)

An arrow means that a result in the first section is used in the second. The result lists give the selected source dependencies behind the diagram.

```mermaid
flowchart LR
    S0["Main results"]
    S1["Evolution and shock geometry"]
    S2["Flat height fluctuations"]
    S3["V-shaped solutions"]
    S4["Shock-location fluctuations"]
    S5["Appendix A"]
    S3 --> S0
    S2 --> S0
    S1 --> S0
    S4 --> S0
    S1 --> S3
    S0 --> S3
    S5 --> S4
```

## Main results

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-theorem-1.1"></a>Theorem 1.1 · Exclusion of V-shaped invariant laws | Not in this snapshot | [Proposition 4.3](#result-proposition-4.3) |
| <a name="result-corollary-1.2"></a>Corollary 1.2 · Classification of extremal invariant laws | Not in this snapshot | [Theorem 1.1](#result-theorem-1.1) |
| <a name="result-theorem-1.3"></a>Theorem 1.3 · Stationary height fluctuations | Not in this snapshot | — |
| <a name="result-theorem-1.4"></a>Theorem 1.4 · Flat height fluctuations | Not in this snapshot | [Lemma 3.2](#result-lemma-3.2), [Lemma 3.3](#result-lemma-3.3), [Corollary 3.5](#result-corollary-3.5) |
| <a name="result-theorem-1.6"></a>Theorem 1.6 · Tightness and occupation measures | Not in this snapshot | [Corollary 1.2](#result-corollary-1.2), [Proposition 2.1](#result-proposition-2.1), [Proposition 2.11](#result-proposition-2.11), [Lemma 4.2](#result-lemma-4.2) |
| <a name="result-theorem-1.7"></a>Theorem 1.7 · Pullback subsequences | Not in this snapshot | [Proposition 2.11](#result-proposition-2.11), [Lemma 4.1](#result-lemma-4.1) |
| <a name="result-theorem-1.8"></a>Theorem 1.8 · Stationarity viewed from the shock | Not in this snapshot | [Lemma 2.13](#result-lemma-2.13), [Lemma 2.14](#result-lemma-2.14), [Lemma 2.15](#result-lemma-2.15), [Lemma 2.16](#result-lemma-2.16) |
| <a name="result-theorem-1.9"></a>Theorem 1.9 · Shock-location fluctuations | Not in this snapshot | [Theorem 1.3](#result-theorem-1.3), [Theorem 1.4](#result-theorem-1.4), [Lemma 5.1](#result-lemma-5.1), [Lemma 5.5](#result-lemma-5.5) |

## Evolution and shock geometry

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-proposition-2.1"></a>Proposition 2.1 | Not in this snapshot | — |
| <a name="result-proposition-2.2"></a>Proposition 2.2 | Not in this snapshot | — |
| <a name="result-proposition-2.3"></a>Proposition 2.3 | Not in this snapshot | — |
| <a name="result-proposition-2.4"></a>Proposition 2.4 | Supporting Lean | — |
| <a name="result-lemma-2.6"></a>Lemma 2.6 | Not in this snapshot | — |
| <a name="result-proposition-2.8"></a>Proposition 2.8 | Supporting Lean | — |
| <a name="result-proposition-2.10"></a>Proposition 2.10 | Not in this snapshot | — |
| <a name="result-proposition-2.11"></a>Proposition 2.11 | Not in this snapshot | — |
| <a name="result-lemma-2.13"></a>Lemma 2.13 | Not in this snapshot | — |
| <a name="result-lemma-2.14"></a>Lemma 2.14 | Not in this snapshot | — |
| <a name="result-lemma-2.15"></a>Lemma 2.15 | Not in this snapshot | — |
| <a name="result-lemma-2.16"></a>Lemma 2.16 | Not in this snapshot | — |

## Flat height fluctuations

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-proposition-3.1"></a>Proposition 3.1 | Not in this snapshot | — |
| <a name="result-lemma-3.2"></a>Lemma 3.2 | Not in this snapshot | [Proposition 3.1](#result-proposition-3.1) |
| <a name="result-lemma-3.3"></a>Lemma 3.3 | Not in this snapshot | — |
| <a name="result-lemma-3.4"></a>Lemma 3.4 | Not in this snapshot | — |
| <a name="result-corollary-3.5"></a>Corollary 3.5 | Not in this snapshot | [Lemma 3.4](#result-lemma-3.4) |
| <a name="result-lemma-3.6"></a>Lemma 3.6 | Not in this snapshot | — |

## V-shaped solutions

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-lemma-4.1"></a>Lemma 4.1 | Not in this snapshot | — |
| <a name="result-lemma-4.2"></a>Lemma 4.2 | Not in this snapshot | — |
| <a name="result-proposition-4.3"></a>Proposition 4.3 | Not in this snapshot | [Proposition 2.1](#result-proposition-2.1), [Proposition 2.11](#result-proposition-2.11), [Theorem 1.3](#result-theorem-1.3) |

## Shock-location fluctuations

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-lemma-5.1"></a>Lemma 5.1 | Not in this snapshot | — |
| <a name="result-lemma-5.2"></a>Lemma 5.2 | Not in this snapshot | — |
| <a name="result-lemma-5.3"></a>Lemma 5.3 | Not in this snapshot | — |
| <a name="result-lemma-5.4"></a>Lemma 5.4 | Not in this snapshot | [Lemma 5.2](#result-lemma-5.2), [Lemma 5.3](#result-lemma-5.3), [Lemma A.1](#result-lemma-a.1) |
| <a name="result-lemma-5.5"></a>Lemma 5.5 | Not in this snapshot | [Lemma 5.4](#result-lemma-5.4) |

## Appendix A

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-lemma-a.1"></a>Lemma A.1 | Not in this snapshot | — |
| <a name="result-lemma-a.2"></a>Lemma A.2 | Not in this snapshot | — |
