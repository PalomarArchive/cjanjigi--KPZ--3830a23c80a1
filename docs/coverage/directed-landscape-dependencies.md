# Dependence map for the directed landscape

[Formalization guide](../directed-landscape.md) · [Numbered result coverage](directed-landscape.md) · [Source paper](https://arxiv.org/html/1812.00309v7)

Arrows indicate use in the source argument. The amber nodes are partial or have a closely related Lean result. The grey nodes contain the principal missing ingredients. The [coverage table](directed-landscape.md) describes individual Lean correspondences.

```mermaid
flowchart TD
    M32["3.2 Finite metric composition"]
    M44["4.4 Finite multipath splitting"]
    M41["4.1 Melon invariance"]
    M21["2.1 Airy line ensemble limit"]
    M25["2.5–2.7 Brownian edge estimates"]
    M63["6.3 Airy last passage asymptotics"]
    M71["7.1–7.2 Jump localization and path intersection"]
    M84["8.4 Tightness of the sheet approximations"]
    M85["8.5 Eventual Airy difference identity"]
    M82["8.2 Sheet uniqueness"]
    M83["8.3 Airy sheet existence"]
    M92["9.2 Sheet composition"]
    M103["10.3 Dyadic landscape"]
    M108["10.8 All-time metric composition"]
    M109["10.9 Existence and uniqueness of the law"]
    M112["11.2 Brownian time-increment estimate"]
    M111["11.1 Brownian convergence and coupling"]
    M44 --> M41
    M41 --> M71
    M25 --> M63
    M21 --> M71
    M63 --> M71
    M25 --> M84
    M71 --> M85
    M84 --> M85
    M21 --> M85
    M82 --> M83
    M85 --> M83
    M32 --> M92
    M83 --> M92
    M92 --> M103
    M103 --> M108
    M108 --> M109
    M103 --> M109
    M32 --> M112
    M25 --> M112
    M112 --> M111
    M109 --> M111
    classDef available fill:#d9ede3,stroke:#46715c,color:#163729
    classDef partial fill:#ffedc2,stroke:#9e742d,color:#4b3207
    classDef open fill:#eeeef1,stroke:#727280,color:#2a2930
    class M32 available
    class M44,M41,M25,M84,M108,M109,M112,M111 partial
    class M21,M63,M71,M85,M82,M83,M92,M103 open
```

The existing Lean proof route establishes independence and composition directly on a subsequential Brownian law. It uses conditional dyadic uniqueness to compare laws once the slice marginals match. See the [continuation section](../directed-landscape.md#where-to-resume) for how the Airy identification connects these ingredients.
