# Dependencies between the papers

An arrow means that the source result supplies an input to the receiving argument. Dashed arrows show an input whose indicated interface is still open or deferred in the Lean snapshot. See each guide for exact scope.

```mermaid
flowchart TD
    Green["Green kernel, superposition, and strict total positivity"]
    BI["Brownian invariance for pinned KPZ heights"]
    Extreme["Stationary Markov and Gibbs decomposition"]
    Ergodicity["Original-noise Busemann process and KPZ attraction"]
    Horizon["KPZ horizon and jointly invariant measures"]
    DL["Airy sheet and directed landscape"]
    Flat["Flat KPZ fixed-point limit and its GOE marginal"]
    Shock["Viscous shock classification and fluctuations"]
    Green --> BI
    Green --> Ergodicity
    Green --> Horizon
    Green --> Shock
    BI --> Ergodicity
    BI --> Shock
    Extreme --> Shock
    Ergodicity -.-> Horizon
    Ergodicity -.-> Shock
    Horizon -.-> Shock
    DL -.-> Horizon
    Flat -.-> Shock
```

- The [Green-function](guides/greens-cdrp.md) kernels supply the pinned evolution, and strict total positivity is used to preserve the order of pairs in the shock paper.
- The [Brownian-invariance](guides/brownian-invariance.md) restart theorem supplies a stationary Brownian initial law and its independence from future noise. Shock Proposition 2.8 uses the scalar stationarity conclusion.
- The [ergodicity and synchronization](guides/kpz-ergodicity.md) attraction and original-noise Busemann results feed the [horizon](guides/kpz-horizon.md) field identification and shock classification. [Dynkin's theorem](guides/dynkin.md) supplies the general stationary-law decomposition used in the shock occupation-mixture argument.
- The [directed landscape](directed-landscape.md) construction is an input to the horizon paper's deferred Appendix B. The [viscous shock](guides/kpz-shocks.md) flat branch needs a separate KPZ equation-to-fixed-point convergence theorem and the flat one-point law.
