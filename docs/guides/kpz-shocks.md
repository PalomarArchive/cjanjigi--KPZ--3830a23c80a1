# Viscous shock fluctuations in KPZ

Alexander Dunlap and Evan Sorensen. [arXiv:2406.06502v3](https://arxiv.org/abs/2406.06502v3)

[Interactive map](https://cjanjigi.github.io/KPZ/docs/?paper=kpz-shocks) · [Static dependence map](../graphs/paper-results/kpz-shocks.md) · [Paper coverage](../coverage/kpz-shocks.md) · [Notation](../notation.md)

The campaign mapped the paper's results and dependencies and paused before a dedicated Lean implementation. The snapshot includes several prerequisites through the companion formalizations.

| Paper target | Available inputs and remaining work |
| --- | --- |
| Theorem 1.1 and Corollary 1.2 | The main exclusion rules out invariant probability laws supported on V-shaped profiles with positive limiting speed at both ends. The classification then combines this with the earlier extremal alternative. The [ergodicity guide](kpz-ergodicity.md) identifies the unfinished pullback and classification inputs. [Dynkin’s decomposition](dynkin.md) is available for the stationary-law mixture step once its KPZ interfaces are in place. |
| Theorems 1.3 and 1.9(i), (iii) | The stationary and tilted branches need finite-dimensional joint stationarity, the growth and variance controls for the height difference, and the tilt localization argument. In Theorem 1.3 the stationary height difference at zero has a Gaussian limit on the square-root time scale. The stationary variance input can be targeted at the subdiffusive bound needed by the proof. The tilted branch additionally needs the restricted-integral shape result. |
| Theorems 1.4 and 1.9(ii) | The flat-data branch needs the KPZ fixed-point limit and its flat Airy₁/GOE marginal, polymer localization, the half-line solution comparison and, for the shock-location conclusion, spatial increment and global envelope control. |
| Theorems 1.6–1.8 | Pullback attraction and the static two-slope law feed tightness and subsequential convergence. The shock-frame invariance result additionally needs the normalized derivative tilt and the evolution seen from the unique shock location. |

[Brownian invariance](brownian-invariance.md) supplies the pinned scalar law in Proposition 2.8. The [Green-function formalization](greens-cdrp.md) supplies Green-field symmetries, positivity, polymer laws and slope preservation. The [horizon formalization](kpz-horizon.md) supplies the finite-drift laws and finite-projection evolution result used to start the two-slope adapters. The [paper coverage](../coverage/kpz-shocks.md) records the individual numbered targets.
