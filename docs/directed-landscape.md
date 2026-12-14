# The directed landscape

Duncan Dauvergne, Janosch Ortmann, and Bálint Virág, *The directed landscape*, Acta Mathematica 229 (2022), 201–285. The core target is Definition 10.1 and Theorem 10.9. Construct a continuous random field on ordered time pairs whose disjoint time slabs are independent, whose fixed-slab laws are scaled Airy sheets, and whose values compose by an attained spatial maximum simultaneously over all strictly ordered triples of times. Theorem 10.9 asserts that this law exists and is unique. [Paper](https://arxiv.org/abs/1812.00309v7)

[Interactive map](https://cjanjigi.github.io/KPZ/docs/?paper=directed-landscape) · [Static dependence map](graphs/paper-results/directed-landscape.md) · [Paper coverage](coverage/directed-landscape.md) · [Dependency map](coverage/directed-landscape-dependencies.md) · [Work index](directed-landscape-index.md) · [Continuation in another checkout](continuation.md)

**The construction is incomplete.** The Brownian approximation yields a subsequential law with composition and slab independence. The uniqueness argument requires prescribed adjacent dyadic slab laws. Identification of these laws with scaled Airy sheets remains open.

The attained composition conclusion is
```math
\mathcal L(x,r;y,t)
  = \max_{z\in\mathbb R}\{\mathcal L(x,r;z,s)+\mathcal L(z,s;y,t)\},
  \qquad r<s<t.
```

The Lean uniqueness result asserts equality of two laws on continuous fields under matching adjacent dyadic slab laws, independence along each dyadic partition, and attained composition. The metric-composition theorem supplies the latter two inputs for the Brownian subsequential law. The fixed-rank coalescence theorem concerns equal-spacing bridge endpoints tending to a common point at each end and weak convergence on continuous path space. Identifying the Airy edge requires an additional large-rank limit.

## Where to start in Lean

| Paper area | Existing implementation and scope |
| --- | --- |
| §§2–3, finite paths | [Finite simplex](../PathLaws/LastPassage/FiniteSimplex.lean), [extrema](../PathLaws/LastPassage/FiniteExtrema.lean), and [frozen interfaces](../PathLaws/Frozen/DL/). The value uses a compact weak jump simplex of continuous row profiles, allowing equal jump times and degenerate intervals. Both common-row and adjacent-row composition are available. |
| §§4–5, melon calculus | [Finite row splitting for disjoint families](../PathLaws/LastPassage/FiniteDisjointFamilyRowSplit.lean), [Greene endpoint identity](../PathLaws/LastPassage/PitmanGreeneEndpoint.lean), [Brownian melon law](../PathLaws/LastPassage/BrownianMelonLaw.lean), and [rescaled melon](../PathLaws/LastPassage/RescaledBrownianMelon.lean). The rescaled path-law and guarded Greene readouts are available. |
| §2.1, bridge route toward the Airy edge | [Killed path disintegration](../PathLaws/LastPassage/BrownianChamberBridge.lean), [Vandermonde Doob kernel](../PathLaws/LastPassage/BrownianChamberDoob.lean), [entrance law](../PathLaws/LastPassage/BrownianChamberDoobEntrance.lean), and [coalesced bridge weak limit](../PathLaws/LastPassage/BrownianCoalescedBridgeWeakLimit.lean). The last file proves `brownianCoalescedBridgePathLaw_tendsto` for fixed finite rank and positive duration as equally spaced bridge endpoints coalesce. The [edge law transfer](../PathLaws/LastPassage/BrownianBridgeEdgeLawTransfer.lean) consumes convergence of the bridge edge inputs. |
| §§9–11, Brownian approximations | [Grid time tails](../PathLaws/LastPassage/BrownianPublicTimeTail.lean), [interpolant comparison](../PathLaws/LastPassage/BrownianTemporalGridContinuumUniform.lean), and [global subsequential limit](../PathLaws/LastPassage/BrownianTemporalGridGlobalLimit.lean). Reuse the finite-increment and interpolation machinery for the Brownian approximation in §11. |
| §§10–11, limit geometry | [Composition and slab independence](../PathLaws/LastPassage/BrownianContinuumLimitMetricComposition.lean) gives both on the same subsequential law via `brownian_limit_slab_independence_and_metric_composition`. [Fixed-slab marginal transfer](../PathLaws/LastPassage/BrownianContinuumFixedSlabLimit.lean) takes a unit-field limit as input. |
| §10, uniqueness | [`continuumLandscapeLaw_unique`](../PathLaws/LastPassage/ContinuumLandscapeLawUniqueness.lean) compares two laws with matching adjacent dyadic slice marginals, independence, and attained composition. Finite dyadic reconstruction and dense evaluations determine the law. |

## Where to resume

1. **Airy line ensemble (§2.1).** Prove the large-rank bridge edge limit in the continuous path topology and connect it to the Brownian melon. Use the fixed-rank coalesced bridge limit to obtain the input bridge law, and the Brownian bridge-to-motion edge transfer to fix the scaling. Verify the finite block normalization, then establish the needed Airy Gibbs, absolute-continuity, shifted stationarity and reflection inputs. The source bridge edge limit is Corwin–Hammond, Definition 2.13 and Theorem 3.1. In unit-duration bridge coordinates with profile $P$, the normalization to compare with the Lean adapter is $2n^{1/6}(P((1+yn^{-1/3})/2)-\sqrt n)$. [Corwin–Hammond](https://arxiv.org/abs/1108.2291)
2. **Airy last passage (§§6–7).** Prove the restricted bridge approximation and close-gap estimates used in §6. The working route uses gap threshold $k^{-8/21}$, time mesh of order $k^{-6/7}$ on a fixed interval, and blocks of order $k^{1/7}$ lines. Control the modulus over the top $k$ lines with summable exceptional probabilities after the union bound. Obtain a two-sided Airy last-passage estimate, then prove the reverse-melon comparison, jump localization and nearby-start intersection. These feed the eventual identity for Airy last-passage differences.
3. **Airy sheet (§§8–9).** Establish the eventual rational difference identity for coupled subsequential limits and recover the additive constant using ergodic averaging of the top line. Prove unit-slab convergence and the scaled sheet and composition identities that are consumed by the landscape construction.
4. **Landscape (§§10–11).** Identify the marginal of each adjacent dyadic slice of the existing subsequential law with the appropriate scaled sheet. Apply the uniqueness argument using the independence and composition already proved on the same law. Check any remaining source-facing convergence, compact error moments and coupling against Theorem 11.1 before claiming that theorem.

The work used construction-strength Brownian tail estimates via a stationary Brownian LPP and mixed-boundary rate-change argument. The Tracy–Widom identification and sharper cubic lower tail were outside this route, along with the geodesic and geodesic-convergence theorems in §§12–13 and subsequent fixed-point applications.

## Technical notes for continuation

- [Finite-slice coordinates and estimates](finite-slice.md) records the normalization, shared-row seam argument and localization bounds used to organize the approach to §11.2.
- [Source checks to carry forward](source-checks.md) records mathematical details to verify when extending the formalization, including the §6 summability issue.
- [Merged DOV work index](directed-landscape-index.md) traces the development tasks to the corresponding Lean files at the snapshot. The current files supersede intermediate worktree copies.
