module

public import PathLaws.Frozen.KM.OCYGibbs.ExteriorRestriction
public import PathLaws.Polymer.OCY.TodaDoobWeightedComparison
public import PathLaws.Polymer.OCY.TodaEntranceCompactWeakLimitAux
public import PathLaws.Polymer.OCY.TodaEntranceSweepEnvelope
public import PathLaws.Convergence.PositiveTimeWindowExhaustion
public import PathLaws.Polymer.OCY.TodaEntranceCompactWeakLimit
public import PathLaws.BrownianBridgeGibbs.SimultaneousConditionalComparison

/-! Compact exterior observations for the OCY first-curve comparison. -/

@[expose] public section

open Set ContinuousMap Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace PathLaws.Polymer.OCY

variable {N : ℕ} {H a b : ℝ≥0} {δ : ℝ}
variable (hδa : δ ≤ (a : ℝ)) (hab : a ≤ b) (hbH : b ≤ H)

/-- The clamped full exterior of the compact vector path in
`whittaker_doob_compact_weak_tendsto_ocy`. -/
noncomputable def compactClampedExterior (p : C(Icc δ (H : ℝ), Fin (N + 1) → ℝ)) :
    ExteriorPaths N a b := by
  refine (fun i => ⟨fun t => p (projIcc δ H (hδa.trans (hab.trans hbH)) t.1) i.succ, ?_⟩,
    ⟨fun t => p ⟨projIcc δ a hδa t.1.1,
      (projIcc δ a hδa t.1.1).2.1,
      (projIcc δ a hδa t.1.1).2.2.trans (hab.trans hbH)⟩ 0, ?_⟩,
    ⟨fun t => p ⟨projIcc (b : ℝ) H hbH t.1.1,
      hδa.trans ((show (a : ℝ) ≤ b from hab).trans (projIcc (b : ℝ) H hbH t.1.1).2.1),
      (projIcc (b : ℝ) H hbH t.1.1).2.2⟩ 0, ?_⟩)
  all_goals fun_prop

/-- The clamped exterior observation of
`whittaker_doob_compact_weak_tendsto_ocy` is continuous. -/
theorem continuous_compactClampedExterior :
    Continuous (@compactClampedExterior N H a b δ hδa hab hbH) := by
  -- Each component is evaluation after a fixed continuous clamp.
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun q : C(Icc δ (H : ℝ), Fin (N + 1) → ℝ) × PositiveTime =>
      q.1 (projIcc δ H (hδa.trans (hab.trans hbH)) q.2.1) i.succ)
    fun_prop
  · apply Continuous.prodMk
    · apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous (fun q : C(Icc δ (H : ℝ), Fin (N + 1) → ℝ) ×
        {t : PositiveTime // t.1 ≤ (a : ℝ)} =>
        q.1 ⟨projIcc δ a hδa q.2.1.1, (projIcc δ a hδa q.2.1.1).2.1,
          (projIcc δ a hδa q.2.1.1).2.2.trans (hab.trans hbH)⟩ 0)
      fun_prop
    · apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous (fun q : C(Icc δ (H : ℝ), Fin (N + 1) → ℝ) ×
        {t : PositiveTime // (b : ℝ) ≤ t.1} =>
        q.1 ⟨projIcc (b : ℝ) H hbH q.2.1.1,
          hδa.trans ((show (a : ℝ) ≤ b from hab).trans (projIcc (b : ℝ) H hbH q.2.1.1).2.1),
          (projIcc (b : ℝ) H hbH q.2.1.1).2.2⟩ 0)
      fun_prop

/-- The interior restriction of the compact path in
`whittaker_doob_compact_weak_tendsto_ocy`. -/
def compactInterior (p : C(Icc δ (H : ℝ), Fin (N + 1) → ℝ)) :
    C(Icc (a : ℝ) (b : ℝ), ℝ) :=
  ⟨fun t => p ⟨t.1, hδa.trans t.2.1, t.2.2.trans hbH⟩ 0, by fun_prop⟩

/-- The interior restriction used in
`whittaker_doob_compact_weak_tendsto_ocy` is continuous. -/
theorem continuous_compactInterior :
    Continuous (@compactInterior N H a b δ hδa hbH) := by
  -- Restrict time and then evaluate the top coordinate.
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : C(Icc δ (H : ℝ), Fin (N + 1) → ℝ) × Icc (a : ℝ) (b : ℝ) =>
    q.1 ⟨q.2.1, hδa.trans q.2.2.1, q.2.2.2.trans hbH⟩ 0)
  fun_prop

/-- The left exterior time used by `compactRowExterior`, clamped to `[δ,a]`. -/
noncomputable def finiteLeftClamp (hδ : 0 ≤ δ)
    (t : {t : PositiveTime // t.1 ≤ (a : ℝ)}) :
    ↥((Iic a ∪ Ici b) ∩ Iic H) := by
  let s := projIcc δ (a : ℝ) hδa t.1.1
  have hs : 0 ≤ (s : ℝ) := hδ.trans s.2.1
  refine ⟨Real.toNNReal s, ?_, ?_⟩
  · left
    change Real.toNNReal (s : ℝ) ≤ a
    apply NNReal.coe_le_coe.mp
    simpa only [Real.coe_toNNReal _ hs] using s.2.2
  · change Real.toNNReal (s : ℝ) ≤ H
    apply NNReal.coe_le_coe.mp
    simpa only [Real.coe_toNNReal _ hs] using
      s.2.2.trans (show (a : ℝ) ≤ H from hab.trans hbH)

/-- The right exterior time used by `compactRowExterior`, clamped to `[b,H]`. -/
noncomputable def finiteRightClamp
    (t : {t : PositiveTime // (b : ℝ) ≤ t.1}) :
    ↥((Iic a ∪ Ici b) ∩ Iic H) := by
  let s := projIcc (b : ℝ) (H : ℝ) hbH t.1.1
  have hs : 0 ≤ (s : ℝ) := b.coe_nonneg.trans s.2.1
  refine ⟨Real.toNNReal s, ?_, ?_⟩
  · right
    change b ≤ Real.toNNReal (s : ℝ)
    apply NNReal.coe_le_coe.mp
    simpa only [Real.coe_toNNReal _ hs] using s.2.1
  · change Real.toNNReal (s : ℝ) ≤ H
    apply NNReal.coe_le_coe.mp
    simpa only [Real.coe_toNNReal _ hs] using s.2.2

/-- The left clamped time for `compactRowExterior` is continuous. -/
theorem continuous_finiteLeftClamp (hδ : 0 ≤ δ) :
    Continuous (finiteLeftClamp (H := H) (a := a) (b := b) hδa hab hbH hδ) := by
  -- The underlying real projection and conversion to nonnegative time are continuous.
  apply Continuous.subtype_mk
  change Continuous (fun t : {t : PositiveTime // t.1 ≤ (a : ℝ)} =>
    Real.toNNReal (projIcc δ (a : ℝ) hδa t.1.1 : ℝ))
  fun_prop

/-- The right clamped time for `compactRowExterior` is continuous. -/
theorem continuous_finiteRightClamp :
    Continuous (@finiteRightClamp H a b hbH) := by
  -- The underlying real projection and conversion to nonnegative time are continuous.
  apply Continuous.subtype_mk
  change Continuous (fun t : {t : PositiveTime // (b : ℝ) ≤ t.1} =>
    Real.toNNReal (projIcc (b : ℝ) (H : ℝ) hbH t.1.1 : ℝ))
  fun_prop

/-- Extend the full finite exterior in
`whittaker_doob_euclidean_compact_weighted_comparison` by clamping time. -/
noncomputable def finiteClampedExterior (hδ : 0 ≤ δ)
    (o : C(↥((Iic a ∪ Ici b) ∩ Iic H), ℝ) ×
      (Fin N → C(Icc (0 : ℝ) (H : ℝ), ℝ))) : ExteriorPaths N a b := by
  refine (fun i => ⟨fun t => o.2 i ⟨projIcc δ (H : ℝ) (hδa.trans (hab.trans hbH)) t.1,
    hδ.trans (projIcc δ (H : ℝ) (hδa.trans (hab.trans hbH)) t.1).2.1,
    (projIcc δ (H : ℝ) (hδa.trans (hab.trans hbH)) t.1).2.2⟩, ?_⟩,
    o.1.comp ⟨finiteLeftClamp hδa hab hbH hδ, continuous_finiteLeftClamp hδa hab hbH hδ⟩,
    o.1.comp ⟨finiteRightClamp hbH, continuous_finiteRightClamp hbH⟩)
  fun_prop

/-- The clamped full exterior in
`whittaker_doob_euclidean_compact_weighted_comparison` depends continuously on
the finite exterior. -/
theorem continuous_finiteClampedExterior (hδ : 0 ≤ δ) :
    Continuous (@finiteClampedExterior N H a b δ hδa hab hbH hδ) := by
  let : LocallyCompactSpace ↥((Iic a ∪ Ici b) ∩ Iic H) :=
    ((isClosed_Iic.union isClosed_Ici).inter isClosed_Iic).locallyCompactSpace
  -- Each component is evaluation after a fixed continuous time clamp.
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun q : (C(↥((Iic a ∪ Ici b) ∩ Iic H), ℝ) ×
      (Fin N → C(Icc (0 : ℝ) (H : ℝ), ℝ))) × PositiveTime =>
      q.1.2 i ⟨projIcc δ (H : ℝ) (hδa.trans (hab.trans hbH)) q.2.1,
        hδ.trans (projIcc δ (H : ℝ) (hδa.trans (hab.trans hbH)) q.2.1).2.1,
        (projIcc δ (H : ℝ) (hδa.trans (hab.trans hbH)) q.2.1).2.2⟩)
    fun_prop
  · apply Continuous.prodMk
    · exact (ContinuousMap.continuous_precomp _).comp continuous_fst
    · exact (ContinuousMap.continuous_precomp _).comp continuous_fst

/-- The interior restrictions agree on the same Euclidean row path in
`whittaker_doob_euclidean_compact_weighted_comparison`. -/
theorem compactInterior_entranceCompactPath (hδ : 0 ≤ δ)
    (p : C(Iic H, EuclideanSpace ℝ (Fin (N + 1)))) :
    compactInterior hδa hbH (entranceCompactPath N H δ p) =
      compactRowTopSegment H a b hbH (compactEuclideanRowCoordinates H p) := by
  -- On the window, the entrance clamp leaves time unchanged.
  ext t
  have ht : RowLiftAux.rowClamp H t.1 =
      (⟨⟨t.1, a.coe_nonneg.trans t.2.1⟩, t.2.2.trans hbH⟩ : Iic H) := by
    apply Subtype.ext
    apply NNReal.eq
    exact rowClamp_elapsed H t.1 (hδ.trans (hδa.trans t.2.1)) (t.2.2.trans hbH)
  change p (RowLiftAux.rowClamp H t.1) 0 =
    p ⟨⟨t.1, a.coe_nonneg.trans t.2.1⟩, t.2.2.trans hbH⟩ 0
  rw [ht]

/-- The finite and vector exterior observations agree on the same row path in
`whittaker_doob_euclidean_compact_weighted_comparison`. -/
theorem finiteClampedExterior_entranceCompactPath (hδ : 0 ≤ δ)
    (p : C(Iic H, EuclideanSpace ℝ (Fin (N + 1)))) :
    finiteClampedExterior hδa hab hbH hδ
      (compactRowExterior H a b (compactEuclideanRowCoordinates H p)) =
    compactClampedExterior hδa hab hbH (entranceCompactPath N H δ p) := by
  -- At each clamped time, the entrance clamp leaves the time unchanged.
  have ht (r : ℝ) (hr : 0 ≤ r) (hH : r ≤ (H : ℝ)) :
      RowLiftAux.rowClamp H r = (⟨⟨r, hr⟩, hH⟩ : Iic H) := by
    apply Subtype.ext
    apply NNReal.eq
    exact rowClamp_elapsed H r hr hH
  apply Prod.ext
  · funext i
    ext t
    change p ⟨⟨projIcc δ (H : ℝ) (hδa.trans (hab.trans hbH)) t.1,
      hδ.trans (projIcc δ (H : ℝ) (hδa.trans (hab.trans hbH)) t.1).2.1⟩,
      (projIcc δ (H : ℝ) (hδa.trans (hab.trans hbH)) t.1).2.2⟩ i.succ =
      p (RowLiftAux.rowClamp H (projIcc δ (H : ℝ) (hδa.trans (hab.trans hbH)) t.1)) i.succ
    rw [ht]
  · apply Prod.ext
    · ext t
      simp only [finiteClampedExterior, compactRowExterior,
        compactEuclideanRowCoordinates, compactClampedExterior, entranceCompactPath,
        ContinuousMap.coe_comp, ContinuousMap.coe_mk, Function.comp_apply]
      dsimp only [finiteLeftClamp]
      simp only [Real.coe_toNNReal _ (hδ.trans (projIcc δ (a : ℝ) hδa t.1.1).2.1)]
      rw [ht _ (hδ.trans (projIcc δ (a : ℝ) hδa t.1.1).2.1)
        ((projIcc δ (a : ℝ) hδa t.1.1).2.2.trans (show (a : ℝ) ≤ H from hab.trans hbH))]
    · ext t
      simp only [finiteClampedExterior, compactRowExterior,
        compactEuclideanRowCoordinates, compactClampedExterior, entranceCompactPath,
        ContinuousMap.coe_comp, ContinuousMap.coe_mk, Function.comp_apply]
      dsimp only [finiteRightClamp]
      simp only [Real.coe_toNNReal _ (b.coe_nonneg.trans (projIcc (b : ℝ) H hbH t.1.1).2.1)]
      rw [ht _ (b.coe_nonneg.trans (projIcc (b : ℝ) H hbH t.1.1).2.1)
        (projIcc (b : ℝ) H hbH t.1.1).2.2]

/-- The clamped exterior in `whittaker_doob_compact_weak_tendsto_ocy` tends
to the full exterior as the positive windows exhaust time. -/
theorem compactClampedExterior_tendsto (D : ℕ → ℝ) (K : ℕ → ℝ≥0)
    (hDpos : ∀ n, 0 < D n) (hDa : ∀ n, D n ≤ (a : ℝ))
    (hab : a ≤ b) (hbK : ∀ n, b ≤ K n)
    (hD : Filter.Tendsto D Filter.atTop (nhds 0))
    (hK : Filter.Tendsto (fun n => (K n : ℝ)) Filter.atTop Filter.atTop)
    (p : EnsemblePaths N) :
    Filter.Tendsto (fun n => compactClampedExterior (hDa n) hab (hbK n)
      (ocyCompactPath N (K n) (D n) (hDpos n) p)) Filter.atTop
      (nhds (exteriorRestriction N a b p)) := by
  -- On each positive window the lower paths and both exterior pieces agree.
  rw [nhds_prod_eq, Filter.tendsto_prod_iff']
  constructor
  · apply tendsto_pi_nhds.mpr
    intro i
    apply PathLaws.tendsto_continuousMap_of_eqOn_positive_windows
      (fun t : PositiveTime => t.1) continuous_subtype_val (fun t => t.2) D
      (fun n => (K n : ℝ)) hD hK
    intro n t ht
    change p i.succ ⟨projIcc (D n) (K n) ((hDa n).trans (hab.trans (hbK n))) t.1, _⟩ = p i.succ t
    apply congrArg (p i.succ)
    exact Subtype.ext (congrArg (fun x : Icc (D n) (K n : ℝ) => (x : ℝ))
      (projIcc_of_mem ((hDa n).trans (hab.trans (hbK n))) ht))
  · rw [nhds_prod_eq, Filter.tendsto_prod_iff']
    constructor
    · apply PathLaws.tendsto_continuousMap_of_eqOn_positive_windows
        (fun t : {t : PositiveTime // t.1 ≤ (a : ℝ)} => t.1.1)
        (continuous_subtype_val.comp continuous_subtype_val) (fun t => t.1.2) D
        (fun n => (K n : ℝ)) hD hK
      intro n t ht
      change p 0 ⟨projIcc (D n) a (hDa n) t.1.1, _⟩ = p 0 t.1
      apply congrArg (p 0)
      exact Subtype.ext (congrArg (fun x : Icc (D n) (a : ℝ) => (x : ℝ))
        (projIcc_of_mem (hDa n) ⟨ht.1, t.2⟩))
    · apply PathLaws.tendsto_continuousMap_of_eqOn_positive_windows
        (fun t : {t : PositiveTime // (b : ℝ) ≤ t.1} => t.1.1)
        (continuous_subtype_val.comp continuous_subtype_val) (fun t => t.1.2) D
        (fun n => (K n : ℝ)) hD hK
      intro n t ht
      change p 0 ⟨projIcc (b : ℝ) (K n : ℝ) (hbK n) t.1.1, _⟩ = p 0 t.1
      apply congrArg (p 0)
      exact Subtype.ext (congrArg (fun x : Icc (b : ℝ) (K n : ℝ) => (x : ℝ))
        (projIcc_of_mem (show (b : ℝ) ≤ (K n : ℝ) from hbK n) ⟨t.2, ht.2⟩))

/-- `RNFKeqnSpec`: the compact endpoint bridge integrates every bounded
continuous test. -/
theorem compactBridgeTest_integrable (hablt : a < b)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (f : C(Icc (a : ℝ) (b : ℝ), ℝ) →ᵇ ℝ)
    (p : C(Icc δ (H : ℝ), Fin (N + 1) → ℝ)) :
    Integrable f (PathLaws.brownianBridgeLaw (show (a : ℝ) < b from hablt)
      (p ⟨a, hδa, hab.trans hbH⟩ 0) (p ⟨b, hδa.trans hab, hbH⟩ 0) W :
      Measure C(Icc (a : ℝ) (b : ℝ), ℝ)) := by
  -- A bounded continuous test is integrable under every probability law.
  exact f.integrable _

/-- `RNFKeqnSpec`: the free-bridge expectation in `whittaker_doob_compact_weak_tendsto_ocy`,
as a bounded continuous test of the compact vector path. -/
noncomputable def compactBridgeTest (hablt : a < b)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (f : C(Icc (a : ℝ) (b : ℝ), ℝ) →ᵇ ℝ) :
    C(Icc δ (H : ℝ), Fin (N + 1) → ℝ) →ᵇ ℝ := by
  let e₀ : C(Icc δ (H : ℝ), Fin (N + 1) → ℝ) → ℝ :=
    fun p => p ⟨a, hδa, hab.trans hbH⟩ 0
  let e₁ : C(Icc δ (H : ℝ), Fin (N + 1) → ℝ) → ℝ :=
    fun p => p ⟨b, hδa.trans hab, hbH⟩ 0
  have he₀ : Continuous e₀ := (continuous_apply 0).comp (continuous_eval_const _)
  have he₁ : Continuous e₁ := (continuous_apply 0).comp (continuous_eval_const _)
  let B := fun p => ∫ v, f v ∂(PathLaws.brownianBridgeLaw
    (show (a : ℝ) < b from hablt) (e₀ p) (e₁ p) W :
    Measure C(Icc (a : ℝ) (b : ℝ), ℝ))
  have hB : Continuous B :=
    PathLaws.BrownianBridgeGibbs.continuous_bridge_expectation_of_endpoints
      (show (a : ℝ) < b from hablt) W f e₀ e₁ he₀ he₁
  -- Endpoint continuity and the uniform integral bound make this a bounded continuous test.
  exact BoundedContinuousFunction.mkOfBound ⟨B, hB⟩ (2 * ‖f‖) (by
    intro x y
    have hx : ‖B x‖ ≤ ‖f‖ := f.norm_integral_le_norm _
    have hy : ‖B y‖ ≤ ‖f‖ := f.norm_integral_le_norm _
    calc
      dist (B x) (B y) ≤ ‖B x‖ + ‖B y‖ := dist_le_norm_add_norm _ _
      _ ≤ 2 * ‖f‖ := by linarith)

/-- The interior test in `whittaker_doob_compact_weak_tendsto_ocy` pulled
back to the compact vector path. -/
def compactInteriorTest (f : C(Icc (a : ℝ) (b : ℝ), ℝ) →ᵇ ℝ) :
    C(Icc δ (H : ℝ), Fin (N + 1) → ℝ) →ᵇ ℝ :=
  f.compContinuous ⟨compactInterior hδa hbH, continuous_compactInterior hδa hbH⟩

/-- Both weighted compact tests in `whittaker_doob_compact_weak_tendsto_ocy`
are integrable under every probability law on the compact vector carrier. -/
theorem compact_weighted_tests_integrable (hablt : a < b)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (f : C(Icc (a : ℝ) (b : ℝ), ℝ) →ᵇ ℝ)
    (g : ExteriorPaths N a b →ᵇ ℝ)
    (μ : ProbabilityMeasure C(Icc δ (H : ℝ), Fin (N + 1) → ℝ)) :
    Integrable (fun p => g (compactClampedExterior hδa hab hbH p) *
      compactBridgeTest hδa hab hbH hablt W f p) (μ : Measure _) ∧
    Integrable (fun p => g (compactClampedExterior hδa hab hbH p) *
      f (compactInterior hδa hbH p)) (μ : Measure _) := by
  -- Bounded continuous pullbacks are integrable under probability measures.
  let G := g.compContinuous ⟨compactClampedExterior hδa hab hbH,
    continuous_compactClampedExterior hδa hab hbH⟩
  constructor
  · convert BoundedContinuousFunction.integrable (μ : Measure _)
      (G * compactBridgeTest hδa hab hbH hablt W f) using 1
    ext p
    rfl
  · convert BoundedContinuousFunction.integrable (μ : Measure _)
      (G * compactInteriorTest hδa hbH f) using 1
    ext p
    rfl

/-- `RNFKeqnSpec`: the bridge test in `whittaker_doob_euclidean_compact_weighted_comparison`
has the same endpoints after the entrance-window restriction. -/
theorem compactBridgeTest_entranceCompactPath (hδ : 0 ≤ δ) (hablt : a < b)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (f : C(Icc (a : ℝ) (b : ℝ), ℝ) →ᵇ ℝ)
    (p : C(Iic H, EuclideanSpace ℝ (Fin (N + 1)))) :
    Integrable f (PathLaws.brownianBridgeLaw (show (a : ℝ) < b from hablt)
        ((compactRowExterior H a b (compactEuclideanRowCoordinates H p)).1
          ⟨a, Or.inl le_rfl, hab.trans hbH⟩)
        ((compactRowExterior H a b (compactEuclideanRowCoordinates H p)).1
          ⟨b, Or.inr le_rfl, hbH⟩) W : Measure C(Icc (a : ℝ) (b : ℝ), ℝ)) ∧
    compactBridgeTest hδa hab hbH hablt W f (entranceCompactPath N H δ p) =
      ∫ v, f v ∂(PathLaws.brownianBridgeLaw (show (a : ℝ) < b from hablt)
        ((compactRowExterior H a b (compactEuclideanRowCoordinates H p)).1
          ⟨a, Or.inl le_rfl, hab.trans hbH⟩)
        ((compactRowExterior H a b (compactEuclideanRowCoordinates H p)).1
          ⟨b, Or.inr le_rfl, hbH⟩) W : Measure C(Icc (a : ℝ) (b : ℝ), ℝ)) := by
  -- The endpoint bridge is a probability law, and the clamp fixes its endpoints.
  refine ⟨f.integrable _, ?_⟩
  have hs := compactInterior_entranceCompactPath hδa hbH hδ p
  have hleft := congrArg (fun q : C(Icc (a : ℝ) (b : ℝ), ℝ) => q ⟨a, le_rfl, hab⟩) hs
  have hright := congrArg (fun q : C(Icc (a : ℝ) (b : ℝ), ℝ) => q ⟨b, hab, le_rfl⟩) hs
  change p (RowLiftAux.rowClamp H a) 0 = p ⟨a, hab.trans hbH⟩ 0 at hleft
  change p (RowLiftAux.rowClamp H b) 0 = p ⟨b, hbH⟩ 0 at hright
  change (∫ v, f v ∂(PathLaws.brownianBridgeLaw (show (a : ℝ) < b from hablt)
    (p (RowLiftAux.rowClamp H a) 0) (p (RowLiftAux.rowClamp H b) 0) W :
      Measure C(Icc (a : ℝ) (b : ℝ), ℝ))) = _
  rw [hleft, hright]
  rfl

/-- The weighted inequality of `whittaker_doob_euclidean_compact_weighted_comparison`
after restriction to the compact vector path, including integrability. -/
theorem compact_entrance_weighted_comparison (hδ : 0 ≤ δ) (hablt : a < b)
    (ψ : TodaState N → ℝ) (hψ : ∀ x, whittaker_value N x (ψ x))
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun t w => w t) (W : Measure C(ℝ≥0, ℝ)))
    (x : TodaState N) (f : C(Icc (a : ℝ) (b : ℝ), ℝ) →ᵇ ℝ) (hf : Monotone f)
    (g : ExteriorPaths N a b →ᵇ ℝ) (hg : ∀ o, 0 ≤ g o) :
    let R := fun (w : InputPaths N) =>
      Real.exp (-(∫ s : ℝ in 0..(H : ℝ), ∑ i : Fin N,
        Real.exp ((x i.succ + w i.succ s.toNNReal) -
          (x i.castSucc + w i.castSucc s.toNNReal)))) *
        ψ (fun i => x i + w i H) / ψ x
    let Q := (brownianInputLaw N W).withDensity (fun w => ENNReal.ofReal (R w))
    let M := Q.map (fun w => entranceCompactPath N H δ (compactEuclideanBrownianInput H x w))
    (∀ w : InputPaths N, IntervalIntegrable (fun s : ℝ => ∑ i : Fin N,
      Real.exp ((x i.succ + w i.succ s.toNNReal) -
        (x i.castSucc + w i.castSucc s.toNNReal))) volume 0 (H : ℝ)) ∧
    Integrable (fun p => g (compactClampedExterior hδa hab hbH p) *
      compactBridgeTest hδa hab hbH hablt W f p) M ∧
    Integrable (fun p => g (compactClampedExterior hδa hab hbH p) *
      f (compactInterior hδa hbH p)) M ∧
    (∫ p, g (compactClampedExterior hδa hab hbH p) *
      compactBridgeTest hδa hab hbH hablt W f p ∂M) ≤
    ∫ p, g (compactClampedExterior hδa hab hbH p) * f (compactInterior hδa hbH p) ∂M := by
  classical
  dsimp only
  let R := fun (w : InputPaths N) =>
    Real.exp (-(∫ s : ℝ in 0..(H : ℝ), ∑ i : Fin N,
      Real.exp ((x i.succ + w i.succ s.toNNReal) -
        (x i.castSucc + w i.castSucc s.toNNReal)))) *
      ψ (fun i => x i + w i H) / ψ x
  let Q := (brownianInputLaw N W).withDensity (fun w => ENNReal.ofReal (R w))
  let S := compactEuclideanBrownianInput H x
  let E := entranceCompactPath N H δ
  let μ := Q.map S
  let M := Q.map (fun w => E (S w))
  let G := g.compContinuous ⟨finiteClampedExterior hδa hab hbH hδ,
    continuous_finiteClampedExterior hδa hab hbH hδ⟩
  -- Pull the exterior weight back to the finite exterior and use the finite-start comparison.
  obtain ⟨hpot, _, _, _, _, _, hcomp⟩ :=
    whittaker_doob_euclidean_compact_weighted_comparison N ψ hψ W hW x H a b hablt hbH
  refine ⟨fun w => (hpot w).2, ?_⟩
  obtain ⟨_, _, _, hli, hri, hle⟩ := hcomp G (fun o => hg _) f hf
  have hE : Measurable E := measurable_entranceCompactPath N H δ
  have hS : Measurable S := (continuous_compactEuclideanBrownianInput H x).measurable
  have hmap : M = μ.map E := by
    exact (Measure.map_map hE hS).symm
  -- Both observations and the bridge endpoints agree on each finite row path.
  have hleft (p : C(Iic H, EuclideanSpace ℝ (Fin (N + 1)))) :
      G (compactRowExterior H a b (compactEuclideanRowCoordinates H p)) *
          (∫ v, f v ∂(PathLaws.brownianBridgeLaw (show (a : ℝ) < b from hablt)
            ((compactRowExterior H a b (compactEuclideanRowCoordinates H p)).1
              ⟨a, Or.inl le_rfl, hab.trans hbH⟩)
            ((compactRowExterior H a b (compactEuclideanRowCoordinates H p)).1
              ⟨b, Or.inr le_rfl, hbH⟩) W : Measure C(Icc (a : ℝ) (b : ℝ), ℝ))) =
        g (compactClampedExterior hδa hab hbH (E p)) *
          compactBridgeTest hδa hab hbH hablt W f (E p) := by
    change g (finiteClampedExterior hδa hab hbH hδ
      (compactRowExterior H a b (compactEuclideanRowCoordinates H p))) * _ = _
    rw [finiteClampedExterior_entranceCompactPath hδa hab hbH hδ p,
      (compactBridgeTest_entranceCompactPath hδa hab hbH hδ hablt W f p).2]
  have hright (p : C(Iic H, EuclideanSpace ℝ (Fin (N + 1)))) :
      G (compactRowExterior H a b (compactEuclideanRowCoordinates H p)) *
          f (compactRowTopSegment H a b hbH (compactEuclideanRowCoordinates H p)) =
        g (compactClampedExterior hδa hab hbH (E p)) * f (compactInterior hδa hbH (E p)) := by
    change g (finiteClampedExterior hδa hab hbH hδ
      (compactRowExterior H a b (compactEuclideanRowCoordinates H p))) * _ = _
    rw [finiteClampedExterior_entranceCompactPath hδa hab hbH hδ p,
      compactInterior_entranceCompactPath hδa hbH hδ p]
  have hLm : Measurable (fun p => g (compactClampedExterior hδa hab hbH p) *
      compactBridgeTest hδa hab hbH hablt W f p) :=
    ((g.continuous.comp (continuous_compactClampedExterior hδa hab hbH)).mul
      (compactBridgeTest hδa hab hbH hablt W f).continuous).measurable
  have hRm : Measurable (fun p => g (compactClampedExterior hδa hab hbH p) *
      f (compactInterior hδa hbH p)) :=
    ((g.continuous.comp (continuous_compactClampedExterior hδa hab hbH)).mul
      (f.continuous.comp (continuous_compactInterior hδa hbH))).measurable
  change Integrable _ μ at hli hri
  change (∫ p, _ ∂μ) ≤ ∫ p, _ ∂μ at hle
  change Integrable _ M ∧ Integrable _ M ∧ (∫ p, _ ∂M) ≤ ∫ p, _ ∂M
  simp only [hmap]
  constructor
  · apply (integrable_map_measure hLm.aestronglyMeasurable hE.aemeasurable).2
    convert hli using 1
    funext p
    exact (hleft p).symm
  constructor
  · apply (integrable_map_measure hRm.aestronglyMeasurable hE.aemeasurable).2
    convert hri using 1
    funext p
    exact (hright p).symm
  · rw [integral_map hE.aemeasurable hLm.aestronglyMeasurable,
      integral_map hE.aemeasurable hRm.aestronglyMeasurable]
    simpa only [← hleft, ← hright] using hle

/-- The finite-start comparison passes to the OCY compact pushforward by
`whittaker_doob_compact_weak_tendsto_ocy`, with both tests integrable. -/
theorem ocy_compact_weighted_comparison (hδ : 0 < δ) (hablt : a < b)
    (T : OCYTransform N) (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun t w => w t) (W : Measure C(ℝ≥0, ℝ)))
    (f : C(Icc (a : ℝ) (b : ℝ), ℝ) →ᵇ ℝ) (hf : Monotone f)
    (g : ExteriorPaths N a b →ᵇ ℝ) (hg : ∀ o, 0 ≤ g o) :
    let μ := (brownianInputLaw N W).map (fun w => ocyCompactPath N H δ hδ (T.1 w))
    Integrable (fun p => g (compactClampedExterior hδa hab hbH p) *
      compactBridgeTest hδa hab hbH hablt W f p) μ ∧
    Integrable (fun p => g (compactClampedExterior hδa hab hbH p) *
      f (compactInterior hδa hbH p)) μ ∧
    (∫ p, g (compactClampedExterior hδa hab hbH p) *
      compactBridgeTest hδa hab hbH hablt W f p ∂μ) ≤
    ∫ p, g (compactClampedExterior hδa hab hbH p) * f (compactInterior hδa hbH p) ∂μ := by
  classical
  obtain ⟨ψ, _, hψ, _⟩ := exists_smooth_whittaker_doob_interior_top_domination N
  -- The weak-limit law uses exactly the supplied OCY transform.
  obtain ⟨_, P, Q, hP, hQ, hweak⟩ :=
    whittaker_doob_compact_weak_tendsto_ocy N H δ hδ W hW ψ hψ T
  let G := g.compContinuous ⟨compactClampedExterior hδa hab hbH,
    continuous_compactClampedExterior hδa hab hbH⟩
  let L := G * compactBridgeTest hδa hab hbH hablt W f
  let D := G * compactInteriorTest hδa hbH f
  -- The probability weak-convergence criterion passes both bounded continuous weighted tests to the limit.
  have hL : Tendsto (fun n => ∫ p, L p ∂(P n : Measure _)) atTop
      (𝓝 (∫ p, L p ∂(Q : Measure _))) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak) L
  have hD : Tendsto (fun n => ∫ p, D p ∂(P n : Measure _)) atTop
      (𝓝 (∫ p, D p ∂(Q : Measure _))) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak) D
  have hpre : ∀ n, (∫ p, L p ∂(P n : Measure _)) ≤ ∫ p, D p ∂(P n : Measure _) := by
    intro n
    have h := (compact_entrance_weighted_comparison hδa hab hbH hδ.le hablt ψ hψ W hW
      (entranceRow N (n : ℝ)) f hf g hg).2.2.2
    have hLf : (L : C(Icc δ (H : ℝ), Fin (N + 1) → ℝ) → ℝ) =
        fun p => g (compactClampedExterior hδa hab hbH p) *
          compactBridgeTest hδa hab hbH hablt W f p := by
      funext p
      rfl
    have hDf : (D : C(Icc δ (H : ℝ), Fin (N + 1) → ℝ) → ℝ) =
        fun p => g (compactClampedExterior hδa hab hbH p) * f (compactInterior hδa hbH p) := by
      funext p
      rfl
    simp only [hLf, hDf]
    rw [hP n]
    simpa only [compactEuclideanBrownianInput, zero_add] using h
  have hlimit := le_of_tendsto_of_tendsto hL hD (Eventually.of_forall hpre)
  have hint := compact_weighted_tests_integrable hδa hab hbH hablt W f g Q
  rw [hQ] at hint hlimit
  exact ⟨hint.1, hint.2, hlimit⟩

end PathLaws.Polymer.OCY
end
