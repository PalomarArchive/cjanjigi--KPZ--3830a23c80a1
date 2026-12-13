module

public import PathLaws.Provider.KM.OCYGibbs.OcyFirstCurveDominatesFreeBridgeAux
public import PathLaws.Frozen.KM.OCYGibbs.ConditionalTopLaw
public import PathLaws.Frozen.KM.OCYGibbs.FreeTopBridge

/-! Continuity of the actual OCY interior and exterior observations. -/

@[expose] public section

open Set ContinuousMap MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal BoundedContinuousFunction Topology

namespace PathLaws.Polymer.OCY

/-- `NeilGibbsprop`: the interior observation in `conditionalTopLaw` is continuous. -/
theorem continuous_topSegment (N : ℕ) (a b : ℝ) (ha : 0 < a) :
    Continuous (topSegment N a b ha) := by
  -- Evaluate the top curve continuously at each point of the segment.
  let : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : EnsemblePaths N × Icc a b =>
    p.1 0 ⟨p.2.1, ha.trans_le p.2.2.1⟩)
  have hc : Continuous (fun s : Icc a b => (⟨s.1, ha.trans_le s.2.1⟩ : PositiveTime)) := by
    fun_prop
  exact continuous_eval.comp
    (((continuous_apply (0 : Fin (N + 1)) : Continuous (fun η : EnsemblePaths N => η 0)).comp continuous_fst).prodMk
      (hc.comp continuous_snd))

/-- `NeilGibbsprop`: the full exterior observation in `conditionalTopLaw` is continuous. -/
theorem continuous_exteriorRestriction (N : ℕ) (a b : ℝ) :
    Continuous (exteriorRestriction N a b) := by
  -- The lower curves and both top-curve restrictions vary continuously.
  let : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace
  apply Continuous.prodMk
  · exact continuous_pi fun i => continuous_apply i.succ
  · apply Continuous.prodMk
    · apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous (fun p : EnsemblePaths N × {t : PositiveTime // t.1 ≤ a} => p.1 0 p.2.1)
      exact continuous_eval.comp
        (((continuous_apply (0 : Fin (N + 1))).comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))
    · apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous (fun p : EnsemblePaths N × {t : PositiveTime // b ≤ t.1} => p.1 0 p.2.1)
      exact continuous_eval.comp
        (((continuous_apply (0 : Fin (N + 1))).comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))

/-- `NeilGibbsprop`: the compact interior in `ocy_compact_weighted_comparison` is the actual
top segment of the same ensemble. -/
theorem compactInterior_ocyCompactPath {N : ℕ} {H a b : ℝ≥0} {δ : ℝ}
    (hδ : 0 < δ) (hδa : δ ≤ (a : ℝ)) (hbH : b ≤ H)
    (ha : 0 < (a : ℝ)) (p : EnsemblePaths N) :
    compactInterior hδa hbH (ocyCompactPath N H δ hδ p) =
      topSegment N a b ha p := by
  -- Both restrictions evaluate the same top curve at the same time.
  ext t
  rfl

/-- `RNFKeqnSpec`: the compact bridge test in `ocy_compact_weighted_comparison` uses the
actual endpoint bridge of the same ensemble. -/
theorem compactBridgeTest_ocyCompactPath {N : ℕ} {H a b : ℝ≥0} {δ : ℝ}
    (hδ : 0 < δ) (hδa : δ ≤ (a : ℝ)) (hab : a ≤ b) (hbH : b ≤ H)
    (ha : 0 < (a : ℝ)) (hablt : a < b)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (f : C(Icc (a : ℝ) (b : ℝ), ℝ) →ᵇ ℝ) (p : EnsemblePaths N) :
    Integrable f (freeTopBridge N a b ha (show (a : ℝ) < b from hablt) W p :
      Measure (SegmentPaths a b)) ∧
    compactBridgeTest hδa hab hbH hablt W f (ocyCompactPath N H δ hδ p) =
      ∫ v, f v ∂(freeTopBridge N a b ha (show (a : ℝ) < b from hablt) W p :
        Measure (SegmentPaths a b)) := by
  -- Restriction to the window preserves both endpoint evaluations.
  exact ⟨f.integrable _, rfl⟩

/-- `NeilGibbsprop`: the weighted comparison in `ocy_compact_weighted_comparison` extends to
the full exterior, with integrability of both tested expectations. -/
theorem ocy_weighted_comparison (N : ℕ) (T : OCYTransform N)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun t w => w t) (W : Measure C(ℝ≥0, ℝ)))
    (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (f : C(Icc a b, ℝ) →ᵇ ℝ) (hf : Monotone f)
    (g : ExteriorPaths N a b →ᵇ ℝ) (hg : ∀ o, 0 ≤ g o) :
    let μ := brownianInputLaw N W
    let O := fun w => exteriorRestriction N a b (T.1 w)
    let V := fun w => topSegment N a b ha (T.1 w)
    let B := fun w => ∫ v, f v ∂(freeTopBridge N a b ha hab W (T.1 w) :
      Measure (SegmentPaths a b))
    (∀ w, Integrable f (freeTopBridge N a b ha hab W (T.1 w) :
      Measure (SegmentPaths a b))) ∧
    Integrable (fun w => g (O w) * B w) μ ∧
    Integrable (fun w => g (O w) * f (V w)) μ ∧
    (∫ w, g (O w) * B w ∂μ) ≤ ∫ w, g (O w) * f (V w) ∂μ := by
  classical
  let : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace
  let : LocallyCompactSpace {t : PositiveTime // t.1 ≤ a} :=
    (isClosed_le continuous_subtype_val continuous_const).locallyCompactSpace
  let : LocallyCompactSpace {t : PositiveTime // b ≤ t.1} :=
    (isClosed_le continuous_const continuous_subtype_val).locallyCompactSpace
  let A : ℝ≥0 := ⟨a, ha.le⟩
  let C : ℝ≥0 := ⟨b, (ha.trans hab).le⟩
  -- Choose positive windows exhausting the positive time axis.
  let D : ℕ → ℝ := fun n => a / ((n : ℝ) + 2)
  let K : ℕ → ℝ≥0 := fun n => C + (n : ℝ≥0) + 1
  have hDpos (n : ℕ) : 0 < D n := by dsimp [D]; positivity
  have hDa (n : ℕ) : D n ≤ (A : ℝ) := by
    change a / ((n : ℝ) + 2) ≤ a
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hAC : A ≤ C := hab.le
  have hCK (n : ℕ) : C ≤ K n := by
    dsimp [K]
    exact le_trans (show C ≤ C + (n : ℝ≥0) from le_self_add) le_self_add
  have hD : Tendsto D atTop (𝓝 0) := by
    have hrec : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0)).comp (tendsto_add_atTop_nat 1)
      convert h using 1
      ext n
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      congr 1
      ring
    have hh := (tendsto_const_nhds (x := a)).mul hrec
    rw [mul_zero] at hh
    convert hh using 1
    ext n
    dsimp [D]
    ring
  have hK : Tendsto (fun n => (K n : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
    exact Eventually.of_forall fun n => by
      simp only [K, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
      linarith [C.coe_nonneg]
  let μ := brownianInputLaw N W
  let P := fun n w => ocyCompactPath N (K n) (D n) (hDpos n) (T.1 w)
  let O := fun w => exteriorRestriction N a b (T.1 w)
  let V := fun w => topSegment N a b ha (T.1 w)
  let B := fun w => ∫ v, f v ∂(freeTopBridge N a b ha hab W (T.1 w) :
    Measure (SegmentPaths a b))
  let G := fun n w => g (compactClampedExterior (hDa n) hAC (hCK n) (P n w))
  -- All observations are measurable for the supplied transform.
  have hT := measurable_ocy_transform_provider N T
  have hP (n : ℕ) : Measurable (P n) :=
    (measurable_ocyCompactPath N (K n) (D n) (hDpos n)).comp hT
  have hG (n : ℕ) : Measurable (G n) :=
    (g.continuous.comp (continuous_compactClampedExterior (hDa n) hAC (hCK n))).measurable.comp (hP n)
  have hB : Measurable B := by
    let e₀ := fun p : EnsemblePaths N => p 0 ⟨a, ha⟩
    let e₁ := fun p : EnsemblePaths N => p 0 ⟨b, ha.trans hab⟩
    have he₀ : Continuous e₀ := (continuous_eval_const _).comp (continuous_apply 0)
    have he₁ : Continuous e₁ := (continuous_eval_const _).comp (continuous_apply 0)
    exact (PathLaws.BrownianBridgeGibbs.continuous_bridge_expectation_of_endpoints
      hab W f e₀ e₁ he₀ he₁).measurable.comp hT
  have hV : Measurable V := (continuous_topSegment N a b ha).measurable.comp hT
  have hlim (w : InputPaths N) : Tendsto (fun n => G n w) atTop (𝓝 (g (O w))) :=
    g.continuous.continuousAt.tendsto.comp
      (compactClampedExterior_tendsto D K hDpos hDa hAC hCK hD hK (T.1 w))
  have hboundB (w : InputPaths N) : ‖B w‖ ≤ ‖f‖ := f.norm_integral_le_norm _
  have hboundG (n : ℕ) (w : InputPaths N) : ‖G n w‖ ≤ ‖g‖ := g.norm_coe_le_norm _
  -- The common product-of-norms bound permits dominated convergence twice.
  have hleft : Tendsto (fun n => ∫ w, G n w * B w ∂μ) atTop
      (𝓝 (∫ w, g (O w) * B w ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖g‖ * ‖f‖)
    · intro n
      exact ((hG n).mul hB).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact ae_of_all _ fun w => by
        rw [norm_mul]
        exact mul_le_mul (hboundG n w) (hboundB w) (norm_nonneg _) (norm_nonneg _)
    · exact ae_of_all _ fun w => (hlim w).mul tendsto_const_nhds
  have hright : Tendsto (fun n => ∫ w, G n w * f (V w) ∂μ) atTop
      (𝓝 (∫ w, g (O w) * f (V w) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖g‖ * ‖f‖)
    · intro n
      exact ((hG n).mul (f.continuous.measurable.comp hV)).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact ae_of_all _ fun w => by
        rw [norm_mul]
        exact mul_le_mul (hboundG n w) (f.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
    · exact ae_of_all _ fun w => (hlim w).mul tendsto_const_nhds
  have hO : Measurable O := (continuous_exteriorRestriction N a b).measurable.comp hT
  have hli : Integrable (fun w => g (O w) * B w) μ :=
    (integrable_const (‖g‖ * ‖f‖)).mono' ((g.continuous.measurable.comp hO).mul hB).aestronglyMeasurable
      (ae_of_all _ fun w => by rw [norm_mul]; exact mul_le_mul (g.norm_coe_le_norm _) (hboundB w) (norm_nonneg _) (norm_nonneg _))
  have hri : Integrable (fun w => g (O w) * f (V w)) μ :=
    (integrable_const (‖g‖ * ‖f‖)).mono' ((g.continuous.measurable.comp hO).mul (f.continuous.measurable.comp hV)).aestronglyMeasurable
      (ae_of_all _ fun w => by rw [norm_mul]; exact mul_le_mul (g.norm_coe_le_norm _) (f.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))
  refine ⟨fun _ => f.integrable _, hli, hri, le_of_tendsto_of_tendsto hleft hright ?_⟩
  apply Eventually.of_forall
  intro n
  -- Pull the compact comparison back to the input law and identify its tests.
  have hc := (ocy_compact_weighted_comparison (hDa n) hAC (hCK n) (hDpos n)
    (show A < C from hab) T W hW f hf g hg).2.2
  rw [integral_map (hP n).aemeasurable, integral_map (hP n).aemeasurable] at hc
  · convert hc using 1 <;> apply integral_congr_ae <;> filter_upwards [] with w
    · dsimp only [G, B, P]
      rw [(compactBridgeTest_ocyCompactPath (hDpos n) (hDa n) hAC (hCK n) ha
        (show A < C from hab) W f (T.1 w)).2]
      rfl
    · dsimp only [G, V, P]
      rw [compactInterior_ocyCompactPath (hDpos n) (hDa n) (hCK n) ha]
      rfl
  · exact ((g.continuous.comp (continuous_compactClampedExterior (hDa n) hAC (hCK n))).mul
      (f.continuous.comp (continuous_compactInterior (hDa n) (hCK n)))).aestronglyMeasurable
  · exact ((g.continuous.comp (continuous_compactClampedExterior (hDa n) hAC (hCK n))).mul
      (compactBridgeTest (hDa n) hAC (hCK n) (show A < C from hab) W f).continuous).aestronglyMeasurable

/-- CH `monotonicity1` (corrected wall ordering), `NeilGibbsprop`: the OCY
first curve conditionally dominates its free endpoint bridge. -/
theorem ocy_first_curve_dominates_free_bridge_provider (N : ℕ) (T : OCYTransform N)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun t w => w t) (W : Measure C(ℝ≥0, ℝ)))
    (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    ∀ᵐ w ∂brownianInputLaw N W,
      PathLaws.is_stochastically_dominated
        (freeTopBridge N a b ha hab W (T.1 w) : Measure (SegmentPaths a b))
        (conditionalTopLaw N a b ha T W w) := by
  classical
  let : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace
  let : LocallyCompactSpace {t : PositiveTime // t.1 ≤ a} :=
    (isClosed_le continuous_subtype_val continuous_const).locallyCompactSpace
  let : LocallyCompactSpace {t : PositiveTime // b ≤ t.1} :=
    (isClosed_le continuous_const continuous_subtype_val).locallyCompactSpace
  let V := fun w => topSegment N a b ha (T.1 w)
  let O := fun w => exteriorRestriction N a b (T.1 w)
  let e₀ := fun o : ExteriorPaths N a b => o.2.1 ⟨⟨a, ha⟩, le_rfl⟩
  let e₁ := fun o : ExteriorPaths N a b => o.2.2 ⟨⟨b, ha.trans hab⟩, le_rfl⟩
  have hT := measurable_ocy_transform_provider N T
  have hV : Measurable V := (continuous_topSegment N a b ha).measurable.comp hT
  have hO : Measurable O := (continuous_exteriorRestriction N a b).measurable.comp hT
  have he₀ : Continuous e₀ := (continuous_eval_const _).comp (continuous_fst.comp continuous_snd)
  have he₁ : Continuous e₁ := (continuous_eval_const _).comp (continuous_snd.comp continuous_snd)
  -- Apply simultaneous conditional order to the actual full observation.
  apply PathLaws.BrownianBridgeGibbs.ae_conditional_bridge_stochastically_dominated_of_observation
    hab W (brownianInputLaw N W) V O hV hO e₀ e₁ he₀ he₁ ?_
  intro f hf g hg
  -- The two observed endpoints agree with those of the supplied transform.
  simpa only [V, O, e₀, e₁, exteriorRestriction, freeTopBridge, ContinuousMap.coe_mk] using
    (ocy_weighted_comparison N T W hW a b ha hab f hf g hg).2.2.2

end PathLaws.Polymer.OCY
end
