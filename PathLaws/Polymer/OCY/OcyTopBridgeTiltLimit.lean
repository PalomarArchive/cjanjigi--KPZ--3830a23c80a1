module

public import PathLaws.Polymer.OCY.TodaCompactTiltTests
public import PathLaws.Polymer.OCY.TopBridgeTiltContinuity
public import PathLaws.Frozen.KM.OCYGibbs.TopSegment
public import PathLaws.Provider.KM.OCYGibbs.OcyFirstCurveDominatesFreeBridge

/-! Compact readouts for the OCY top-bridge entrance limit. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace PathLaws.Polymer.OCY

-- Read the endpoints and every lower segment on the corrected interval.
private def compactTiltData {N : ℕ} {H a b : ℝ≥0} {δ : ℝ}
    (hδa : δ ≤ (a : ℝ)) (hab : a ≤ b) (hbH : b ≤ H)
    (p : C(Icc δ (H : ℝ), Fin (N + 1) → ℝ)) :
    (ℝ × ℝ) × (Fin N → SegmentPaths a b) :=
  ((p ⟨a, hδa, hab.trans hbH⟩ 0, p ⟨b, hδa.trans hab, hbH⟩ 0),
    fun i => ⟨fun s => p ⟨s.1, hδa.trans s.2.1, s.2.2.trans hbH⟩ i.succ,
      by fun_prop⟩)

-- Fixed-time evaluation and compact restriction are continuous.
private theorem continuous_compactTiltData {N : ℕ} {H a b : ℝ≥0} {δ : ℝ}
    (hδa : δ ≤ (a : ℝ)) (hab : a ≤ b) (hbH : b ≤ H) :
    Continuous (@compactTiltData N H a b δ hδa hab hbH) := by
  -- Evaluate the top endpoints and restrict each lower curve continuously.
  apply Continuous.prodMk
  · exact ((continuous_apply 0).comp (continuous_eval_const _)).prodMk
      ((continuous_apply 0).comp (continuous_eval_const _))
  · apply continuous_pi
    intro i
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun q : C(Icc δ (H : ℝ), Fin (N + 1) → ℝ) × Icc (a : ℝ) (b : ℝ) =>
      q.1 ⟨q.2.1, hδa.trans q.2.2.1, q.2.2.2.trans hbH⟩ i.succ)
    fun_prop

-- The normalized bridge expectation is bounded and continuous in the readout.
private noncomputable def compactTiltTest {N : ℕ} {H a b : ℝ≥0} {δ : ℝ}
    (hδa : δ ≤ (a : ℝ)) (hab : a < b) (hbH : b ≤ H)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (f : SegmentPaths a b →ᵇ ℝ) :
    C(Icc δ (H : ℝ), Fin (N + 1) → ℝ) →ᵇ ℝ := by
  let d := compactTiltData (N := N) hδa hab.le hbH
  let B := fun p =>
    (∫ z, compactTopBondWeight N a b (d p).2 z * f z
      ∂(brownianBridgeLaw (show (a : ℝ) < b from hab) (d p).1.1 (d p).1.2 W :
        Measure (SegmentPaths a b))) /
    (∫ z, compactTopBondWeight N a b (d p).2 z
      ∂(brownianBridgeLaw (show (a : ℝ) < b from hab) (d p).1.1 (d p).1.2 W :
        Measure (SegmentPaths a b)))
  have hB : Continuous B :=
    (continuous_compactTopBondWeight_bridge_expectation N a b hab W f).comp
      (continuous_compactTiltData hδa hab.le hbH)
  -- The uniform test bound controls the distance between any two values.
  exact BoundedContinuousFunction.mkOfBound ⟨B, hB⟩ (2 * ‖f‖) (by
    intro p q
    have hp := norm_compactTopBondWeight_bridge_expectation_le N a b hab W
      (d p).1.1 (d p).1.2 (d p).2 f
    have hq := norm_compactTopBondWeight_bridge_expectation_le N a b hab W
      (d q).1.1 (d q).1.2 (d q).2 f
    change dist (B p) (B q) ≤ 2 * ‖f‖
    calc
      dist (B p) (B q) ≤ ‖B p‖ + ‖B q‖ := dist_le_norm_add_norm _ _
      _ ≤ 2 * ‖f‖ := by linarith)

/-- CH `NeilGibbsprop` and `RNFKeqn` on the corrected interval `[a,b]`:
the compact entrance law has the same weighted tests as its normalized top bridge. -/
private theorem ocy_compact_top_bridge_tilt_test {N : ℕ} {H a b : ℝ≥0} {δ : ℝ}
    (hδ : 0 < δ) (hδa : δ ≤ (a : ℝ)) (hab : a < b) (hbH : b ≤ H)
    (T : OCYTransform N) (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun t w => w t) W.toMeasure)
    (f : SegmentPaths a b →ᵇ ℝ) (g : ExteriorPaths N a b →ᵇ ℝ) :
    let μ := (brownianInputLaw N W).map (fun w => ocyCompactPath N H δ hδ (T.1 w))
    Integrable (fun p => g (compactClampedExterior hδa hab.le hbH p) *
      f (compactInterior hδa hbH p)) μ ∧
    Integrable (fun p => g (compactClampedExterior hδa hab.le hbH p) *
      compactTiltTest hδa hab hbH W f p) μ ∧
    (∫ p, g (compactClampedExterior hδa hab.le hbH p) *
      f (compactInterior hδa hbH p) ∂μ) =
    ∫ p, g (compactClampedExterior hδa hab.le hbH p) *
      compactTiltTest hδa hab hbH W f p ∂μ := by
  classical
  -- Fix the finite-start witness and use it for the same weakly convergent laws.
  obtain ⟨ψ, _, hψ, hfinite⟩ := exists_compact_entrance_top_bridge_test N
  obtain ⟨_, P, Q, hP, hQ, hweak⟩ :=
    whittaker_doob_compact_weak_tendsto_ocy N H δ hδ W hW ψ hψ T
  let G := g.compContinuous ⟨compactClampedExterior hδa hab.le hbH,
    continuous_compactClampedExterior hδa hab.le hbH⟩
  let U := G * compactInteriorTest hδa hbH f
  let V := G * compactTiltTest hδa hab hbH W f
  -- Weak convergence transfers the two bounded continuous tests.
  have hU : Tendsto (fun n => ∫ p, U p ∂(P n : Measure _)) atTop
      (𝓝 (∫ p, U p ∂(Q : Measure _))) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak) U
  have hV : Tendsto (fun n => ∫ p, V p ∂(P n : Measure _)) atTop
      (𝓝 (∫ p, V p ∂(Q : Measure _))) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak) V
  have heq : ∀ n, (∫ p, U p ∂(P n : Measure _)) = ∫ p, V p ∂(P n : Measure _) := by
    intro n
    have h := (hfinite W hW (entranceRow N (n : ℝ)) H a b δ hδ hδa hab hbH).2.2 g f
    change (∫ p, g (compactClampedExterior hδa hab.le hbH p) *
      f (compactInterior hδa hbH p) ∂(P n : Measure _)) =
      ∫ p, g (compactClampedExterior hδa hab.le hbH p) *
        compactTiltTest hδa hab hbH W f p ∂(P n : Measure _)
    rw [hP n]
    simpa only [compactTiltTest, compactTiltData,
      compactTopBondWeight, compactTopBondPotential, compactEuclideanBrownianInput,
      zero_add, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk] using h.2.2.2
  -- Uniqueness of limits passes the finite-start identities to the OCY law.
  have hlim : (∫ p, U p ∂(Q : Measure _)) = ∫ p, V p ∂(Q : Measure _) :=
    tendsto_nhds_unique hU (by simpa only [heq] using hV)
  have hUi : Integrable U (Q : Measure _) := U.integrable (μ := (Q : Measure _))
  have hVi : Integrable V (Q : Measure _) := V.integrable (μ := (Q : Measure _))
  rw [hQ] at hlim hUi hVi
  exact ⟨hUi, hVi, hlim⟩

/-- CH `NeilGibbsprop` and `RNFKeqn` on the corrected interval `[a,b]`:
the actual exterior-weighted top-segment test equals the normalized first-bond
bridge test, with all the bridge and source-law integrability certificates. -/
theorem ocy_top_bridge_tilt_weighted_test (N : ℕ) (T : OCYTransform N)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun t w => w t) (W : Measure C(ℝ≥0, ℝ)))
    (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (g : ExteriorPaths N a b →ᵇ ℝ) (f : SegmentPaths a b →ᵇ ℝ) :
    let μ := brownianInputLaw N W
    let O := fun w => exteriorRestriction N a b (T.1 w)
    let V := fun w => topSegment N a b ha (T.1 w)
    let F := fun w => (brownianBridgeLaw hab ((T.1 w) 0 ⟨a, ha⟩)
      ((T.1 w) 0 ⟨b, ha.trans hab⟩) W : Measure (SegmentPaths a b))
    let ρ := fun w z => Real.exp (-(∫ s, topBondPotential N a b ha (T.1 w) z s
      ∂volume.comap (Subtype.val : Icc a b → ℝ)))
    let B := fun w => (∫ z, ρ w z * f z ∂F w) / (∫ z, ρ w z ∂F w)
    (∀ w z, Integrable (topBondPotential N a b ha (T.1 w) z)
      (volume.comap (Subtype.val : Icc a b → ℝ))) ∧
    (∀ w, Integrable (ρ w) (F w) ∧ Integrable (fun z => ρ w z * f z) (F w) ∧
      0 < ∫ z, ρ w z ∂F w) ∧
    Integrable (fun w => g (O w) * f (V w)) μ ∧
    Integrable (fun w => g (O w) * B w) μ ∧
    (∫ w, g (O w) * f (V w) ∂μ) = ∫ w, g (O w) * B w ∂μ := by
  classical
  let : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace
  let : LocallyCompactSpace {t : PositiveTime // t.1 ≤ a} :=
    (isClosed_le continuous_subtype_val continuous_const).locallyCompactSpace
  let : LocallyCompactSpace {t : PositiveTime // b ≤ t.1} :=
    (isClosed_le continuous_const continuous_subtype_val).locallyCompactSpace
  let A : ℝ≥0 := ⟨a, ha.le⟩
  let C : ℝ≥0 := ⟨b, (ha.trans hab).le⟩
  -- Exhaust positive time by compact windows containing the resampling interval.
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
  let L := fun (w : InputPaths N) (i : Fin N) => (⟨fun s : Icc a b => (T.1 w) i.succ
    ⟨s.1, ha.trans_le s.2.1⟩, by fun_prop⟩ : SegmentPaths a b)
  let F := fun w => (brownianBridgeLaw hab ((T.1 w) 0 ⟨a, ha⟩)
    ((T.1 w) 0 ⟨b, ha.trans hab⟩) W : Measure (SegmentPaths a b))
  let ρ := fun w z => compactTopBondWeight N a b (L w) z
  let B := fun w => (∫ z, ρ w z * f z ∂F w) / (∫ z, ρ w z ∂F w)
  let G := fun n w => g (compactClampedExterior (hDa n) hAC (hCK n) (P n w))
  -- The fixed-window readouts agree with the full data on `[a,b]`.
  have hP (n : ℕ) : Measurable (P n) :=
    (measurable_ocyCompactPath N (K n) (D n) (hDpos n)).comp
      (measurable_ocy_transform_provider N T)
  have hG (n : ℕ) : Measurable (G n) :=
    (g.continuous.comp (continuous_compactClampedExterior (hDa n) hAC (hCK n))).measurable.comp (hP n)
  have hVeq (n : ℕ) (w : InputPaths N) : compactInterior (hDa n) (hCK n) (P n w) = V w :=
    compactInterior_ocyCompactPath (hDpos n) (hDa n) (hCK n) ha (T.1 w)
  have hBeq (n : ℕ) (w : InputPaths N) :
      compactTiltTest (hDa n) (show A < C from hab) (hCK n) W f (P n w) = B w := by
    rfl
  have hV : Measurable V :=
    (continuous_topSegment N a b ha).measurable.comp
      (measurable_ocy_transform_provider N T)
  have hB : Measurable B := by
    have h := (compactTiltTest (hDa 0) (show A < C from hab) (hCK 0) W f).continuous.measurable.comp (hP 0)
    convert h using 1
    funext w
    exact (hBeq 0 w).symm
  have hO : Measurable O := (continuous_exteriorRestriction N a b).measurable.comp
    (measurable_ocy_transform_provider N T)
  have hlim (w : InputPaths N) : Tendsto (fun n => G n w) atTop (𝓝 (g (O w))) :=
    g.continuous.continuousAt.tendsto.comp
      (compactClampedExterior_tendsto D K hDpos hDa hAC hCK hD hK (T.1 w))
  have hboundB (w : InputPaths N) : ‖B w‖ ≤ ‖f‖ :=
    norm_compactTopBondWeight_bridge_expectation_le N a b hab W _ _ (L w) f
  have hboundG (n : ℕ) (w : InputPaths N) : ‖G n w‖ ≤ ‖g‖ := g.norm_coe_le_norm _
  -- The product of uniform norms dominates both tests along the exhaustion.
  have hleft : Tendsto (fun n => ∫ w, G n w * f (V w) ∂μ) atTop
      (𝓝 (∫ w, g (O w) * f (V w) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖g‖ * ‖f‖)
    · intro n; exact ((hG n).mul (f.continuous.measurable.comp hV)).aestronglyMeasurable
    · exact integrable_const _
    · intro n; exact ae_of_all _ fun w => by
        rw [norm_mul]
        exact mul_le_mul (hboundG n w) (f.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
    · exact ae_of_all _ fun w => (hlim w).mul tendsto_const_nhds
  have hright : Tendsto (fun n => ∫ w, G n w * B w ∂μ) atTop
      (𝓝 (∫ w, g (O w) * B w ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖g‖ * ‖f‖)
    · intro n; exact ((hG n).mul hB).aestronglyMeasurable
    · exact integrable_const _
    · intro n; exact ae_of_all _ fun w => by
        rw [norm_mul]
        exact mul_le_mul (hboundG n w) (hboundB w) (norm_nonneg _) (norm_nonneg _)
    · exact ae_of_all _ fun w => (hlim w).mul tendsto_const_nhds
  have hli : Integrable (fun w => g (O w) * f (V w)) μ :=
    (integrable_const (‖g‖ * ‖f‖)).mono' ((g.continuous.measurable.comp hO).mul
      (f.continuous.measurable.comp hV)).aestronglyMeasurable
      (ae_of_all _ fun w => by
        rw [norm_mul]
        exact mul_le_mul (g.norm_coe_le_norm _) (f.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))
  have hri : Integrable (fun w => g (O w) * B w) μ :=
    (integrable_const (‖g‖ * ‖f‖)).mono' ((g.continuous.measurable.comp hO).mul hB).aestronglyMeasurable
      (ae_of_all _ fun w => by
        rw [norm_mul]
        exact mul_le_mul (g.norm_coe_le_norm _) (hboundB w) (norm_nonneg _) (norm_nonneg _))
  have heq (n : ℕ) : (∫ w, G n w * f (V w) ∂μ) = ∫ w, G n w * B w ∂μ := by
    have hc := ocy_compact_top_bridge_tilt_test (hDpos n) (hDa n)
      (show A < C from hab) (hCK n) T W hW f g
    dsimp only at hc
    rw [integral_map (hP n).aemeasurable, integral_map (hP n).aemeasurable] at hc
    · convert hc.2.2 using 1 <;> apply integral_congr_ae <;> filter_upwards [] with w
      · rw [hVeq]
        rfl
      · rw [hBeq]
        rfl
    · exact ((g.continuous.comp (continuous_compactClampedExterior (hDa n) hAC (hCK n))).mul
        (compactTiltTest (hDa n) (show A < C from hab) (hCK n) W f).continuous).aestronglyMeasurable
    · exact ((g.continuous.comp (continuous_compactClampedExterior (hDa n) hAC (hCK n))).mul
        (f.continuous.comp (continuous_compactInterior (hDa n) (hCK n)))).aestronglyMeasurable
  have hl : (∫ w, g (O w) * f (V w) ∂μ) = ∫ w, g (O w) * B w ∂μ :=
    tendsto_nhds_unique hleft (by simpa only [heq] using hright)
  -- Identify the compact weight with the literal first-bond potential.
  have hw (w : InputPaths N) (z : SegmentPaths a b) : ρ w z =
      Real.exp (-(∫ s, topBondPotential N a b ha (T.1 w) z s
        ∂volume.comap (Subtype.val : Icc a b → ℝ))) :=
    compactTopBondWeight_eq_topBondPotential N a b ha (T.1 w) z
  have hi (w : InputPaths N) : Integrable (ρ w) (F w) ∧
      Integrable (fun z => ρ w z * f z) (F w) ∧ 0 < ∫ z, ρ w z ∂F w :=
    compactTopBondWeight_bridge_integrable N a b hab W _ _ (L w) f
  refine ⟨?_, ?_⟩
  · intro w z
    exact integrable_compactTopBondPotential N a b (L w) z
  · simpa only [← hw] using (show (∀ w, Integrable (ρ w) (F w) ∧
      Integrable (fun z => ρ w z * f z) (F w) ∧ 0 < ∫ z, ρ w z ∂F w) ∧
      Integrable (fun w => g (O w) * f (V w)) μ ∧
      Integrable (fun w => g (O w) * B w) μ ∧
      (∫ w, g (O w) * f (V w) ∂μ) = ∫ w, g (O w) * B w ∂μ from
      ⟨hi, hli, hri, hl⟩)

end PathLaws.Polymer.OCY
