module

public import KPZErgodicity.Main.GreenReconstruction.OriginalNoiseReadout
public import KPZErgodicity.Frozen.Main.SignedCocycle.DenseSignedLimit
public import KPZErgodicity.Frozen.Main.GreenReconstruction.RationalBusemannSlopes

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology

-- Scalar convergence and totalization.
/-- The finite convergence locus of the rational evaluations in `eq:buslimhat`. -/
def greenSignedConvergence (u : ℕ → ℚ) (q : (ℚ × ℚ) × (ℚ × ℚ)) :
    Set CountableGreenReadout :=
  {a | ∃ x : ℝ, Tendsto (fun n => rationalCocycleLift (u n) a
    (rationalCocycleEndpoint q)) atTop (𝓝 x)}

/-- The finite convergence locus in `cor:what->w` is measurable. -/
theorem measurableSet_greenSignedConvergence (u : ℕ → ℚ) (q : (ℚ × ℚ) × (ℚ × ℚ)) :
    MeasurableSet (greenSignedConvergence u q) :=
  measurableSet_exists_tendsto (fun n => (ContinuousMap.measurable_eval _).comp
    (measurable_rationalCocycleLift (u n)))

/-- The scalar limit in `eq:buslimhat`, totalized to zero on convergence failure. -/
noncomputable def greenSignedScalar (u : ℕ → ℚ) (q : (ℚ × ℚ) × (ℚ × ℚ))
    (a : CountableGreenReadout) : ℝ := by
  classical
  exact if h : a ∈ greenSignedConvergence u q then Classical.choose h else 0

/-- The scalar readout equals a finite limit in `eq:buslimhat`. -/
theorem greenSignedScalar_eq_of_tendsto (u : ℕ → ℚ) (q : (ℚ × ℚ) × (ℚ × ℚ))
    (a : CountableGreenReadout) (x : ℝ)
    (hx : Tendsto (fun n => rationalCocycleLift (u n) a (rationalCocycleEndpoint q))
      atTop (𝓝 x)) : greenSignedScalar u q a = x := by
  let h : a ∈ greenSignedConvergence u q := ⟨x, hx⟩
  rw [greenSignedScalar, dite_eq_left h]
  exact tendsto_nhds_unique (Classical.choose_spec h) hx

/-- The scalar readout is zero on convergence failure in `cor:what->w`. -/
theorem greenSignedScalar_eq_zero_of_not_converges (u : ℕ → ℚ)
    (q : (ℚ × ℚ) × (ℚ × ℚ)) (a : CountableGreenReadout)
    (h : a ∉ greenSignedConvergence u q) : greenSignedScalar u q a = 0 := by
  simp only [greenSignedScalar, dite_eq_right h]

/-- The total scalar readout in `cor:what->w` is measurable. -/
theorem measurable_greenSignedScalar (u : ℕ → ℚ) (q : (ℚ × ℚ) × (ℚ × ℚ)) :
    Measurable (greenSignedScalar u q) := by
  classical
  let S := greenSignedConvergence u q
  have hS : MeasurableSet S := measurableSet_greenSignedConvergence u q
  apply measurable_of_tendsto_metrizable
    (f := fun n => S.indicator (fun a => rationalCocycleLift (u n) a
      (rationalCocycleEndpoint q))) (fun n =>
        ((ContinuousMap.measurable_eval _).comp (measurable_rationalCocycleLift (u n))).indicator hS)
  apply tendsto_pi_nhds.mpr
  intro a
  by_cases ha : a ∈ S
  · obtain ⟨x, hx⟩ := (show ∃ x : ℝ, Tendsto (fun n => rationalCocycleLift (u n) a (rationalCocycleEndpoint q)) atTop (𝓝 x) from ha)
    rw [greenSignedScalar_eq_of_tendsto u q a x hx]
    simpa only [Set.indicator_of_mem ha] using hx
  · rw [greenSignedScalar_eq_zero_of_not_converges u q a ha]
    simpa only [Set.indicator_of_notMem ha] using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

-- Continuous extension.
/-- The coordinate limits in `eq:buslimhat` admit a continuous extension. -/
def greenSignedConsistency (u : ℕ → ℚ) : Set CountableGreenReadout :=
  {a | ∃ b : ContinuousCocycle, ∀ q,
    b (rationalCocycleEndpoint q) = greenSignedScalar u q a}

/-- The extension locus in `cor:what->w` is measurable. -/
theorem measurableSet_greenSignedConsistency (u : ℕ → ℚ) :
    MeasurableSet (greenSignedConsistency u) := by
  have heq : greenSignedConsistency u =
      (fun a q => greenSignedScalar u q a) ⁻¹' Set.range rationalCocycleEvaluation := by
    ext a
    simp only [greenSignedConsistency, Set.mem_ofPred_eq, Set.mem_preimage,
      Set.mem_range, rationalCocycleEvaluation, funext_iff]
  rw [heq]
  exact measurableEmbedding_rationalCocycleEvaluation.measurableSet_range.preimage
    (Measurable.of_eval (fun q => measurable_greenSignedScalar u q))

/-- The continuous extension readout in `cor:what->w`, zero if no extension exists.
Coordinates with no finite sequence limit are totalized to zero. -/
noncomputable def greenSignedLift (u : ℕ → ℚ) (a : CountableGreenReadout) :
    ContinuousCocycle :=
  Function.extend rationalCocycleEvaluation id (fun _ => 0) (fun q => greenSignedScalar u q a)

/-- The continuous extension readout in `cor:what->w` is measurable. -/
theorem measurable_greenSignedLift (u : ℕ → ℚ) : Measurable (greenSignedLift u) :=
  (measurableEmbedding_rationalCocycleEvaluation.measurable_extend
    measurable_id measurable_const).comp (Measurable.of_eval (fun q => measurable_greenSignedScalar u q))

/-- The readout in `eq:buslimhat` equals any continuous extension of its coordinates. -/
theorem greenSignedLift_eq_of_consistent (u : ℕ → ℚ) (a : CountableGreenReadout)
    (b : ContinuousCocycle) (h : ∀ q, b (rationalCocycleEndpoint q) = greenSignedScalar u q a) :
    greenSignedLift u a = b := by
  have heq : rationalCocycleEvaluation b = (fun q => greenSignedScalar u q a) := funext h
  rw [greenSignedLift, ← heq, rationalCocycleEvaluation_injective.extend_apply]
  rfl

/-- The readout in `cor:what->w` is zero without a continuous extension. -/
theorem greenSignedLift_eq_zero_of_not_consistent (u : ℕ → ℚ) (a : CountableGreenReadout)
    (h : a ∉ greenSignedConsistency u) : greenSignedLift u a = 0 := by
  apply Function.extend_apply'
  simpa only [greenSignedConsistency, Set.mem_ofPred_eq, not_exists,
    rationalCocycleEvaluation, funext_iff] using h

-- Signed bridge.
/-- The conditional signed limit in `eq:buslimhat` determines the total lift. -/
theorem greenSignedLift_eq_of_dense_signed_limit (lam : ℝ) (sig : BusemannSign)
    (u : ℕ → ℚ) (a : CountableGreenReadout) (b : ContinuousCocycle)
    (c : DenseSlopeIndex rationalBusemannSlopes → ContinuousCocycle)
    (hu : Tendsto (fun n => (u n : ℝ)) atTop
      (match sig with | .minus => 𝓝[<] lam | .plus => 𝓝[>] lam))
    (hc : ∀ n, c ⟨(u n : ℝ), ⟨u n, rfl⟩⟩ = rationalCocycleLift (u n) a)
    (hlim : ∀ q, dense_signed_limit rationalBusemannSlopes c lam sig
      (rationalCocycleEndpoint q) (b (rationalCocycleEndpoint q))) :
    greenSignedLift u a = b := by
  apply greenSignedLift_eq_of_consistent
  intro q
  symm
  apply greenSignedScalar_eq_of_tendsto
  cases sig <;> simp only [dense_signed_limit] at hlim <;> simp only at hu
  all_goals
   have hsub : Tendsto (fun n => (⟨(u n : ℝ), ⟨u n, rfl⟩⟩ : DenseSlopeIndex rationalBusemannSlopes))
      atTop (Filter.comap (fun mu : DenseSlopeIndex rationalBusemannSlopes => (mu : ℝ))
        _ ) := tendsto_comap_iff.mpr hu
   have ht := (hlim q).comp hsub
   simpa only [Function.comp_def, hc] using ht

-- Original-noise composition.
/-- The fixed-sequence readout is measurable for both noise spaces in `cor:what->w`. -/
theorem measurable_greenSignedLift_countableGreenReadout
    (P : Measure HermiteSobolev.HDual) (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (Z : HermiteSobolev.HDual → GreensCDRP.NormalizedGreenFunction)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) (u : ℕ → ℚ) :
    Measurable[originalNoiseSigma P W]
      (fun ω => greenSignedLift u (countableGreenReadout (Z ω))) ∧
    Measurable[HermiteSobolev.completedSigma P]
      (fun ω => greenSignedLift u (countableGreenReadout (Z ω))) :=
  measurable_countableGreenReadout_comp P W Z hZ _ (measurable_greenSignedLift u)

end KPZErgodicity
end
