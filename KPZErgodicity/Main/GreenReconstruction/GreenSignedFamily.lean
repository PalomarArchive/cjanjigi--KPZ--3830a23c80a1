module

public import KPZErgodicity.Main.GreenReconstruction.GreenSignedReadout
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology

-- Explicit rational approximations.
/-- The strict rational approximation in `eq:buslimhat`. -/
noncomputable def greenSignedApprox (sig : BusemannSign) (n : ℕ) (lam : ℝ) : ℚ :=
  (((⌊((n : ℝ) + 1) * lam⌋ : ℤ) + (match sig with | .minus => -1 | .plus => 1) : ℤ) : ℚ) /
    ((n : ℚ) + 1)

/-- The approximating rational in `eq:buslimhat` depends measurably on the slope. -/
theorem measurable_greenSignedApprox (sig : BusemannSign) (n : ℕ) :
    Measurable (greenSignedApprox sig n) := by
  have h : Measurable (fun lam : ℝ => ⌊((n : ℝ) + 1) * lam⌋) :=
    Int.measurable_floor.comp (measurable_const.mul measurable_id)
  have hf : Measurable (fun z : ℤ =>
      ((z + (match sig with | .minus => -1 | .plus => 1) : ℤ) : ℚ) / ((n : ℚ) + 1)) :=
    measurable_of_countable _
  exact hf.comp h


/-- The lower approximation in `eq:buslimhat` is strictly below its slope. -/
theorem greenSignedApprox_minus_lt (n : ℕ) (lam : ℝ) :
    (greenSignedApprox .minus n lam : ℝ) < lam := by
  have hd : 0 < (n : ℝ) + 1 := by positivity
  have hf := Int.floor_le (((n : ℝ) + 1) * lam)
  simp only [greenSignedApprox, Rat.cast_div, Rat.cast_intCast, Int.cast_add,
    Int.cast_neg, Int.cast_one, Rat.cast_add, Rat.cast_natCast, Rat.cast_one]
  apply (div_lt_iff₀ hd).2
  norm_num only [Int.cast_ofNat, Int.cast_neg] at *
  linarith

/-- The upper approximation in `eq:buslimhat` is strictly above its slope. -/
theorem lt_greenSignedApprox_plus (n : ℕ) (lam : ℝ) :
    lam < (greenSignedApprox .plus n lam : ℝ) := by
  have hd : 0 < (n : ℝ) + 1 := by positivity
  have hf := Int.lt_floor_add_one (((n : ℝ) + 1) * lam)
  simp only [greenSignedApprox, Rat.cast_div, Rat.cast_intCast, Int.cast_add,
    Int.cast_one, Rat.cast_add, Rat.cast_natCast, Rat.cast_one]
  apply (lt_div_iff₀ hd).2
  linarith

/-- The rational approximations converge to their slope from the prescribed side in
`eq:buslimhat`. -/
theorem tendsto_greenSignedApprox (lam : ℝ) (sig : BusemannSign) :
    Tendsto (fun n => (greenSignedApprox sig n lam : ℝ)) atTop
      (match sig with | .minus => 𝓝[<] lam | .plus => 𝓝[>] lam) := by
  have hsmall : Tendsto (fun n : ℕ => (2 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, one_mul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  have hbounds (n : ℕ) :
      lam - 2 / ((n : ℝ) + 1) ≤ (greenSignedApprox sig n lam : ℝ) ∧
      (greenSignedApprox sig n lam : ℝ) ≤ lam + 2 / ((n : ℝ) + 1) := by
    have hd : 0 < (n : ℝ) + 1 := by positivity
    have hl := Int.floor_le (((n : ℝ) + 1) * lam)
    have hu := Int.lt_floor_add_one (((n : ℝ) + 1) * lam)
    cases sig <;> simp only [greenSignedApprox, Rat.cast_div, Rat.cast_intCast, Int.cast_add,
      Int.cast_neg, Int.cast_one, Rat.cast_add, Rat.cast_natCast, Rat.cast_one] <;>
      norm_num only [Int.cast_ofNat, Int.cast_neg] at * <;>
      constructor
    case minus.left =>
      rw [le_div_iff₀ hd]
      field_simp
      nlinarith [Int.lt_floor_add_one (lam * ((n : ℝ) + 1))]
    case minus.right =>
      rw [div_le_iff₀ hd]
      field_simp
      nlinarith
    case plus.left =>
      rw [le_div_iff₀ hd]
      field_simp
      nlinarith [Int.lt_floor_add_one (lam * ((n : ℝ) + 1))]
    case plus.right =>
      rw [div_le_iff₀ hd]
      field_simp
      nlinarith
  have hconv : Tendsto (fun n => (greenSignedApprox sig n lam : ℝ)) atTop (𝓝 lam) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (show Tendsto (fun n : ℕ => lam - 2 / ((n : ℝ) + 1)) atTop (𝓝 lam) by
        simpa using tendsto_const_nhds.sub hsmall)
      (show Tendsto (fun n : ℕ => lam + 2 / ((n : ℝ) + 1)) atTop (𝓝 lam) by
        simpa using tendsto_const_nhds.add hsmall)
    · exact fun n => (hbounds n).1
    · exact fun n => (hbounds n).2
  cases sig with
  | minus => exact tendsto_nhdsWithin_iff.mpr ⟨hconv, Eventually.of_forall fun n => greenSignedApprox_minus_lt n lam⟩
  | plus => exact tendsto_nhdsWithin_iff.mpr ⟨hconv, Eventually.of_forall fun n => lt_greenSignedApprox_plus n lam⟩

-- Joint scalar limits and extension.
private theorem measurable_indexed {A B C : Type*} [MeasurableSpace A] [Countable A]
    [MeasurableSingletonClass A] [MeasurableSpace B] [MeasurableSpace C]
    (f : A → B → C) (hf : ∀ a, Measurable (f a)) :
    Measurable (fun p : A × B => f p.1 p.2) :=
  measurable_from_prod_countable_right hf

private theorem measurable_indexed_comp {A B C D : Type*} [MeasurableSpace A] [Countable A]
    [MeasurableSingletonClass A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (f : A → B → C) (hf : ∀ a, Measurable (f a)) (u : D → A) (v : D → B)
    (hu : Measurable u) (hv : Measurable v) : Measurable (fun x => f (u x) (v x)) :=
  (measurable_indexed f hf).comp (hu.prodMk hv)

private theorem measurable_approx_eval (sig : BusemannSign) (n : ℕ)
    (q : (ℚ × ℚ) × (ℚ × ℚ)) :
    Measurable (fun p : ℝ × CountableGreenReadout =>
      rationalCocycleLift (greenSignedApprox sig n p.1) p.2 (rationalCocycleEndpoint q)) := by
  have h : Measurable (fun p : ℝ × CountableGreenReadout =>
      rationalCocycleLift (greenSignedApprox sig n p.1) p.2) :=
    measurable_indexed_comp rationalCocycleLift measurable_rationalCocycleLift
      (fun p : ℝ × CountableGreenReadout => greenSignedApprox sig n p.1)
      (fun p : ℝ × CountableGreenReadout => p.2)
      ((measurable_greenSignedApprox sig n).comp measurable_fst) measurable_snd
  exact (ContinuousMap.measurable_eval _).comp h

private theorem measurable_approx_scalar (sig : BusemannSign) (q : (ℚ × ℚ) × (ℚ × ℚ)) :
    Measurable (fun p : ℝ × CountableGreenReadout =>
      greenSignedScalar (fun n => greenSignedApprox sig n p.1) q p.2) := by
  classical
  let f : ℕ → (ℝ × CountableGreenReadout) → ℝ := fun n p =>
    rationalCocycleLift (greenSignedApprox sig n p.1) p.2 (rationalCocycleEndpoint q)
  let S : Set (ℝ × CountableGreenReadout) :=
    {p | ∃ x : ℝ, Tendsto (fun n => f n p) atTop (𝓝 x)}
  have hS : MeasurableSet S := measurableSet_exists_tendsto (fun n => measurable_approx_eval sig n q)
  apply measurable_of_tendsto_metrizable
    (f := fun n => S.indicator (f n)) (fun n => (measurable_approx_eval sig n q).indicator hS)
  apply tendsto_pi_nhds.mpr
  intro p
  by_cases hp : p ∈ S
  · obtain ⟨x, hx⟩ := (show ∃ x : ℝ, Tendsto (fun n => f n p) atTop (𝓝 x) from hp)
    rw [greenSignedScalar_eq_of_tendsto _ q p.2 x hx]
    simpa only [Set.indicator_of_mem hp] using hx
  · have hn : p.2 ∉ greenSignedConvergence (fun n => greenSignedApprox sig n p.1) q := hp
    rw [greenSignedScalar_eq_zero_of_not_converges _ q p.2 hn]
    simpa only [Set.indicator_of_notMem hp] using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

/-- The signed total lift in `cor:what->w`, with the totalization of `eq:buslimhat`. -/
noncomputable def greenSignedFamily (sig : BusemannSign) (lam : ℝ)
    (a : CountableGreenReadout) : ContinuousCocycle :=
  greenSignedLift (fun n => greenSignedApprox sig n lam) a

/-- The signed total lift is jointly measurable in `cor:what->w`. -/
theorem measurable_greenSignedFamily (sig : BusemannSign) :
    Measurable (fun p : ℝ × CountableGreenReadout => greenSignedFamily sig p.1 p.2) :=
  (measurableEmbedding_rationalCocycleEvaluation.measurable_extend
    measurable_id measurable_const).comp (Measurable.of_eval (measurable_approx_scalar sig))

-- Signed identification.
/-- The hypotheses in `eq:buslimhat` identify the signed total lift. -/
theorem greenSignedFamily_eq_of_dense_signed_limit (lam : ℝ) (sig : BusemannSign)
    (a : CountableGreenReadout) (b : ContinuousCocycle)
    (c : DenseSlopeIndex rationalBusemannSlopes → ContinuousCocycle)
    (hc : ∀ n, c ⟨(greenSignedApprox sig n lam : ℝ), ⟨greenSignedApprox sig n lam, rfl⟩⟩ =
      rationalCocycleLift (greenSignedApprox sig n lam) a)
    (hlim : ∀ q, dense_signed_limit rationalBusemannSlopes c lam sig
      (rationalCocycleEndpoint q) (b (rationalCocycleEndpoint q))) :
    greenSignedFamily sig lam a = b :=
  greenSignedLift_eq_of_dense_signed_limit lam sig _ a b c
    (tendsto_greenSignedApprox lam sig) hc hlim

/-- The identification in `eq:buslimhat` holds simultaneously for all slopes. -/
theorem greenSignedFamily_eq_all_of_dense_signed_limit (sig : BusemannSign)
    (a : ℝ → CountableGreenReadout) (b : ℝ → ContinuousCocycle)
    (c : ℝ → DenseSlopeIndex rationalBusemannSlopes → ContinuousCocycle)
    (hc : ∀ lam n, c lam ⟨(greenSignedApprox sig n lam : ℝ),
        ⟨greenSignedApprox sig n lam, rfl⟩⟩ = rationalCocycleLift (greenSignedApprox sig n lam) (a lam))
    (hlim : ∀ lam q, dense_signed_limit rationalBusemannSlopes (c lam) lam sig
      (rationalCocycleEndpoint q) (b lam (rationalCocycleEndpoint q))) :
    ∀ lam, greenSignedFamily sig lam (a lam) = b lam :=
  fun lam => greenSignedFamily_eq_of_dense_signed_limit lam sig (a lam) (b lam) (c lam) (hc lam) (hlim lam)

-- Original-noise composition.
private theorem measurable_prod_comp {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] (F : A × C → D) (hF : Measurable F)
    (f : B → C) (hf : Measurable f) : Measurable (fun p : A × B => F (p.1, f p.2)) :=
  hF.comp (measurable_fst.prodMk (hf.comp measurable_snd))

/-- The signed lift is jointly measurable for the original and completed noise spaces in
`cor:what->w`. -/
theorem measurable_greenSignedFamily_countableGreenReadout
    (P : Measure HermiteSobolev.HDual) (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (Z : HermiteSobolev.HDual → GreensCDRP.NormalizedGreenFunction)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) (sig : BusemannSign) :
    Measurable[(borel ℝ).prod (originalNoiseSigma P W)]
      (fun p : ℝ × HermiteSobolev.HDual => greenSignedFamily sig p.1 (countableGreenReadout (Z p.2))) ∧
    Measurable[(borel ℝ).prod (HermiteSobolev.completedSigma P)]
      (fun p : ℝ × HermiteSobolev.HDual => greenSignedFamily sig p.1 (countableGreenReadout (Z p.2))) := by
  constructor
  · exact @measurable_prod_comp ℝ HermiteSobolev.HDual CountableGreenReadout ContinuousCocycle
      (borel ℝ) (originalNoiseSigma P W) inferInstance inferInstance
      (fun p => greenSignedFamily sig p.1 p.2) (measurable_greenSignedFamily sig)
      (fun ω => countableGreenReadout (Z ω)) (measurable_originalNoise_countableGreenReadout P W Z hZ)
  · exact @measurable_prod_comp ℝ HermiteSobolev.HDual CountableGreenReadout ContinuousCocycle
      (borel ℝ) (HermiteSobolev.completedSigma P) inferInstance inferInstance
      (fun p => greenSignedFamily sig p.1 p.2) (measurable_greenSignedFamily sig)
      (fun ω => countableGreenReadout (Z ω)) (measurable_completed_countableGreenReadout P W Z hZ)

end KPZErgodicity
end
