module

public import ErgodicTheory.Shape.InterpolationGradient

/-! Scaled gradient integrals and finite lattice energy for the independent lattice input to `lm:Bus54`. -/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

noncomputable section

namespace ErgodicTheory.Shape

/-- Translation by a corner bit stays in the enlarged lattice cube;
independent lattice input to `lm:Bus54`. -/
theorem corner_shift_mem_cube {d N : ℕ} (z : Lattice d)
    (hz : z ∈ cube d N) (b : Fin d → Bool) :
    (fun i => z i + if b i then 1 else 0) ∈ cube d (N + 1) := by
  simp only [cube, Finset.mem_Icc, Pi.le_def] at hz ⊢
  constructor <;> intro i <;> have hi : -(N : ℤ) ≤ z i ∧ z i ≤ N := ⟨hz.1 i, hz.2 i⟩
  all_goals cases b i <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega

/-- An edge can occur in at most the number of cube corners;
independent lattice input to `lm:Bus54`. -/
private theorem sum_corner_edges_le {d : ℕ} (g : Lattice d → ℝ)
    (q : ℝ) (hq : 0 < q) (N : ℕ) :
    (∑ z ∈ cube d N, ∑ i, ∑ b : Fin d → Bool,
      |edgeDifference g (fun j => z j + if b j then 1 else 0) i| ^ q) ≤
      (2 : ℝ) ^ d * latticeEnergy g q hq (N + 1) := by
  classical
  -- For a fixed corner bit, translation is injective and lands in the larger cube.
  have hb (b : Fin d → Bool) :
      (∑ z ∈ cube d N, ∑ i,
        |edgeDifference g (fun j => z j + if b j then 1 else 0) i| ^ q) ≤
      latticeEnergy g q hq (N + 1) := by
    let f : Lattice d → Lattice d := fun z j => z j + if b j then 1 else 0
    have hinj : Function.Injective f := by
      intro z w h
      funext i
      have := congrFun h i
      dsimp [f] at this
      omega
    change (∑ z ∈ cube d N, (fun w => ∑ i, |edgeDifference g w i| ^ q) (f z)) ≤ _
    rw [← Finset.sum_image (f := fun w => ∑ i, |edgeDifference g w i| ^ q)
      (s := cube d N) (g := f) hinj.injOn]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · rintro w hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      exact corner_shift_mem_cube z hz b
    · intro z _ _
      exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _
  calc
    _ = ∑ b : Fin d → Bool, ∑ z ∈ cube d N, ∑ i,
        |edgeDifference g (fun j => z j + if b j then 1 else 0) i| ^ q := by
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin d)))]
      rw [Finset.sum_comm]
    _ ≤ ∑ _b : Fin d → Bool, latticeEnergy g q hq (N + 1) :=
      Finset.sum_le_sum fun b _ => hb b
    _ = _ := by simp

/-- The half-open scaled lattice cube used in the energy estimate;
independent lattice input to `lm:Bus54`. -/
def energyCell {d : ℕ} (n : ℕ+) (z : Lattice d) : Set (Point d) :=
  {v | ∀ i, (z i : ℝ) ≤ (n : ℝ) * v i ∧ (n : ℝ) * v i < (z i : ℝ) + 1}

/-- Scaled lattice cubes are measurable; independent lattice input to `lm:Bus54`. -/
theorem measurableSet_energyCell {d : ℕ} (n : ℕ+) (z : Lattice d) :
    MeasurableSet (energyCell n z) := by
  unfold energyCell
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  exact (isClosed_le continuous_const (continuous_const.mul (continuous_apply i))).measurableSet.inter
    (isOpen_lt (continuous_const.mul (continuous_apply i)) continuous_const).measurableSet

/-- Each scaled lattice cube has volume at most the scaling factor;
independent lattice input to `lm:Bus54`. -/
theorem energyCell_volume {d : ℕ} (n : ℕ+) (z : Lattice d) :
    volume (energyCell n z) < ⊤ ∧
      (volume : Measure (Point d)).real (energyCell n z) ≤ (n : ℝ)⁻¹ ^ d := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast n.pos
  let a : Point d := fun i => (z i : ℝ) / n
  let b : Point d := fun i => ((z i : ℝ) + 1) / n
  have hab : a ≤ b := fun i => (div_le_div_iff_of_pos_right hn).mpr (by linarith)
  have hsub : energyCell n z ⊆ Icc a b := by
    intro v hv
    constructor <;> intro i
    · exact (div_le_iff₀ hn).mpr (by simpa only [mul_comm] using (hv i).1)
    · exact (le_div_iff₀ hn).mpr (by simpa only [mul_comm] using (hv i).2.le)
  have hvol : (volume : Measure (Point d)).real (Icc a b) = (n : ℝ)⁻¹ ^ d := by
    rw [Measure.real, Real.volume_Icc_pi_toReal hab]
    have heq (i : Fin d) : b i - a i = (n : ℝ)⁻¹ := by
      dsimp [a, b]
      field_simp
      ring
    simp only [heq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hfinite : volume (Icc a b) < ⊤ := isCompact_Icc.measure_lt_top
  exact ⟨(measure_mono hsub).trans_lt hfinite,
    (measureReal_mono hsub hfinite.ne).trans_eq hvol⟩

/-- A scaled point in an integer-radius box has its floor in the lattice cube;
independent lattice input to `lm:Bus54`. -/
theorem floor_scaled_mem_cube {d : ℕ} (n : ℕ+) (R : ℕ)
    (v : Point d) (hv : v ∈ box d R) :
    (fun i => ⌊((n : ℝ) • v) i⌋) ∈ cube d (n.val * R) := by
  have hn : 0 ≤ (n : ℝ) := by positivity
  simp only [cube, Finset.mem_Icc, Pi.le_def]
  constructor <;> intro i
  · apply Int.le_floor.mpr
    have hi := mul_le_mul_of_nonneg_left (hv.1 i) hn
    simpa only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul, Int.cast_neg,
      Int.cast_natCast, Int.cast_mul, mul_neg] using hi
  · apply Int.floor_le_iff.mpr
    have hi := mul_le_mul_of_nonneg_left (hv.2 i) hn
    have hi' : ((n : ℝ) • v) i ≤ ((n.val * R : ℕ) : ℝ) := by
      simpa only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul] using hi
    exact hi'.trans_lt (by norm_num)

/-- On a scaled cube, the gradient power is bounded by its corner edges;
independent lattice input to `lm:Bus54`. -/
theorem gradient_rpow_le_on_energyCell {d : ℕ} (g : Lattice d → ℝ)
    (n : ℕ+) (z : Lattice d) (q : ℝ) (hq : 1 ≤ q)
    (v : Point d) (hv : v ∈ energyCell n z) :
    ‖gradient g ((n : ℝ) • v)‖ ^ q ≤
      ∑ i, ∑ b : Fin d → Bool,
        |edgeDifference g (fun j => z j + if b j then 1 else 0) i| ^ q := by
  have hfloor (i : Fin d) : ⌊((n : ℝ) • v) i⌋ = z i :=
    Int.floor_eq_iff.mpr (hv i)
  have hc (b : Fin d → Bool) : corner ((n : ℝ) • v) b =
      (fun j => z j + if b j then 1 else 0) := by
    funext j
    exact congrArg (fun k : ℤ => k + if b j then 1 else 0) (hfloor j)
  simpa only [hc] using gradient_rpow_le g ((n : ℝ) • v) q hq

/-- The scaled gradient power is measurable; independent lattice input to `lm:Bus54`. -/
theorem measurable_scaled_gradient_rpow {d : ℕ} (g : Lattice d → ℝ)
    (n : ℕ+) (q : ℝ) :
    Measurable (fun v : Point d => ‖gradient g ((n : ℝ) • v)‖ ^ q) := by
  have hs : Measurable (fun v : Point d => (n : ℝ) • v) :=
    ((continuous_id : Continuous (fun v : Point d => v)).const_smul (n : ℝ)).measurable
  exact ((measurable_gradient g).comp hs).norm.pow_const q

/-- The scaled interpolant's gradient energy is bounded by lattice edge energy;
independent lattice input to `lm:Bus54`. -/
theorem scaled_interpolation_energy
    (d : ℕ) (q : ℝ) (hq : 1 ≤ q) :
    ∃ K : ℝ, 0 < K ∧ ∀ (g : Lattice d → ℝ) (n : ℕ+)
      (R : ℕ), 1 ≤ R →
      IntegrableOn (fun v => ‖gradient g ((n : ℝ) • v)‖ ^ q)
        (box d R) volume ∧
      (∫ v in box d R, ‖gradient g ((n : ℝ) • v)‖ ^ q) ≤
        K * (n : ℝ)⁻¹ ^ d * latticeEnergy g q (lt_of_lt_of_le zero_lt_one hq) (n.val * R + 1) := by
  classical
  refine ⟨(2 : ℝ) ^ d, pow_pos (by norm_num) _, ?_⟩
  intro g n R _hR
  let C : Lattice d → ℝ := fun z => ∑ i, ∑ b : Fin d → Bool,
    |edgeDifference g (fun j => z j + if b j then 1 else 0) i| ^ q
  let B : Point d → ℝ := fun v =>
    ∑ z ∈ cube d (n.val * R), (energyCell n z).indicator (fun _ => C z) v
  have hC (z : Lattice d) : 0 ≤ C z :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun b _ =>
      Real.rpow_nonneg (abs_nonneg _) _
  have hterm (z : Lattice d) (v : Point d) :
      0 ≤ (energyCell n z).indicator (fun _ => C z) v := by
    exact Set.indicator_nonneg (fun _ _ => hC z) v
  have hB (v : Point d) : 0 ≤ B v := Finset.sum_nonneg fun z _ => hterm z v
  -- Integrate a finite sum of constant bounds on the scaled cubes.
  have hBi : Integrable B volume := by
    apply integrable_finsetSum
    intro z _
    exact (integrableOn_const (energyCell_volume n z).1.ne).integrable_indicator
      (measurableSet_energyCell n z)
  have hbound (v : Point d) (hv : v ∈ box d R) :
      ‖gradient g ((n : ℝ) • v)‖ ^ q ≤ B v := by
    let z : Lattice d := fun i => ⌊((n : ℝ) • v) i⌋
    have hz : z ∈ cube d (n.val * R) := floor_scaled_mem_cube n R v hv
    have hcell : v ∈ energyCell n z := fun i =>
      ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
    calc
      _ ≤ C z := gradient_rpow_le_on_energyCell g n z q hq v hcell
      _ = (energyCell n z).indicator (fun _ => C z) v :=
        (Set.indicator_of_mem hcell (fun _ : Point d => C z)).symm
      _ ≤ B v := Finset.single_le_sum (fun w _ => hterm w v) hz
  have hmeas := measurable_scaled_gradient_rpow g n q
  have hfi : IntegrableOn (fun v => ‖gradient g ((n : ℝ) • v)‖ ^ q)
      (box d R) volume := by
    apply hBi.integrableOn.mono' hmeas.aestronglyMeasurable.restrict
    filter_upwards [ae_restrict_mem (show MeasurableSet (box d R) from measurableSet_Icc)]
      with v hv
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact hbound v hv
  refine ⟨hfi, ?_⟩
  have hBint : (∫ v, B v) ≤
      (n : ℝ)⁻¹ ^ d * ∑ z ∈ cube d (n.val * R), C z := by
    rw [show (∫ v, B v) = ∑ z ∈ cube d (n.val * R),
      (volume : Measure (Point d)).real (energyCell n z) * C z by
      dsimp only [B]
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro z _
        rw [integral_indicator_const _ (measurableSet_energyCell n z), smul_eq_mul]
      · intro z _
        exact (integrableOn_const (energyCell_volume n z).1.ne).integrable_indicator
          (measurableSet_energyCell n z)]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun z _ =>
      mul_le_mul_of_nonneg_right (energyCell_volume n z).2 (hC z)
  calc
    _ ≤ ∫ v in box d R, B v :=
      setIntegral_mono_on hfi hBi.integrableOn measurableSet_Icc hbound
    _ ≤ ∫ v, B v := setIntegral_le_integral hBi (Filter.Eventually.of_forall hB)
    _ ≤ (n : ℝ)⁻¹ ^ d * ∑ z ∈ cube d (n.val * R), C z := hBint
    _ ≤ (n : ℝ)⁻¹ ^ d * ((2 : ℝ) ^ d * latticeEnergy g q (lt_of_lt_of_le zero_lt_one hq) (n.val * R + 1)) :=
      mul_le_mul_of_nonneg_left (sum_corner_edges_le g q (lt_of_lt_of_le zero_lt_one hq) (n.val * R)) (by positivity)
    _ = _ := by ring

end ErgodicTheory.Shape
end
