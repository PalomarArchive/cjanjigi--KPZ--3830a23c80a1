module

public import KPZErgodicity.Main.Shape.GreenShapeUpperSum
public import KPZErgodicity.Main.Shape.GreenShapeLowerTransfer

@[expose] public section

namespace KPZErgodicity

open Set MeasureTheory

/-- The integer cell slices lie in the literal upper mesh boxes, using the
quarter-time rounding of `green_upper_time_rounding` (`thm:Z-cont`). -/
theorem green_upper_interior_slices_mem_grid
    (C M : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M) (n : ℕ+) (s t : ℝ)
    (hs : |s| ≤ C * (n : ℝ)) (ht : |t| ≤ C * (n : ℝ)) (hst : 1 < t - s)
    (i j : ℤ) (hi : |(i : ℝ)| ≤ M * (n : ℝ))
    (hj : |(j : ℝ)| ≤ M * (n : ℝ)) :
    let a := (↑(⌈4 * s⌉ + 1 : ℤ) : ℝ) / 4
    let b := (↑(⌊4 * t⌋ - 1 : ℤ) : ℝ) / 4
    ∀ (hab : a < b) (u w : ℝ), u ∈ Icc (i : ℝ) ((i : ℝ) + 1) →
      w ∈ Icc (j : ℝ) ((j : ℝ) + 1) →
      (⟨(a, u, b, (j : ℝ)), hab⟩ : ↥GreensCDRP.strictTimeOrderedQuadruples) ∈
        greenTerminalGridBox greenUpperTimeMesh greenUpperTimeMesh greenUpperSpaceMesh
          (C + M + 2) (M + 1) (1 / 4) n ∧
      (⟨(a, (i : ℝ) + 1, b, w), hab⟩ : ↥GreensCDRP.strictTimeOrderedQuadruples) ∈
        greenSourceGridBox greenUpperTimeMesh greenUpperTimeMesh greenUpperSpaceMesh
          (C + M + 2) (M + 1) (1 / 4) n ∧
      (⟨(a, (i : ℝ) + 1, b, (j : ℝ)), hab⟩ : ↥GreensCDRP.strictTimeOrderedQuadruples) ∈
        greenSourceGridBox greenUpperTimeMesh greenUpperTimeMesh greenUpperSpaceMesh
          (C + M + 2) (M + 1) (1 / 4) n := by
  dsimp only
  intro hab u w hu hw
  -- The rounding theorem supplies both time meshes and the positive gap.
  obtain ⟨ha, hb, has, htb, _, _, hgap, _⟩ := green_upper_time_rounding n s t hst
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast n.pos
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hsb := abs_le.mp hs
  have htb' := abs_le.mp ht
  have hib := abs_le.mp hi
  have hjb := abs_le.mp hj
  have haBox : (↑(⌈4 * s⌉ + 1 : ℤ) : ℝ) / 4 ∈
      Icc (-(C + M + 2) * (n : ℝ)) ((C + M + 2) * (n : ℝ)) := by
    constructor <;> nlinarith only [hsb.1, hsb.2, has.1, has.2, hn, hM, hn0, mul_nonneg hM hn0]
  have hbBox : (↑(⌊4 * t⌋ - 1 : ℤ) : ℝ) / 4 ∈
      Icc (-(C + M + 2) * (n : ℝ)) ((C + M + 2) * (n : ℝ)) := by
    constructor <;> nlinarith only [htb'.1, htb'.2, htb.1, htb.2, hn, hM, hn0, mul_nonneg hM hn0]
  have hiBox : (i : ℝ) + 1 ∈ Icc (-(C + M + 2) * (n : ℝ)) ((C + M + 2) * (n : ℝ)) := by
    constructor <;> nlinarith only [hib.1, hib.2, hn, hC, hn0, mul_nonneg hC hn0]
  have hjBox : (j : ℝ) ∈ Icc (-(C + M + 2) * (n : ℝ)) ((C + M + 2) * (n : ℝ)) := by
    constructor <;> nlinarith only [hjb.1, hjb.2, hn, hC, hn0, mul_nonneg hC hn0]
  have huBound : |u| ≤ (M + 1) * (n : ℝ) := by
    apply abs_le.mpr
    constructor <;> nlinarith only [hib.1, hib.2, hu.1, hu.2, hn]
  have hwBound : |w| ≤ (M + 1) * (n : ℝ) := by
    apply abs_le.mpr
    constructor <;> nlinarith only [hjb.1, hjb.2, hw.1, hw.2, hn]
  have hjBound : |(j : ℝ)| ≤ (M + 1) * (n : ℝ) := by nlinarith only [hj, hn]
  have hiMesh : (i : ℝ) + 1 ∈ greenUpperSpaceMesh n := by
    exact ⟨i + 1, by push_cast; simp⟩
  have hjMesh : (j : ℝ) ∈ greenUpperSpaceMesh n := ⟨j, by simp⟩
  -- The free coordinate ranges over a unit cell, while its opposite endpoint is integral.
  refine ⟨⟨ha, hb, hjMesh, ⟨hab, ?_, ?_, ?_, hgap.2⟩, hgap, huBound⟩,
    ⟨ha, hb, hiMesh, ⟨hab, ?_, ?_, ?_, hgap.2⟩, hgap, hwBound⟩,
    ⟨ha, hb, hiMesh, ⟨hab, ?_, ?_, ?_, hgap.2⟩, hgap, hjBound⟩⟩
  · simpa only [neg_mul] using haBox
  · simpa only [neg_mul] using hbBox
  · simpa only [neg_mul] using hjBox
  · simpa only [neg_mul] using haBox
  · simpa only [neg_mul] using hbBox
  · simpa only [neg_mul] using hiBox
  · simpa only [neg_mul] using haBox
  · simpa only [neg_mul] using hbBox
  · simpa only [neg_mul] using hiBox

/-- The cell exponent at rate `-1/24` is the literal `greenGridLogError`
from `GreenGridLogError` (`thm:Z-cont`). -/
theorem green_upper_interior_error_eq (z : PositiveGreenFunction)
    (a b p q : ℝ) (hab : a < b) :
    Real.log (GreensCDRP.greenFunction z.1 1 a p b q hab) -
        (-1 / 24 : ℝ) * (b - a) + (q - p) ^ 2 / (2 * (b - a)) =
      greenGridLogError z ⟨(a, p, b, q), hab⟩ := by
  -- Expand the accepted error and rearrange its centering term.
  dsimp only [greenGridLogError]
  ring

 /-- The literal grid errors control all three middle factors in the cells
of `green_upper_interior_slices_mem_grid` (`thm:Z-cont`). -/
theorem green_upper_interior_slice_bounds
    (z : PositiveGreenFunction) (C M : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (n : ℕ+) (s t : ℝ) (hs : |s| ≤ C * (n : ℝ))
    (ht : |t| ≤ C * (n : ℝ)) (hst : 1 < t - s)
    (η : ℝ) (hη : 0 ≤ η)
    (hsource : greenSourceGridError z greenUpperTimeMesh greenUpperTimeMesh
      greenUpperSpaceMesh (C + M + 2) (M + 1) (1 / 4) n ≤ ENNReal.ofReal η)
    (hterminal : greenTerminalGridError z greenUpperTimeMesh greenUpperTimeMesh
      greenUpperSpaceMesh (C + M + 2) (M + 1) (1 / 4) n ≤ ENNReal.ofReal η)
    (i j : ℤ) (hi : |(i : ℝ)| ≤ M * (n : ℝ))
    (hj : |(j : ℝ)| ≤ M * (n : ℝ)) :
    let a := (↑(⌈4 * s⌉ + 1 : ℤ) : ℝ) / 4
    let b := (↑(⌊4 * t⌋ - 1 : ℤ) : ℝ) / 4
    ∀ (hab : a < b) (u w : ℝ), u ∈ Icc (i : ℝ) ((i : ℝ) + 1) →
      w ∈ Icc (j : ℝ) ((j : ℝ) + 1) →
      |greenGridLogError z ⟨(a, u, b, (j : ℝ)), hab⟩| ≤ η * (n : ℝ) ∧
      |greenGridLogError z ⟨(a, (i : ℝ) + 1, b, w), hab⟩| ≤ η * (n : ℝ) ∧
      |greenGridLogError z ⟨(a, (i : ℝ) + 1, b, (j : ℝ)), hab⟩| ≤ η * (n : ℝ) := by
  dsimp only
  intro hab u w hu hw
  -- Place each actual middle factor in its corresponding literal grid box.
  obtain ⟨h₁, h₂, h₃⟩ := green_upper_interior_slices_mem_grid C M hC hM n s t hs ht
    hst i j hi hj hab u w hu hw
  -- The normalized suprema bound each member after multiplying by the scale.
  exact ⟨green_terminal_grid_error_pointwise z _ _ _ _ _ _ n η hη hterminal ⟨_, h₁⟩,
    green_source_grid_error_pointwise z _ _ _ _ _ _ n η hη hsource ⟨_, h₂⟩,
    green_source_grid_error_pointwise z _ _ _ _ _ _ n η hη hsource ⟨_, h₃⟩⟩

 -- Integration over a unit cell preserves a constant upper bound.
private theorem interior_unit_integral_le (f : ℝ → ℝ) (i L : ℝ)
    (hf : IntegrableOn f (Icc i (i + 1)))
    (hbound : ∀ u ∈ Icc i (i + 1), f u ≤ L) :
    (∫ u in Icc i (i + 1), f u) ≤ L := by
  have hfinite : volume (Icc i (i + 1)) ≠ ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have h := setIntegral_mono_on hf (integrableOn_const hfinite) measurableSet_Icc hbound
  have hm : volume.real (Icc i (i + 1)) = 1 := by
    rw [measureReal_def, Real.volume_Icc]
    simp only [add_sub_cancel_left, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1)]
  rw [setIntegral_const, hm, one_smul] at h
  exact h

/-- The three centered middle factors in `green_upper_finite_cell_cover_bound_ae`
contribute at most `exp (3 * η * n)` on an interior cell (`thm:Z-cont`). -/
theorem green_upper_interior_middle_factors
    (E : ℝ → ℝ → ℝ) (i j D : ℝ)
    (hfirst : ∀ u ∈ Icc i (i + 1), |E u j| ≤ D)
    (hsecond : ∀ w ∈ Icc j (j + 1), |E (i + 1) w| ≤ D)
    (hcorner : |E (i + 1) j| ≤ D)
    (hi : IntegrableOn (fun u => Real.exp (E u j)) (Icc i (i + 1)))
    (hj : IntegrableOn (fun w => Real.exp (E (i + 1) w)) (Icc j (j + 1))) :
    Real.exp (-E (i + 1) j) *
      (∫ u in Icc i (i + 1), Real.exp (E u j)) *
      (∫ w in Icc j (j + 1), Real.exp (E (i + 1) w)) ≤ Real.exp (3 * D) := by
  -- Bound both length-one integrals by the same exponential.
  have h₁ := interior_unit_integral_le _ i (Real.exp D) hi
    (fun u hu => Real.exp_le_exp.mpr (abs_le.mp (hfirst u hu)).2)
  have h₂ := interior_unit_integral_le _ j (Real.exp D) hj
    (fun w hw => Real.exp_le_exp.mpr (abs_le.mp (hsecond w hw)).2)
  have hc : Real.exp (-E (i + 1) j) ≤ Real.exp D :=
    Real.exp_le_exp.mpr (by linarith only [(abs_le.mp hcorner).1])
  have hn₁ : 0 ≤ ∫ u in Icc i (i + 1), Real.exp (E u j) :=
    integral_nonneg fun _ => Real.exp_nonneg _
  have hn₂ : 0 ≤ ∫ w in Icc j (j + 1), Real.exp (E (i + 1) w) :=
    integral_nonneg fun _ => Real.exp_nonneg _
  -- The lower half of the corner bound controls the reciprocal factor.
  calc
    _ ≤ Real.exp D * Real.exp D * Real.exp D :=
      mul_le_mul (mul_le_mul hc h₁ hn₁ (Real.exp_nonneg _)) h₂ hn₂
        (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-- The accepted finite-cell cover estimate and the literal grid errors give a
sharp Gaussian bound for any finite family of interior integer cells
(`green_upper_finite_cell_cover_bound_ae`, `thm:Z-cont`). -/
theorem green_upper_interior_finite_cover_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (hz : green_positive (Z ω)) (C M : ℝ), 0 ≤ C → 0 ≤ M →
      ∀ (n : ℕ+) (s t x y : ℝ), |s| ≤ C * (n : ℝ) → |t| ≤ C * (n : ℝ) →
      1 < t - s → ∀ (η : ℝ), 0 ≤ η →
      greenSourceGridError ⟨Z ω, hz⟩ greenUpperTimeMesh greenUpperTimeMesh
        greenUpperSpaceMesh (C + M + 2) (M + 1) (1 / 4) n ≤ ENNReal.ofReal η →
      greenTerminalGridError ⟨Z ω, hz⟩ greenUpperTimeMesh greenUpperTimeMesh
        greenUpperSpaceMesh (C + M + 2) (M + 1) (1 / 4) n ≤ ENNReal.ofReal η →
      ∀ (I J : Finset ℝ), (∀ i ∈ I, ∃ k : ℤ, i = k ∧ |(k : ℝ)| ≤ M * (n : ℝ)) →
      (∀ j ∈ J, ∃ k : ℤ, j = k ∧ |(k : ℝ)| ≤ M * (n : ℝ)) →
      let a := (↑(⌈4 * s⌉ + 1 : ℤ) : ℝ) / 4
      let b := (↑(⌊4 * t⌋ - 1 : ℤ) : ℝ) / 4
      ∀ hab : a < b,
      let F := fun p : ℝ × ℝ => GreensCDRP.heat (t - b) (y - p.2) *
        GreensCDRP.heat (a - s) (p.1 - x) *
        GreensCDRP.greenFunction (Z ω) 1 a p.1 b p.2 hab
      let A := ⋃ i ∈ I, ⋃ j ∈ J, (Icc i (i + 1) ×ˢ Icc j (j + 1))
      IntegrableOn F A (volume.prod volume) ∧
      (∫ p in A, F p ∂(volume.prod volume)) ≤
        (I.card : ℝ) * (J.card : ℝ) * (2 / Real.pi) *
          Real.exp (8 - (y - x) ^ 2 / (2 * (t - s)) - (b - a) / 24 +
            3 * η * (n : ℝ)) := by
  classical
  -- Apply the accepted cover estimate on its common event.
  filter_upwards [green_upper_finite_cell_cover_bound_ae P W hW Z hZ] with ω hcover
  intro hz C M hC hM n s t x y hs ht hst η hη hsource hterminal I J hI hJ
  dsimp only
  intro hab
  let a : ℝ := (↑(⌈4 * s⌉ + 1 : ℤ) : ℝ) / 4
  let b : ℝ := (↑(⌊4 * t⌋ - 1 : ℤ) : ℝ) / 4
  let E := fun p q => Real.log (GreensCDRP.greenFunction (Z ω) 1 a p b q hab) -
    (-1 / 24 : ℝ) * (b - a) + (q - p) ^ 2 / (2 * (b - a))
  obtain ⟨_, _, has, htb, _, _, hgap, _⟩ := green_upper_time_rounding n s t hst
  obtain ⟨hint, hcell, hsum⟩ := hcover s a b t x y (-1 / 24) has htb hgap.2 hab I J
  refine ⟨hint, hsum.trans ?_⟩
  -- Each cell has the same error allowance, including the reciprocal corner.
  let B : ℝ := (2 / Real.pi) * Real.exp (8 - (y - x) ^ 2 / (2 * (t - s)) -
    (b - a) / 24 + 3 * η * (n : ℝ))
  have hB (i : ℝ) (hi : i ∈ I) (j : ℝ) (hj : j ∈ J) :
      ((2 / Real.pi) * Real.exp (8 - (y - x) ^ 2 / (2 * (t - s)) +
        (-1 / 24 : ℝ) * (b - a) - E (i + 1) j)) *
        (∫ u in Icc i (i + 1), Real.exp (E u j)) *
        (∫ w in Icc j (j + 1), Real.exp (E (i + 1) w)) ≤ B := by
    obtain ⟨ki, rfl, hki⟩ := hI i hi
    obtain ⟨kj, rfl, hkj⟩ := hJ j hj
    have hslice (u w : ℝ) (hu : u ∈ Icc (ki : ℝ) ((ki : ℝ) + 1))
        (hw : w ∈ Icc (kj : ℝ) ((kj : ℝ) + 1)) :=
      green_upper_interior_slice_bounds ⟨Z ω, hz⟩ C M hC hM n s t hs ht hst
        η hη hsource hterminal ki kj hki hkj hab u w hu hw
    have hj0 : (kj : ℝ) ∈ Icc (kj : ℝ) ((kj : ℝ) + 1) := ⟨le_rfl, by linarith⟩
    have hi1 : (ki : ℝ) + 1 ∈ Icc (ki : ℝ) ((ki : ℝ) + 1) := ⟨by linarith, le_rfl⟩
    have hfirst u (hu : u ∈ Icc (ki : ℝ) ((ki : ℝ) + 1)) : |E u (kj : ℝ)| ≤ η * (n : ℝ) := by
      dsimp only [E]; rw [green_upper_interior_error_eq ⟨Z ω, hz⟩]; exact (hslice u (kj : ℝ) hu hj0).1
    have hsecond w (hw : w ∈ Icc (kj : ℝ) ((kj : ℝ) + 1)) : |E ((ki : ℝ) + 1) w| ≤ η * (n : ℝ) := by
      dsimp only [E]; rw [green_upper_interior_error_eq ⟨Z ω, hz⟩]; exact (hslice ((ki : ℝ) + 1) w hi1 hw).2.1
    have hcorner : |E ((ki : ℝ) + 1) (kj : ℝ)| ≤ η * (n : ℝ) := by
      dsimp only [E]; rw [green_upper_interior_error_eq ⟨Z ω, hz⟩]; exact (hslice ((ki : ℝ) + 1) (kj : ℝ) hi1 hj0).2.2
    have hm := green_upper_interior_middle_factors E (ki : ℝ) (kj : ℝ) (η * (n : ℝ))
      hfirst hsecond hcorner (hcell _ hi _ hj).1
      (hcell _ hi _ hj).2
    have hcoeff : 0 ≤ (2 / Real.pi) * Real.exp (8 - (y - x) ^ 2 / (2 * (t - s)) +
        (-1 / 24 : ℝ) * (b - a)) := by positivity
    calc
      _ = ((2 / Real.pi) * Real.exp (8 - (y - x) ^ 2 / (2 * (t - s)) +
          (-1 / 24 : ℝ) * (b - a))) *
          (Real.exp (-E ((ki : ℝ) + 1) (kj : ℝ)) *
          (∫ u in Icc (ki : ℝ) ((ki : ℝ) + 1), Real.exp (E u (kj : ℝ))) *
          (∫ w in Icc (kj : ℝ) ((kj : ℝ) + 1), Real.exp (E ((ki : ℝ) + 1) w))) := by
            rw [Real.exp_sub, Real.exp_neg]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hm hcoeff
      _ = B := by dsimp [B]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  calc
    _ ≤ ∑ _i ∈ I, ∑ _j ∈ J, B := by
      exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hB i hi j hj
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; dsimp [B]; ring

/-- The exact integer interval in the interior cover has at most linear
cardinality, as in `green_upper_finite_cell_cover_bound_ae` (`thm:Z-cont`). -/
theorem green_upper_interior_cell_count (M : ℕ) (n : ℕ+) :
    (Finset.Icc (-((M * (n : ℕ) : ℕ) : ℤ)) ((M * (n : ℕ) : ℕ) : ℤ)).card ≤
      (2 * M + 1) * (n : ℕ) := by
  -- The interval has twice its radius plus one integer; one is at most n.
  have hn : 1 ≤ (n : ℕ) := n.pos
  simp only [Int.card_Icc]
  have h : (((M * (n : ℕ) : ℕ) : ℤ) + 1 - -((M * (n : ℕ) : ℕ) : ℤ)) =
      ((2 * M * (n : ℕ) + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [h, Int.toNat_natCast]
  nlinarith only [hn]

/-- A quadratic cell count and any fixed positive factor are absorbed in an
arbitrarily small exponential margin (`thm:Z-cont`, interior cover). -/
theorem green_upper_interior_prefactor_eventually (K ε : ℝ) (hK : 0 < K) (hε : 0 < ε) :
    ∀ᶠ n : ℕ+ in Filter.atTop, K * (n : ℝ) ^ 2 ≤ Real.exp (ε * (n : ℝ)) := by
  have hn : Filter.Tendsto (fun n : ℕ+ => (n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  -- The fixed logarithm costs half the margin, and twice log n costs the rest.
  filter_upwards [hn.eventually (Filter.eventually_ge_atTop (Real.log K / (ε / 2))),
    hn.eventually (Real.isLittleO_log_id_atTop.bound (show 0 < ε / 4 by positivity))]
    with n hconstant hlog
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast n.pos
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast n.pos
  have hc := (div_le_iff₀ (show 0 < ε / 2 by positivity)).1 hconstant
  have hl : Real.log (n : ℝ) ≤ (ε / 4) * (n : ℝ) := by
    simpa only [id_eq, Real.norm_eq_abs, abs_of_nonneg hn0.le,
      abs_of_nonneg (Real.log_nonneg hn1)] using hlog
  apply (Real.log_le_iff_le_exp (by positivity : 0 < K * (n : ℝ) ^ 2)).1
  rw [Real.log_mul hK.ne' (pow_ne_zero _ hn0.ne'), Real.log_pow]
  push_cast
  nlinarith only [hc, hl]

/-- The compact integer-cell cover in `thm:Z-cont` has the sharp Gaussian
upper bound, using `green_upper_interior_finite_cover_ae` and the two literal
upper-grid errors as pathwise inputs. -/
theorem green_upper_interior_eventually_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (hz : green_positive (Z ω)) (C : ℝ) (M : ℕ), 0 < C →
      (∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ+ in Filter.atTop,
        greenSourceGridError ⟨Z ω, hz⟩ greenUpperTimeMesh greenUpperTimeMesh
          greenUpperSpaceMesh (C + M + 2) (M + 1) (1 / 4) n ≤ ENNReal.ofReal η) →
      (∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ+ in Filter.atTop,
        greenTerminalGridError ⟨Z ω, hz⟩ greenUpperTimeMesh greenUpperTimeMesh
          greenUpperSpaceMesh (C + M + 2) (M + 1) (1 / 4) n ≤ ENNReal.ofReal η) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ+ in Filter.atTop,
        ∀ s t x y : ℝ, |s| ≤ C * (n : ℝ) → |t| ≤ C * (n : ℝ) → 1 < t - s →
        let a := (↑(⌈4 * s⌉ + 1 : ℤ) : ℝ) / 4
        let b := (↑(⌊4 * t⌋ - 1 : ℤ) : ℝ) / 4
        ∀ hab : a < b,
        let I := (Finset.Icc (-((M * (n : ℕ) : ℕ) : ℤ))
          ((M * (n : ℕ) : ℕ) : ℤ)).image (fun k : ℤ => (k : ℝ))
        let A := ⋃ i ∈ I, ⋃ j ∈ I, (Icc i (i + 1) ×ˢ Icc j (j + 1))
        let F := fun p : ℝ × ℝ => GreensCDRP.heat (t - b) (y - p.2) *
          GreensCDRP.heat (a - s) (p.1 - x) *
          GreensCDRP.greenFunction (Z ω) 1 a p.1 b p.2 hab
        IntegrableOn F A (volume.prod volume) ∧
          (∫ p in A, F p ∂(volume.prod volume)) ≤
            Real.exp (-(y - x) ^ 2 / (2 * (t - s)) - (b - a) / 24 + ε * (n : ℝ)) := by
  classical
  -- The finite-cover estimate holds simultaneously for every endpoint choice.
  filter_upwards [green_upper_interior_finite_cover_ae P W hW Z hZ] with ω hcover
  intro hz C M hC hsource hterminal ε hε
  let K : ℝ := (2 * (M : ℝ) + 1) ^ 2 * (2 / Real.pi) * Real.exp 8
  have hK : 0 < K := by dsimp [K]; positivity
  -- Reserve half the margin for the three grid factors and half for the count.
  filter_upwards [hsource (ε / 6) (by positivity), hterminal (ε / 6) (by positivity),
    green_upper_interior_prefactor_eventually K (ε / 2) hK (by positivity)] with n hs ht hcost
  intro s t x y hsbox htbox hst
  dsimp only
  intro hab
  let I : Finset ℝ := (Finset.Icc (-((M * (n : ℕ) : ℕ) : ℤ))
    ((M * (n : ℕ) : ℕ) : ℤ)).image (fun k : ℤ => (k : ℝ))
  have hI : ∀ i ∈ I, ∃ k : ℤ, i = k ∧ |(k : ℝ)| ≤ (M : ℝ) * (n : ℝ) := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
    have hk' := Finset.mem_Icc.mp hk
    refine ⟨k, rfl, abs_le.mpr ⟨?_, ?_⟩⟩
    · exact_mod_cast hk'.1
    · exact_mod_cast hk'.2
  have hcard : (I.card : ℝ) ≤ (2 * (M : ℝ) + 1) * (n : ℝ) := by
    have h : I.card ≤ (2 * M + 1) * (n : ℕ) := by
      dsimp only [I]
      exact Finset.card_image_le.trans (green_upper_interior_cell_count M n)
    have h' : (I.card : ℝ) ≤ (((2 * M + 1) * (n : ℕ) : ℕ) : ℝ) := by exact_mod_cast h
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using h'
  have hcard0 : 0 ≤ (I.card : ℝ) := by positivity
  have hbound := hcover hz C (M : ℝ) hC.le (by positivity) n s t x y hsbox htbox hst
    (ε / 6) (by positivity) hs ht I I hI hI hab
  refine ⟨hbound.1, hbound.2.trans ?_⟩
  -- Replace the cell count by its polynomial bound and absorb the fixed constants.
  let G : ℝ := -(y - x) ^ 2 / (2 * (t - s)) -
    ((↑(⌊4 * t⌋ - 1 : ℤ) : ℝ) / 4 - (↑(⌈4 * s⌉ + 1 : ℤ) : ℝ) / 4) / 24
  have hcount : (I.card : ℝ) * (I.card : ℝ) ≤
      (2 * (M : ℝ) + 1) ^ 2 * (n : ℝ) ^ 2 := by
    have h := mul_self_le_mul_self hcard0 hcard
    nlinarith only [h]
  have hfactor : 0 ≤ (2 / Real.pi) * Real.exp (8 + G + 3 * (ε / 6) * (n : ℝ)) := by positivity
  calc
    _ ≤ ((2 * (M : ℝ) + 1) ^ 2 * (n : ℝ) ^ 2) *
        ((2 / Real.pi) * Real.exp (8 + G + 3 * (ε / 6) * (n : ℝ))) := by
      convert mul_le_mul_of_nonneg_right hcount hfactor using 1; dsimp [G]; ring_nf
    _ = (K * (n : ℝ) ^ 2) * Real.exp (G + (ε / 2) * (n : ℝ)) := by
      dsimp [K]
      rw [show 8 + G + 3 * (ε / 6) * (n : ℝ) = 8 + (G + (ε / 2) * (n : ℝ)) by ring,
        Real.exp_add]
      ring
    _ ≤ Real.exp ((ε / 2) * (n : ℝ)) * Real.exp (G + (ε / 2) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hcost (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [G]; ring

end KPZErgodicity

end
