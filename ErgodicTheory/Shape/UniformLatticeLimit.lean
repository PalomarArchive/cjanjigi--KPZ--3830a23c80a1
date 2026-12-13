module

public import ErgodicTheory.Shape.MorreyEstimate
public import ErgodicTheory.Shape.InterpolationEnergy

/-! Energy control and finite rational nets for the independent lattice input to `lm:Bus54`. -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace ErgodicTheory.Shape

/-- The lattice energy bound gives a common local modulus on every fixed box;
independent lattice input to `lm:Bus54`. -/
theorem lattice_energy_modulus
    (d : ℕ) (hd : 0 < d) (q : ℝ) (hq : (d : ℝ) < q)
    (g : Lattice d → ℝ)
    (henergy : ∀ R : ℕ, 1 ≤ R → ∃ K : ℝ, ∀ n : ℕ+,
      (n : ℝ)⁻¹ ^ d * latticeEnergy g q (lt_trans (Nat.cast_pos.mpr hd) hq) (n.val * R + 1) ≤ K)
    (R : ℕ) (hR : 1 ≤ R) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ+, ∀ x ∈ box d R, ∀ y ∈ box d R,
      ‖x - y‖ ≤ 1 →
      |scaledInterpolation g n x - scaledInterpolation g n y| ≤ A * ‖x - y‖ ^ (1 - (d : ℝ) / q) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hq1 : 1 ≤ q := hd1.trans hq.le
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  obtain ⟨M, hM, hmod⟩ := scaled_interpolation_modulus d hd q hq
  obtain ⟨L, hL, hgrad⟩ := scaled_interpolation_energy d q hq1
  obtain ⟨B, hB⟩ := henergy (R + 2) (by omega)
  let E : ℝ := max (L * B) 0
  refine ⟨M * E ^ (1 / q), mul_nonneg hM.le (Real.rpow_nonneg (le_max_right _ _) _), ?_⟩
  intro n x hx y hy hxy
  -- The scaled energy estimate bounds the enlarged-box energy uniformly in the scale.
  have hi := hgrad g n (R + 2) (by omega)
  have hbound : (∫ v in box d ((R : ℝ) + 2),
      ‖gradient g ((n : ℝ) • v)‖ ^ q) ≤ E := by
    have ht := (show (∫ v in box d ((R + 2 : ℕ) : ℝ),
        ‖gradient g ((n : ℝ) • v)‖ ^ q) ≤
        L * ((n : ℝ)⁻¹ ^ d * latticeEnergy g q (lt_trans (Nat.cast_pos.mpr hd) hq) (n.val * (R + 2) + 1)) by
      simpa only [mul_assoc] using hi.2).trans
      (mul_le_mul_of_nonneg_left (hB n) hL.le)
    simpa only [Nat.cast_add, Nat.cast_ofNat, mul_assoc] using
      ht.trans (le_max_left (L * B) 0)
  have hp : (∫ v in box d ((R : ℝ) + 2),
      ‖gradient g ((n : ℝ) • v)‖ ^ q) ^ (1 / q) ≤ E ^ (1 / q) :=
    Real.rpow_le_rpow (integral_nonneg fun v => Real.rpow_nonneg (norm_nonneg _) _)
      hbound (by positivity)
  -- The local oscillation estimate then gives one Hölder modulus for all positive scales.
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hR)
  calc
    _ ≤ M * ‖x - y‖ ^ (1 - (d : ℝ) / q) *
        (∫ v in box d ((R : ℝ) + 2), ‖gradient g ((n : ℝ) • v)‖ ^ q) ^ (1 / q) :=
      (hmod g n R hRpos x hx y hy hxy).2
    _ ≤ M * ‖x - y‖ ^ (1 - (d : ℝ) / q) * E ^ (1 / q) :=
      mul_le_mul_of_nonneg_left hp (mul_nonneg hM.le (Real.rpow_nonneg (norm_nonneg _) _))
    _ = _ := by ring

/-- The rounded multiplier-to-scale ratio converges to its slope;
independent lattice input to `lm:Bus54`. -/
theorem rounded_multiplier_ratio (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => ((⌊t * (n + 1 : ℕ)⌋₊ + 1 : ℕ) : ℝ) /
      ((n + 1 : ℕ) : ℝ)) atTop (𝓝 t) := by
  have hf := (tendsto_nat_floor_mul_div_atTop ht).comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1) :
      Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop)
  have hu := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp
    (tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_div, add_zero] using hf.add hu

/-- Moving multiples of a lattice direction have the expected scaled values;
independent lattice input to `lm:Bus54`. The extra unit avoids a zero denominator. -/
theorem moving_direction_limit
    {d : ℕ} (g : Lattice d → ℝ) (m : Point d)
    (hdir : ∀ z, Tendsto
      (fun n => g ((n + 1) • z) / ((n + 1 : ℕ) : ℝ)) atTop
      (𝓝 (∑ i, m i * (z i : ℝ))))
    (z : Lattice d) (t : ℝ) (ht : 0 < t) :
    Tendsto (fun n : ℕ =>
      g ((⌊t * (n + 1 : ℕ)⌋₊ + 1) • z) / ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 (t * ∑ i, m i * (z i : ℝ))) := by
  -- The rounded multiplier tends to infinity, so directional convergence applies.
  have hj : Tendsto (fun n : ℕ => ⌊t * (n + 1 : ℕ)⌋₊) atTop atTop :=
    (tendsto_nat_floor_mul_atTop t ht).comp (tendsto_add_atTop_nat 1)
  have hval := (hdir z).comp hj
  -- Rounding and the added unit disappear after division by n + 1.
  have hratio := rounded_multiplier_ratio t ht.le
  -- Multiply the directional quotient by its multiplier-to-scale ratio.
  have hm := hratio.mul hval
  apply hm.congr'
  exact Eventually.of_forall fun n => by
    have hj0 : (((⌊t * (n + 1 : ℕ)⌋₊ + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    dsimp only [Function.comp_def]
    field_simp

/-- Rounding a scaled point produces a rational grid point at distance at most
the mesh size; independent lattice input to `lm:Bus54`. -/
theorem rational_grid_distance {d : ℕ} (x : Point d) (h : ℝ) (hh : 0 < h) :
    ‖x - h⁻¹ • latticeCast (fun i => ⌊h * x i⌋)‖ ≤ h⁻¹ := by
  apply (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hh.le)).mpr
  intro i
  change |x i - h⁻¹ * (⌊h * x i⌋ : ℝ)| ≤ h⁻¹
  have hlo := Int.floor_le (h * x i)
  have hhi := Int.lt_floor_add_one (h * x i)
  have heq : x i - h⁻¹ * (⌊h * x i⌋ : ℝ) =
      h⁻¹ * (h * x i - (⌊h * x i⌋ : ℝ)) := by
    field_simp
  rw [heq, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hh.le) (sub_nonneg.mpr hlo))]
  exact (mul_le_mul_of_nonneg_left (by linarith only [hhi] :
    h * x i - (⌊h * x i⌋ : ℝ) ≤ 1) (inv_nonneg.mpr hh.le)).trans_eq (mul_one _)

/-- The linear drift has the explicit coordinate Lipschitz bound used in the
finite rational net argument; independent lattice input to `lm:Bus54`. -/
theorem drift_difference_bound {d : ℕ} (m x y : Point d) :
    |(∑ i, m i * x i) - ∑ i, m i * y i| ≤
      (∑ i, |m i|) * ‖x - y‖ := by
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  calc
    _ ≤ ∑ i, |m i * x i - m i * y i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |m i| * ‖x - y‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (x - y) i) (abs_nonneg _)

/-- At a scaled lattice point the interpolant is the original lattice value;
independent lattice input to `lm:Bus54`. -/
theorem scaled_lattice_value {d : ℕ} (g : Lattice d → ℝ)
    (n : ℕ+) (j : ℕ) (z : Lattice d) :
    scaledInterpolation g n (((j : ℝ) / (n : ℝ)) • latticeCast z) = g (j • z) / n := by
  have hn : (n : ℝ) ≠ 0 := by positivity
  have heq : (n : ℝ) • (((j : ℝ) / (n : ℝ)) • latticeCast z) = latticeCast (j • z) := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, latticeCast,
      nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
    field_simp
  rw [scaledInterpolation, heq, interp_castL]

end ErgodicTheory.Shape
end

open MeasureTheory Filter Set Metric
open scoped Topology

noncomputable section

namespace ErgodicTheory.Shape

/-- Directional convergence and bounded lattice energy imply uniform sublinear
error on every lattice window; independent lattice input to `lm:Bus54`. -/
theorem uniform_lattice_limit
    (d : ℕ) (hd : 0 < d) (q : ℝ) (hq : (d : ℝ) < q)
    (g : Lattice d → ℝ) (m : Point d)
    (hdir : ∀ z, Tendsto
      (fun n => g ((n + 1) • z) / ((n + 1 : ℕ) : ℝ)) atTop
      (𝓝 (∑ i, m i * (z i : ℝ))))
    (henergy : ∀ R : ℕ, 1 ≤ R → ∃ K : ℝ, ∀ n : ℕ+,
      (n : ℝ)⁻¹ ^ d * latticeEnergy g q (lt_trans (Nat.cast_pos.mpr hd) hq) (n.val * R + 1) ≤ K) :
    ∀ C : ℝ, 0 < C → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, 0 < n →
        ∀ z : Lattice d, ‖latticeCast z‖ ≤ C * n →
          |g z - ∑ i, m i * (z i : ℝ)| ≤ ε * n := by
  classical
  intro C hC ε hε
  obtain ⟨R, hR⟩ := exists_nat_gt (C + 1)
  have hR1 : 1 ≤ R := by
    have : (1 : ℝ) < R := lt_trans (by linarith only [hC]) hR
    exact_mod_cast this.le
  obtain ⟨A, hA, hmod⟩ := lattice_energy_modulus d hd q hq g henergy R hR1
  let a : ℝ := 1 - (d : ℝ) / q
  let L : ℝ := ∑ i, |m i|
  have hL : 0 ≤ L := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hq0 : 0 < q := lt_trans (Nat.cast_pos.mpr hd) hq
  have ha : 0 < a := by dsimp [a]; rw [sub_pos, div_lt_one hq0]; exact hq
  -- Choose a mesh so that the common modulus and the drift error are small.
  have hc : Continuous (fun s : ℝ => A * (2 * s) ^ a + L * s) := by
    fun_prop (disch := positivity)
  have hz : A * (2 * (0 : ℝ)) ^ a + L * 0 = 0 := by
    rw [mul_zero, Real.zero_rpow ha.ne', mul_zero, mul_zero, add_zero]
  have ht : Tendsto (fun s : ℝ => A * (2 * s) ^ a + L * s) (𝓝 0) (𝓝 0) :=
    by simpa only [hz] using hc.tendsto 0
  obtain ⟨η, hη, hηsmall⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp ht (ε / 2) (by positivity))
  let δ : ℝ := min (η / 2) (1 / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδη : δ < η := lt_of_le_of_lt (min_le_left _ _) (by linarith only [hη])
  have hδ1 : 2 * δ ≤ 1 := by
    have hh : δ ≤ 1 / 4 := min_le_right _ _
    linarith only [hh]
  have hsmall : A * (2 * δ) ^ a + L * δ < ε / 2 := by
    have hdist : dist δ 0 < η := by
      simpa only [dist_zero_right, Real.norm_eq_abs, abs_of_pos hδ] using hδη
    have hh := hηsmall hdist
    rw [dist_zero_right, Real.norm_eq_abs] at hh
    exact (le_abs_self _).trans_lt hh
  obtain ⟨h, hh⟩ := exists_nat_one_div_lt hδ
  let H : ℝ := (h + 1 : ℕ)
  have hH : 0 < H := by dsimp [H]; positivity
  have hmesh : H⁻¹ < δ := by simpa only [H, Nat.cast_add, Nat.cast_one, one_div] using hh
  let zgrid : Point d → Lattice d := fun x i => ⌊H * x i⌋
  let center : Point d → Point d := fun x => H⁻¹ • latticeCast (zgrid x)
  have hnear (x : Point d) : ‖x - center x‖ < δ :=
    (rational_grid_distance x H hH).trans_lt hmesh
  -- Compactness selects finitely many rational grid centers.
  obtain ⟨F, hF⟩ := (isCompact_Icc : IsCompact (box d C)).elim_finite_subcover
    (fun x : box d C => ball (center x) δ) (fun _ => isOpen_ball) (by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, by simpa only [mem_ball, dist_eq_norm] using hnear x⟩)
  let j : ℕ → ℕ := fun n => ⌊H⁻¹ * (n + 1 : ℕ)⌋₊ + 1
  let y : ℕ → Point d → Point d := fun n x =>
    ((j n : ℝ) / ((n + 1 : ℕ) : ℝ)) • latticeCast (zgrid x)
  let u : ℕ → Point d → ℝ := fun n => scaledInterpolation g ⟨n + 1, by omega⟩
  have hy (x : Point d) : Tendsto (fun n => y n x) atTop (𝓝 (center x)) :=
    (rounded_multiplier_ratio H⁻¹ (inv_nonneg.mpr hH.le)).smul tendsto_const_nhds
  have hu (x : Point d) : Tendsto (fun n => u n (y n x)) atTop
      (𝓝 (H⁻¹ * ∑ i, m i * ((zgrid x) i : ℝ))) := by
    have heq (n : ℕ) : u n (y n x) = g (j n • zgrid x) / ((n + 1 : ℕ) : ℝ) :=
      scaled_lattice_value g ⟨n + 1, by omega⟩ (j n) (zgrid x)
    simp_rw [heq]
    exact moving_direction_limit g m hdir (zgrid x) H⁻¹ (inv_pos.mpr hH)
  -- One threshold works for every center in the finite net.
  have hevent : ∀ᶠ n : ℕ in atTop, ∀ x ∈ F,
      ‖y n x - center x‖ < δ ∧
      |u n (y n x) - H⁻¹ * ∑ i, m i * ((zgrid x) i : ℝ)| < ε / 2 := by
    apply F.eventually_all.mpr
    intro x _
    have hp := (Metric.tendsto_atTop.mp (hy x) δ hδ)
    have hv := (Metric.tendsto_atTop.mp (hu x) (ε / 2) (by positivity))
    filter_upwards [eventually_atTop.mpr hp, eventually_atTop.mpr hv] with n hn hvn
    simpa only [dist_eq_norm, Real.norm_eq_abs] using And.intro hn hvn
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
  refine ⟨N + 1, ?_⟩
  intro n hn hn0 z hz
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0.ne'
  have hk : N ≤ k := by omega
  have hnpos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  let v : Point d := ((k + 1 : ℕ) : ℝ)⁻¹ • latticeCast z
  have hvnorm : ‖v‖ ≤ C := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnpos)]
    exact (mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hnpos.le)).trans_eq (by
      field_simp)
  have hvbox : v ∈ box d C := by
    constructor <;> intro i
    · exact neg_le_of_abs_le ((norm_le_pi_norm v i).trans hvnorm)
    · exact le_of_abs_le ((norm_le_pi_norm v i).trans hvnorm)
  obtain ⟨x, hxF, hx⟩ := mem_iUnion₂.mp (hF hvbox)
  have hvcenter : ‖v - center x‖ < δ := by simpa only [mem_ball, dist_eq_norm] using hx
  have hxn := hN k hk x hxF
  have hvy : ‖v - y k x‖ ≤ 2 * δ := by
    calc
      _ ≤ ‖v - center x‖ + ‖center x - y k x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * δ := by rw [norm_sub_rev (center x)]; linarith only [hvcenter, hxn.1]
  have hvR : v ∈ box d R := by
    constructor <;> intro i
    · have := hvbox.1 i; change -(R : ℝ) ≤ v i; linarith only [this, hR]
    · have := hvbox.2 i; change v i ≤ (R : ℝ); linarith only [this, hR]
  have hyR : y k x ∈ box d R := by
    have hyv : ‖y k x - v‖ ≤ 1 := by rw [norm_sub_rev]; exact hvy.trans hδ1
    constructor <;> intro i
    · have hh := (abs_le.mp ((norm_le_pi_norm (y k x - v) i).trans hyv)).1
      have hv := hvbox.1 i
      change -(R : ℝ) ≤ y k x i
      change -1 ≤ y k x i - v i at hh
      linarith only [hh, hv, hR]
    · have hh := (abs_le.mp ((norm_le_pi_norm (y k x - v) i).trans hyv)).2
      have hv := hvbox.2 i
      change y k x i ≤ (R : ℝ)
      change y k x i - v i ≤ 1 at hh
      linarith only [hh, hv, hR]
  -- Move to the nearby lattice point, use its directional limit, then move the drift.
  have hosc : |u k v - u k (y k x)| ≤ A * (2 * δ) ^ a :=
    (hmod ⟨k + 1, by omega⟩ v hvR (y k x) hyR (hvy.trans hδ1)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hvy ha.le) hA)
  have hdrift : |(∑ i, m i * v i) - H⁻¹ * ∑ i, m i * ((zgrid x) i : ℝ)| ≤ L * δ := by
    have hc' : (∑ i, m i * (center x) i) = H⁻¹ * ∑ i, m i * ((zgrid x) i : ℝ) := by
      simp only [center, Pi.smul_apply, smul_eq_mul, latticeCast, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [← hc']
    exact (drift_difference_bound m v (center x)).trans
      (mul_le_mul_of_nonneg_left hvcenter.le hL)
  have herr : |u k v - ∑ i, m i * v i| ≤ ε := by
    have htri := abs_sub_le (u k v) (u k (y k x)) (∑ i, m i * v i)
    have htri' := abs_sub_le (u k (y k x))
      (H⁻¹ * ∑ i, m i * ((zgrid x) i : ℝ)) (∑ i, m i * v i)
    rw [abs_sub_comm (H⁻¹ * _)] at htri'
    linarith only [htri, htri', hosc, hxn.2, hdrift, hsmall]
  -- Evaluate the scaled interpolant at the original lattice point.
  have huval : u k v = g z / ((k + 1 : ℕ) : ℝ) := by
    have heq := scaled_lattice_value g ⟨k + 1, by omega⟩ 1 z
    simp only [Nat.cast_one, one_div, one_smul] at heq
    exact heq
  have hdot : (∑ i, m i * v i) = (∑ i, m i * (z i : ℝ)) / ((k + 1 : ℕ) : ℝ) := by
    simp only [v, Pi.smul_apply, smul_eq_mul, latticeCast, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [huval, hdot, ← sub_div, abs_div, abs_of_pos hnpos] at herr
  exact (div_le_iff₀ hnpos).mp herr

end ErgodicTheory.Shape
end
