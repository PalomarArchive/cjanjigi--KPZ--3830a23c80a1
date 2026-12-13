module

public import KPZHorizon.OCY.ChaosVariance
public import KPZHorizon.OCY.ChaosFloorCells
public import KPZHorizon.OCY.PoissonProduct
public import GaussianAnalysis.MultipleIntegral.OrderedNorm
public import KPZHorizon.Frozen.OCY.Chaos.SdChaosTerm

/-! The deterministic estimates in H `eq:Ikbd1`, `eq:Dirnm`, `eq:sibd`
and `sin3`, with the floor corrections in KH-E40. -/

@[expose] public section

open MeasureTheory
open PathLaws.Polymer.SemiDiscrete
open scoped BigOperators
open scoped ENNReal

namespace KPZHorizon.ChaosBound

/-- H `OCYchaos`: counting measure in the row coordinate times Lebesgue
measure in the Brownian coordinate splits every measurable set of positive mass. -/
theorem sd_noise_atomless :
    GaussianAnalysis.MultipleIntegral.IsAtomlessMeasure sdNoiseMeasure := by
  intro s hs hpos
  -- Cover the space by countably many row cells smaller than the given mass.
  obtain ⟨ε, hε, hεs⟩ := exists_between hpos
  have hfin : ε ≠ ∞ := ne_top_of_lt hεs
  have hr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hfin
  let C (p : ℤ × ℤ) : Set (ℤ × ℝ) :=
    {p.1} ×ˢ Set.Ico ((p.2 : ℝ) * ε.toReal) (((p.2 : ℝ) + 1) * ε.toReal)
  have hC (p : ℤ × ℤ) : MeasurableSet (C p) :=
    (measurableSet_singleton _).prod measurableSet_Ico
  have hmass (p : ℤ × ℤ) : sdNoiseMeasure (C p) = ε := by
    dsimp only [C, sdNoiseMeasure]
    rw [Measure.prod_prod, Measure.count_singleton, one_mul, Real.volume_Ico]
    rw [show ((p.2 : ℝ) + 1) * ε.toReal - p.2 * ε.toReal = ε.toReal by ring]
    exact ENNReal.ofReal_toReal hfin
  have hcover : s = ⋃ p : ℤ × ℤ, s ∩ C p := by
    apply Set.Subset.antisymm
    · intro z hz
      apply Set.mem_iUnion.mpr
      refine ⟨(z.1, ⌊z.2 / ε.toReal⌋), hz, rfl, ?_⟩
      exact ⟨(le_div_iff₀ hr).mp (Int.floor_le _),
        (div_lt_iff₀ hr).mp (Int.lt_floor_add_one _)⟩
    · exact Set.iUnion_subset (fun _ => Set.inter_subset_left)
  -- Some cell meets the set in positive mass; that intersection is the split.
  have hex : ∃ p : ℤ × ℤ, 0 < sdNoiseMeasure (s ∩ C p) := by
    by_contra! h
    apply hpos.ne'
    rw [hcover]
    exact measure_iUnion_null (fun p => le_antisymm (h p) bot_le)
  obtain ⟨p, hp⟩ := hex
  refine ⟨s ∩ C p, Set.inter_subset_left, hs.inter (hC p), hp, ?_⟩
  exact (measure_mono Set.inter_subset_right).trans_lt ((hmass p).trans_lt hεs)

/-- H `OCYchaos`: the sharp ordered isometry identifies the chaos-term
second moment with the mass of its deterministic kernel. -/
theorem term_sq_integral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 sdNoiseMeasure → Ω → ℝ) (k : ℕ) (I : SdMultipleIntegral P W k)
    (mn : LevelInterval) (xy : OrderedEndpoints)
    (hK : MemLp (sdChaosKernel k mn xy) 2 (Measure.pi (fun _ : Fin k => sdNoiseMeasure))) :
    Integrable (fun ω => (sdChaosTerm P k I mn xy hK : Ω → ℝ) ω ^ 2) P ∧
    (∫ ω, (sdChaosTerm P k I mn xy hK : Ω → ℝ) ω ^ 2 ∂P) =
      ∫ z, sdChaosKernel k mn xy z ^ 2 ∂Measure.pi (fun _ : Fin k => sdNoiseMeasure) := by
  let : SigmaFinite sdNoiseMeasure := by unfold sdNoiseMeasure; infer_instance
  obtain ⟨hK', ho, _⟩ := kernel_memLp k mn xy
  have he : hK'.toLp (sdChaosKernel k mn xy) = hK.toLp (sdChaosKernel k mn xy) := rfl
  rw [he] at ho
  obtain ⟨_, hi, hv⟩ :=
    GaussianAnalysis.MultipleIntegral.integral_sq_eq_integral_sq_of_is_ordered_kernel_core
      sdNoiseMeasure sd_noise_atomless P W I.property.1 k I.val I.property.2
      Prod.snd (hK.toLp (sdChaosKernel k mn xy)) ho
  refine ⟨hi, hv.trans ?_⟩
  apply integral_congr_ae
  filter_upwards [hK.coeFn_toLp] with z hz
  exact congrArg (fun a : ℝ => a ^ 2) hz

/-- H `eq:Ikbd1`: the Poisson-product comparison reduces the kernel mass
to the finite sum of inverse square roots of the level gaps. -/
theorem kernel_mass_le_composition_sum :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
      ∀ mn : LevelInterval, ∀ xy : OrderedEndpoints, xy.1.1 < xy.1.2 →
      Integrable (fun z => sdChaosKernel k mn xy z ^ 2)
        (Measure.pi (fun _ : Fin k => sdNoiseMeasure)) ∧
      (∫ z, sdChaosKernel k mn xy z ^ 2
        ∂Measure.pi (fun _ : Fin k => sdNoiseMeasure)) ≤
      C ^ k * ((2 : ℝ) ^ (2 * (mn.1.2 - mn.1.1).toNat) *
        ((mn.1.2 - mn.1.1).toNat.factorial : ℝ) ^ 2 *
        (xy.1.2 - xy.1.1) ^ k *
        PathLaws.Poisson.q (mn.1.2 - mn.1.1) (xy.1.2 - xy.1.1) ^ 2 /
          (Real.pi ^ (((k + 1 : ℕ) : ℝ) / 2) *
            ((2 * (mn.1.2 - mn.1.1).toNat + k).factorial : ℝ))) *
      ∑' nv : levelSimplex k mn.1.1 mn.1.2,
        ∏ i : Fin (k + 1), 1 / Real.sqrt (max (levelGap k mn.1.1 mn.1.2 nv i) 1 : ℕ) := by
  obtain ⟨C, hC, hbound⟩ := poisson_sq_product_bound_impl
  refine ⟨C, hC, fun k hk mn xy hxy => ?_⟩
  let : Fintype (levelSimplex k mn.1.1 mn.1.2) := (finite_levels k mn).fintype
  -- Integrate the pointwise comparison for each fixed tuple of levels.
  have hi := kernel_sq_integral k hk mn xy
  refine ⟨hi.1, ?_⟩
  have hlocal (nv : levelSimplex k mn.1.1 mn.1.2) :
      (∫ v, poissonSqProduct k mn.1.1 mn.1.2 xy.1.1 xy.1.2 nv v
        ∂PathLaws.Simplex.simplexMeasure k xy.1.1 xy.1.2) ≤
      C ^ k * (∫ v, poissonG k mn.1.1 mn.1.2 xy.1.1 xy.1.2 nv v
        ∂PathLaws.Simplex.simplexMeasure k xy.1.1 xy.1.2) := by
    rw [← integral_const_mul]
    apply integral_mono (hi.2.1 nv)
      ((poisson_g_integral_impl k hk _ _ mn.property _ _ hxy nv).1.const_mul _)
    intro v
    exact hbound k hk _ _ mn.property _ _ hxy nv v
  -- Substitute the explicit Dirichlet mass and sum the finite level simplex.
  rw [hi.2.2.2, tsum_fintype, tsum_fintype]
  calc
    _ ≤ ∑ nv : levelSimplex k mn.1.1 mn.1.2,
        C ^ k * (∫ v, poissonG k mn.1.1 mn.1.2 xy.1.1 xy.1.2 nv v
          ∂PathLaws.Simplex.simplexMeasure k xy.1.1 xy.1.2) :=
      Finset.sum_le_sum (fun nv _ => hlocal nv)
    _ = _ := by
      simp_rw [(poisson_g_integral_impl k hk _ _ mn.property _ _ hxy _).2]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro nv _
      ring

/-- H `eq:Ikbd1`: Stirling's upper and lower bounds leave a square-root
factor in the level gap and a power of the enlarged count in the denominator. -/
theorem factorial_ratio_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ d k : ℕ, 1 ≤ d → 1 ≤ k →
      (2 : ℝ) ^ (2 * d) * (d.factorial : ℝ) ^ 2 / ((2 * d + k).factorial : ℝ) ≤
        A ^ k * Real.sqrt d / (2 * d + k : ℕ) ^ k := by
  let B := Stirling.stirlingSeq 1
  let D := max (2 * B ^ 2) 1
  have hD : 1 ≤ D := le_max_right _ _
  refine ⟨D * Real.exp 1, mul_pos (lt_of_lt_of_le zero_lt_one hD) (Real.exp_pos _), ?_⟩
  intro d k hd hk
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  let M := 2 * d + k
  have hM : (0 : ℝ) < M := by dsimp only [M]; positivity
  have hu : (d.factorial : ℝ) ≤
      B * (Real.sqrt (2 * d) * ((d : ℝ) / Real.exp 1) ^ d) := by
    have h := Stirling.stirlingSeq'_antitone (show 0 ≤ d - 1 from Nat.zero_le _)
    simp only [Function.comp_def, Nat.succ_eq_add_one, zero_add,
      Nat.sub_add_cancel hd] at h
    exact (div_le_iff₀ (by positivity)).mp h
  have hu₂ : (d.factorial : ℝ) ^ 2 ≤
      B ^ 2 * (2 * d) * ((d : ℝ) / Real.exp 1) ^ (2 * d) := by
    have h := mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ d.factorial) hu
    simp only [← sq] at h
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      ← pow_mul, Nat.mul_comm d 2] at h
    simpa only [mul_assoc] using h
  have hp : (2 : ℝ) ^ (2 * d) * ((d : ℝ) / Real.exp 1) ^ (2 * d) ≤
      ((M : ℝ) / Real.exp 1) ^ (2 * d) := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    dsimp only [M]
    push_cast
    rw [← mul_div_assoc]
    apply (div_le_div_iff_of_pos_right (Real.exp_pos 1)).mpr
    exact le_add_of_nonneg_right (Nat.cast_nonneg k)
  have hs : (d : ℝ) ≤ Real.sqrt d * Real.sqrt (2 * Real.pi * M) := by
    calc
      _ = Real.sqrt d * Real.sqrt d := (Real.mul_self_sqrt hdpos.le).symm
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
        have hπ : 1 ≤ 2 * Real.pi := by linarith only [Real.two_le_pi]
        have hdM : (d : ℝ) ≤ M := by exact_mod_cast (show d ≤ M from by dsimp only [M]; omega)
        exact hdM.trans
          (le_mul_of_one_le_left hM.le hπ)
  have hn : (2 : ℝ) ^ (2 * d) * (d.factorial : ℝ) ^ 2 ≤
      (2 * B ^ 2 * Real.sqrt d) *
        (Real.sqrt (2 * Real.pi * M) * ((M : ℝ) / Real.exp 1) ^ (2 * d)) := by
    calc
      _ ≤ (2 : ℝ) ^ (2 * d) *
          (B ^ 2 * (2 * d) * ((d : ℝ) / Real.exp 1) ^ (2 * d)) :=
        mul_le_mul_of_nonneg_left hu₂ (by positivity)
      _ ≤ B ^ 2 * (2 * d) * ((M : ℝ) / Real.exp 1) ^ (2 * d) := by
        nlinarith only [mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ B ^ 2 * (2 * d))]
      _ ≤ _ := by
        nlinarith only [mul_le_mul_of_nonneg_left hs
          (by positivity : 0 ≤ 2 * B ^ 2 * ((M : ℝ) / Real.exp 1) ^ (2 * d))]
  have hl := Stirling.le_factorial_stirling M
  change Real.sqrt (2 * Real.pi * M) * ((M : ℝ) / Real.exp 1) ^ M ≤
    (M.factorial : ℝ) at hl
  have he : ((M : ℝ) / Real.exp 1) ^ (2 * d) * (M : ℝ) ^ k =
      Real.exp 1 ^ k * ((M : ℝ) / Real.exp 1) ^ M := by
    dsimp only [M]
    rw [pow_add, div_pow, div_pow]
    field_simp
  have hconst : 2 * B ^ 2 ≤ D ^ k := (le_max_left _ _).trans
    (by simpa only [pow_one] using pow_le_pow_right₀ hD hk)
  apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < M.factorial)
    (pow_pos hM k)).mpr
  calc
    _ ≤ ((2 * B ^ 2 * Real.sqrt d) *
        (Real.sqrt (2 * Real.pi * M) * ((M : ℝ) / Real.exp 1) ^ (2 * d))) *
          (M : ℝ) ^ k := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = (2 * B ^ 2 * Real.exp 1 ^ k * Real.sqrt d) *
        (Real.sqrt (2 * Real.pi * M) * ((M : ℝ) / Real.exp 1) ^ M) := by
      calc
        _ = (2 * B ^ 2 * Real.sqrt d * Real.sqrt (2 * Real.pi * M)) *
            (((M : ℝ) / Real.exp 1) ^ (2 * d) * (M : ℝ) ^ k) := by ring
        _ = _ := by rw [he]; ring
    _ ≤ (2 * B ^ 2 * Real.exp 1 ^ k * Real.sqrt d) * (M.factorial : ℝ) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst (by positivity))
          (Real.sqrt_nonneg _)) (by positivity)

private theorem square_root_constants (k : ℕ) :
    Real.sqrt 2 ^ k * Real.sqrt (k + 1 : ℕ) ≤ (4 : ℝ) ^ k := by
  have h₂ : Real.sqrt 2 ≤ 2 := Real.sqrt_le_self_iff.mpr (Or.inr (by norm_num))
  have hn : Real.sqrt (k + 1 : ℕ) ≤ (2 : ℝ) ^ k := by
    have h₁ : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.le_add_left 1 k
    exact (Real.sqrt_le_self_iff.mpr (Or.inr h₁)).trans
      (by exact_mod_cast (show k < 2 ^ k from Nat.lt_two_pow_self).succ_le)
  calc
    _ ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ k :=
      mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg _) h₂ k) hn
        (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by rw [← mul_pow]; norm_num

private theorem enlarged_gap_power_bound (d k : ℕ) (hd : 1 ≤ d) :
    Real.sqrt d * ((d : ℝ) + k) ^ (((k : ℝ) - 1) / 2) /
        (2 * (d : ℝ) + k) ^ k ≤ 1 / (d : ℝ) ^ ((k : ℝ) / 2) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hD : 0 < (d : ℝ) + k := add_pos_of_pos_of_nonneg hd0 (Nat.cast_nonneg _)
  have hM : 0 < 2 * (d : ℝ) + k := by positivity
  apply (div_le_div_iff₀ (pow_pos hM k) (Real.rpow_pos_of_pos hd0 _)).mpr
  rw [one_mul]
  calc
    _ = ((d : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ ((k : ℝ) / 2)) *
        ((d : ℝ) + k) ^ (((k : ℝ) - 1) / 2) := by rw [Real.sqrt_eq_rpow]; ring
    _ = (d : ℝ) ^ (((k : ℝ) + 1) / 2) *
        ((d : ℝ) + k) ^ (((k : ℝ) - 1) / 2) := by
      rw [← Real.rpow_add hd0]
      congr 2
      ring
    _ ≤ ((d : ℝ) + k) ^ (((k : ℝ) + 1) / 2) *
        ((d : ℝ) + k) ^ (((k : ℝ) - 1) / 2) :=
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hd0.le (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by positivity))
        (Real.rpow_nonneg hD.le _)
    _ = ((d : ℝ) + k) ^ k := by
      rw [← Real.rpow_add hD, ← Real.rpow_natCast]
      congr 1
      ring
    _ ≤ _ := pow_le_pow_left₀ hD.le (by linarith only [hd0]) k

/-- H `eq:Ikbd1` and the estimate after `sin3`: combine the factorial ratio,
the square-root constants and the enlarged simplex length. -/
theorem factorial_composition_prefactor_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ d k : ℕ, 1 ≤ d → 1 ≤ k →
      ((2 : ℝ) ^ (2 * d) * (d.factorial : ℝ) ^ 2 / ((2 * d + k).factorial : ℝ)) *
        (Real.sqrt 2 ^ k * Real.sqrt (k + 1 : ℕ)) *
        ((d : ℝ) + k) ^ (((k : ℝ) - 1) / 2) ≤
      A ^ k / (d : ℝ) ^ ((k : ℝ) / 2) := by
  obtain ⟨A, hA, hbound⟩ := factorial_ratio_bound
  refine ⟨A * 4, mul_pos hA (by norm_num), fun d k hd hk => ?_⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hD : 0 ≤ (d : ℝ) + k := add_nonneg hd0.le (Nat.cast_nonneg _)
  have hf := hbound d k hd hk
  push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hf
  calc
    _ ≤ (A ^ k * Real.sqrt d / (2 * (d : ℝ) + k) ^ k) * (4 : ℝ) ^ k *
        ((d : ℝ) + k) ^ (((k : ℝ) - 1) / 2) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hD _)
      exact mul_le_mul hf (square_root_constants k) (by positivity) (by positivity)
    _ = (A ^ k * (4 : ℝ) ^ k) *
        (Real.sqrt d * ((d : ℝ) + k) ^ (((k : ℝ) - 1) / 2) / (2 * (d : ℝ) + k) ^ k) := by ring
    _ ≤ (A ^ k * (4 : ℝ) ^ k) * (1 / (d : ℝ) ^ ((k : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left (enlarged_gap_power_bound d k hd) (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- H `IgammaL2bd`, KH-E39 and KH-E40: the universal deterministic kernel bound. -/
theorem kernel_variance_bound_impl :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ), 1 ≤ k →
      ∀ (mn : LevelInterval), mn.1.1 < mn.1.2 →
      ∀ (xy : OrderedEndpoints), xy.1.1 < xy.1.2 →
        Integrable (fun z => sdChaosKernel k mn xy z ^ 2)
          (Measure.pi (fun _ : Fin k => sdNoiseMeasure)) ∧
        (∫ z, sdChaosKernel k mn xy z ^ 2
          ∂Measure.pi (fun _ : Fin k => sdNoiseMeasure)) ≤
          C ^ k * (xy.1.2 - xy.1.1) ^ k *
              PathLaws.Poisson.q (mn.1.2 - mn.1.1) (xy.1.2 - xy.1.1) ^ 2 /
            ((mn.1.2 - mn.1.1 : ℝ) ^ ((k : ℝ) / 2) *
              Real.Gamma (((k : ℝ) + 1) / 2)) :=
by
  obtain ⟨C, hC, hq⟩ := kernel_mass_le_composition_sum
  obtain ⟨A, hA, hpre⟩ := factorial_composition_prefactor_bound
  refine ⟨C * A, mul_pos hC hA, fun k hk mn hmn xy hxy => ?_⟩
  obtain ⟨hi, hqxy⟩ := hq k hk mn xy hxy
  refine ⟨hi, ?_⟩
  let d := (mn.1.2 - mn.1.1).toNat
  have hdint : (d : ℤ) = mn.1.2 - mn.1.1 := Int.toNat_of_nonneg (sub_nonneg.mpr mn.property)
  have hd : 1 ≤ d := by omega
  have hdreal : (d : ℝ) = ((mn.1.2 - mn.1.1 : ℤ) : ℝ) := by exact_mod_cast hdint
  let H := (xy.1.2 - xy.1.1) ^ k *
    PathLaws.Poisson.q (mn.1.2 - mn.1.1) (xy.1.2 - xy.1.1) ^ 2
  let P := Real.pi ^ (((k + 1 : ℕ) : ℝ) / 2)
  let F := (2 : ℝ) ^ (2 * d) * (d.factorial : ℝ) ^ 2 / ((2 * d + k).factorial : ℝ)
  let V := (Real.sqrt 2 ^ k * Real.sqrt (k + 1 : ℕ)) *
    ((d : ℝ) + k) ^ (((k : ℝ) - 1) / 2)
  let G := Real.Gamma (((k : ℝ) + 1) / 2)
  let S := ∑' nv : levelSimplex k mn.1.1 mn.1.2,
    ∏ i : Fin (k + 1), 1 / Real.sqrt (max (levelGap k mn.1.1 mn.1.2 nv i) 1 : ℕ)
  have hP : 0 < P := Real.rpow_pos_of_pos Real.pi_pos _
  have hG : 0 < G := Real.Gamma_pos_of_pos (by positivity)
  have hH : 0 ≤ H := mul_nonneg (pow_nonneg (sub_pos.mpr hxy).le k) (sq_nonneg _)
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hp : Real.sqrt Real.pi ^ (k + 1) = P := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    congr 1
    ring
  -- Floor-cell integration supplies the half-power Dirichlet mass.
  have hS : S ≤ V * P / G := by
    have h := level_composition_mass k hk mn
    rw [← hdreal, hp] at h
    exact h
  -- Stirling and the enlarged-length estimate leave the required power of the level gap.
  have hFV : F * V ≤ A ^ k / (d : ℝ) ^ ((k : ℝ) / 2) := by
    simpa only [F, V, mul_assoc] using hpre d k hd hk
  have hI : (∫ z, sdChaosKernel k mn xy z ^ 2
      ∂Measure.pi (fun _ : Fin k => sdNoiseMeasure)) ≤ C ^ k * H / P * F * S := by
    convert hqxy using 1
    dsimp only [H, P, F, S, d]
    ring
  have hfinal : (∫ z, sdChaosKernel k mn xy z ^ 2
      ∂Measure.pi (fun _ : Fin k => sdNoiseMeasure)) ≤
        (C * A) ^ k * H / ((d : ℝ) ^ ((k : ℝ) / 2) * G) := by
    calc
      _ ≤ C ^ k * H / P * F * S := hI
      _ ≤ (C ^ k * H / P * F) * (V * P / G) :=
        mul_le_mul_of_nonneg_left hS
          (mul_nonneg (div_nonneg (mul_nonneg (pow_nonneg hC.le _) hH) hP.le) hF)
      _ = (C ^ k * H / G) * (F * V) := by
        field_simp [hP.ne']
      _ ≤ (C ^ k * H / G) * (A ^ k / (d : ℝ) ^ ((k : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hFV (div_nonneg (mul_nonneg (pow_nonneg hC.le _) hH) hG.le)
      _ = _ := by rw [mul_pow]; ring
  simpa only [H, G, hdreal, Int.cast_sub, mul_assoc] using hfinal

/-- H `IgammaL2bd`: transfer the deterministic bound by the sharp ordered isometry. -/
theorem term_variance_bound_impl :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
        (W : Lp ℝ 2 sdNoiseMeasure → Ω → ℝ),
      ∀ (k : ℕ), 1 ≤ k →
      ∀ I : SdMultipleIntegral P W k,
      ∀ (mn : LevelInterval), mn.1.1 < mn.1.2 →
      ∀ (xy : OrderedEndpoints), xy.1.1 < xy.1.2 →
      ∃ hK : MemLp (sdChaosKernel k mn xy) 2
          (Measure.pi (fun _ : Fin k => sdNoiseMeasure)),
        Integrable (fun ω => (sdChaosTerm P k I mn xy hK : Ω → ℝ) ω ^ 2) P ∧
        (∫ ω, (sdChaosTerm P k I mn xy hK : Ω → ℝ) ω ^ 2 ∂P) ≤
          C ^ k * (xy.1.2 - xy.1.1) ^ k *
              PathLaws.Poisson.q (mn.1.2 - mn.1.1) (xy.1.2 - xy.1.1) ^ 2 /
            ((mn.1.2 - mn.1.1 : ℝ) ^ ((k : ℝ) / 2) *
              Real.Gamma (((k : ℝ) + 1) / 2)) :=
by
  obtain ⟨C, hC, hbound⟩ := kernel_variance_bound_impl
  refine ⟨C, hC, fun {Ω} _ P W k hk I mn hmn xy hxy => ?_⟩
  obtain ⟨hK, _, _⟩ := kernel_memLp k mn xy
  -- The kernel belongs to one strict ordering, so the isometry has constant one.
  obtain ⟨hi, hv⟩ := term_sq_integral P W k I mn xy hK
  exact ⟨hK, hi, hv.trans_le (hbound k hk mn hmn xy hxy).2⟩

end KPZHorizon.ChaosBound

end
