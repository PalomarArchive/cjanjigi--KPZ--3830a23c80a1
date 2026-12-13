module

public import KPZErgodicity.Main.Busemann.GreenBridgeTonelli
public import KPZErgodicity.Main.Busemann.GreenBridgeHeatTail
public import KPZErgodicity.Main.Busemann.GreenBridgeInverse
public import KPZErgodicity.Main.Busemann.GreenRealLimit
import GreensCDRP.Probability.MomentGrowth

@[expose] public section

open MeasureTheory Filter

namespace KPZErgodicity

/-- The all-index Chapman–Kolmogorov and positivity step in
`runs/KM-PROVE-BUSEMANN-SHIFT-ASSEMBLY/source-time-plan.md`, from
`green_chapman_kolmogorov_ae` and `GreensCDRP.isRnField_ae_positive`. -/
theorem green_bridge_integrable_pos_ae
    (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (a v d t y : ℝ) (had : a < d) (hdt : d < t),
      Integrable (fun u : ℝ => AppendixC.green (Z ω) d u t y hdt *
        AppendixC.green (Z ω) a v d u had) ∧
      0 < AppendixC.green (Z ω) a v t y (had.trans hdt) := by
  -- Both properties hold simultaneously for every choice of strict times.
  filter_upwards [green_chapman_kolmogorov_ae Ω P W hW Z hZ,
    GreensCDRP.isRnField_ae_positive Ω P W hW Z hZ] with ω hck hp
  intro a v d t y had hdt
  refine ⟨(hck a v d t y had hdt).1, ?_⟩
  exact mul_pos (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr (had.trans hdt)) _)
    (hp a v t y 1 (had.trans hdt).le)


private theorem ae_eventually_le_of_quadratic_expectation
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hXi : ∀ n, Integrable (X n) P)
    (hXp : ∀ᵐ ω ∂P, ∀ n, 0 ≤ X n ω)
    (A c : ℝ) (hA : 0 < A) (hc : 0 < c)
    (hbound : ∀ᶠ n : ℕ in atTop,
      (∫ ω, X n ω ∂P) ≤ A * Real.exp (-c * ((n : ℝ) + 1) ^ 2)) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      X n ω ≤ Real.exp (-(c / 2) * ((n : ℝ) + 1) ^ 2) := by
  let threshold : ℕ → ℝ := fun n => Real.exp (-(c / 2) * ((n : ℝ) + 1) ^ 2)
  let b : ℕ → ℝ := fun n => (∫ ω, X n ω ∂P) / threshold n
  have hb0 (n : ℕ) : 0 ≤ b n := by
    apply div_nonneg _ (Real.exp_pos _).le
    exact integral_nonneg_of_ae (hXp.mono fun _ h => h n)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hbound
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / c)
  have hK' : 1 ≤ (c / 2) * (K : ℝ) := by
    have := (div_lt_iff₀ hc).mp hK
    nlinarith
  -- The quadratic bound gives a summable sequence of Markov bounds.
  have hsum : Summable b := by
    apply (summable_nat_add_iff (N + K)).mp
    refine Summable.of_nonneg_of_le (fun n => hb0 (n + (N + K))) ?_
      ((Real.summable_exp_neg_nat).mul_left A)
    intro n
    have hnN : N ≤ n + (N + K) := by omega
    have hnk : (K : ℝ) ≤ ((n + (N + K) : ℕ) : ℝ) := by
      exact_mod_cast (show K ≤ n + (N + K) by omega)
    have hn0 : (0 : ℝ) ≤ ((n + (N + K) : ℕ) : ℝ) := Nat.cast_nonneg _
    have hb := hN _ hnN
    dsimp [b, threshold]
    apply (div_le_iff₀ (Real.exp_pos _)).2
    calc
      _ ≤ A * Real.exp (-c * (((n + (N + K) : ℕ) : ℝ) + 1) ^ 2) := hb
      _ ≤ (A * Real.exp (-(n : ℝ))) *
          Real.exp (-(c / 2) * (((n + (N + K) : ℕ) : ℝ) + 1) ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA.le
        have hlarge : 1 ≤ (c / 2) * (((n + (N + K) : ℕ) : ℝ) + 1) := by
          nlinarith
        have hm := mul_nonneg (sub_nonneg.mpr hlarge)
          (show 0 ≤ (((n + (N + K) : ℕ) : ℝ) + 1) by positivity)
        push_cast at *
        nlinarith
  have hY (n : ℕ) : AEMeasurable (fun ω => ENNReal.ofReal (X n ω)) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hXi n).aestronglyMeasurable.aemeasurable
  have hmom (n : ℕ) :
      (∫⁻ ω, (ENNReal.ofReal (X n ω)) ^ (1 : ℝ) ∂P) ≤
        ENNReal.ofReal (b n * threshold n ^ (1 : ℝ)) := by
    simp only [ENNReal.rpow_one, Real.rpow_one]
    rw [← ofReal_integral_eq_lintegral_ofReal (hXi n) (hXp.mono fun _ h => h n)]
    apply ENNReal.ofReal_le_ofReal
    dsimp [b]
    rw [div_mul_cancel₀ _ (ne_of_gt (Real.exp_pos _))]
  -- Borel–Cantelli gives eventual control on one event.
  have hev := GreensCDRP.ae_eventually_lt_of_summable_moment_bound hY (p := 1)
    one_pos (c := threshold) (b := b) (fun _ => Real.exp_pos _) hb0 hsum hmom
  filter_upwards [hev] with ω hω
  filter_upwards [hω] with n hn
  exact le_of_lt ((ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mp hn)

/-- The weighted exterior moment step in `runs/KM-PROVE-BUSEMANN-SHIFT-ASSEMBLY/source-time-plan.md`, using `normalized_green_weighted_bridge_moment` and `heat_bridge_exterior_quadratic_bound`. -/
theorem normalized_green_fixed_gap_exterior_moment
    (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (Δ b t y ℓ p h : ℝ) (N : ℕ) (hΔ : 0 < Δ) (hℓp : ℓ < p) (hph : p < h)
    (ht : -((N : ℝ) + 1) < t) :
    let L : ℕ → ℝ := fun n => (n : ℝ) + (N : ℝ) + 1
    let d : ℕ → ℝ := fun n => -L n
    let a : ℕ → ℝ := fun n => d n - Δ
    let v : ℕ → ℝ := fun n => p * L n + b
    let E : ℕ → Set ℝ := fun n => (Set.Ioo (ℓ * L n) (h * L n))ᶜ
    let had : ∀ n, a n < d n := fun n => by dsimp [a]; linarith
    let hdt : ∀ n, d n < t := fun n => by
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      dsimp [d, L]; linarith only [ht, hn]
    let F : ℕ → ℝ → ℝ := fun n u => GreensCDRP.heat Δ (u - v n) *
      GreensCDRP.heat (t - d n) (y - u) / GreensCDRP.heat (t - a n) (y - v n)
    let X : ℕ → Ω → ℝ := fun n ω => ∫ u in E n, F n u *
      (Z ω (⟨(a n, v n, d n, u), (had n).le⟩, 1) *
       Z ω (⟨(d n, u, t, y), (hdt n).le⟩, 1))
    (∀ n, IntegrableOn (F n) (E n) ∧
      Integrable (fun q : Ω × ℝ => F n q.2 *
        (Z q.1 (⟨(a n, v n, d n, q.2), (had n).le⟩, 1) *
         Z q.1 (⟨(d n, q.2, t, y), (hdt n).le⟩, 1))) (P.prod (volume.restrict (E n)))) ∧
    (∀ n, Integrable (X n) P) ∧
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ᶠ n in atTop,
      (∫ ω, X n ω ∂P) ≤ A * Real.exp (-c * ((n : ℝ) + 1) ^ 2) := by
  intro L d a v E had hdt F X
  obtain ⟨C, hC, hm⟩ := normalized_green_weighted_bridge_moment
  obtain ⟨c, B, hc, hB, htail⟩ :=
    heat_bridge_exterior_quadratic_bound Δ b t y ℓ p h N hΔ hℓp hph ht
  -- The actual heat ratio is measurable and integrable at every index.
  have hF (n : ℕ) : Measurable (F n) := by
    apply Continuous.measurable
    apply Continuous.div_const
    exact ((GreensCDRP.HeatKernel.continuous_heat_space Δ).comp (by fun_prop)).mul
      ((GreensCDRP.HeatKernel.continuous_heat_space (t - d n)).comp (by fun_prop))
  have hFp (n : ℕ) (u : ℝ) : 0 ≤ F n u := by
    dsimp [F]
    exact div_nonneg (mul_nonneg (GreensCDRP.HeatKernel.heat_pos hΔ _).le
      (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr (hdt n)) _).le)
      (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr ((had n).trans (hdt n))) _).le
  have hFi (n : ℕ) : IntegrableOn (F n) (E n) := by
    have hi := heat_bridge_ratio_integrableOn Δ (t - d n) (v n) y hΔ
      (sub_pos.mpr (hdt n)) (E n)
    have heq : Δ + (t - d n) = t - a n := by dsimp [a]; ring
    simpa only [F, heq] using hi
  have hmoment (n : ℕ) := hm Ω P W hW Z hZ (a n) (d n) t (v n) y
    (had n) (hdt n) (E n) measurableSet_Ioo.compl (F n) (hF n) (hFp n) (hFi n)
  refine ⟨fun n => ⟨hFi n, (hmoment n).1⟩, fun n => (hmoment n).2.1, c / 2, C * B, by positivity, by positivity, ?_⟩
  have hlim : Tendsto L atTop atTop := by
    dsimp [L]
    exact Filter.tendsto_atTop_add_const_right _ 1
      (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  filter_upwards [htail, hlim.eventually (eventually_ge_atTop (1 : ℝ)),
    hlim.eventually (eventually_ge_atTop (2 * C * (1 + |t + Δ|) / c))] with n hn hL hlarge
  change IntegrableOn (F n) (E n) ∧ (∫ u in E n, F n u) ≤ B * Real.exp (-c * L n ^ 2) at hn
  -- The quadratic tail absorbs the linear duration exponent.
  have hLbound : C * (t - a n) ≤ (c / 2) * L n ^ 2 := by
    have hlin : t - a n ≤ (1 + |t + Δ|) * L n := by
      dsimp [a, d]
      have habs := le_abs_self (t + Δ)
      nlinarith [abs_nonneg (t + Δ)]
    have hmul := mul_le_mul_of_nonneg_left hlin hC.le
    have hlarge' := (div_le_iff₀ hc).mp hlarge
    have hmul' := mul_le_mul_of_nonneg_right hlarge' (show 0 ≤ L n by linarith)
    nlinarith
  have hnorm : ((n : ℝ) + 1) ^ 2 ≤ L n ^ 2 := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    dsimp [L]
    nlinarith
  calc
    _ ≤ C * Real.exp (C * (t - a n)) * (∫ u in E n, F n u) := (hmoment n).2.2
    _ ≤ C * Real.exp (C * (t - a n)) * (B * Real.exp (-c * L n ^ 2)) := by
      exact mul_le_mul_of_nonneg_left hn.2 (by positivity)
    _ = (C * B) * Real.exp (C * (t - a n) - c * L n ^ 2) := by
      rw [show -c * L n ^ 2 = -(c * L n ^ 2) by ring, Real.exp_neg, Real.exp_sub]; ring
    _ ≤ (C * B) * Real.exp (-(c / 2) * ((n : ℝ) + 1) ^ 2) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      nlinarith
/-- The summable Markov and Borel–Cantelli step of `runs/KM-PROVE-BUSEMANN-SHIFT-ASSEMBLY/source-time-plan.md`, using `normalized_green_fixed_gap_exterior_moment`. -/
theorem normalized_green_fixed_gap_exterior_eventually_le
    (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (Δ b t y ℓ p h : ℝ) (N : ℕ) (hΔ : 0 < Δ) (hℓp : ℓ < p) (hph : p < h)
    (ht : -((N : ℝ) + 1) < t) :
    let L : ℕ → ℝ := fun n => (n : ℝ) + (N : ℝ) + 1
    let d : ℕ → ℝ := fun n => -L n
    let a : ℕ → ℝ := fun n => d n - Δ
    let v : ℕ → ℝ := fun n => p * L n + b
    let E : ℕ → Set ℝ := fun n => (Set.Ioo (ℓ * L n) (h * L n))ᶜ
    let had : ∀ n, a n < d n := fun n => by dsimp [a]; linarith
    let hdt : ∀ n, d n < t := fun n => by
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      dsimp [d, L]; linarith only [ht, hn]
    let F : ℕ → ℝ → ℝ := fun n u => GreensCDRP.heat Δ (u - v n) *
      GreensCDRP.heat (t - d n) (y - u) / GreensCDRP.heat (t - a n) (y - v n)
    let X : ℕ → Ω → ℝ := fun n ω => ∫ u in E n, F n u *
      (Z ω (⟨(a n, v n, d n, u), (had n).le⟩, 1) *
       Z ω (⟨(d n, u, t, y), (hdt n).le⟩, 1))
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ ω ∂P,
      (∀ n, IntegrableOn (fun u => F n u *
        (Z ω (⟨(a n, v n, d n, u), (had n).le⟩, 1) *
         Z ω (⟨(d n, u, t, y), (hdt n).le⟩, 1))) (E n)) ∧
      ∀ᶠ n in atTop, X n ω ≤ Real.exp (-c * ((n : ℝ) + 1) ^ 2) := by
  intro L d a v E had hdt F X
  obtain ⟨hjoint, hi, c, A, hc, hA, hbound⟩ :=
    normalized_green_fixed_gap_exterior_moment Ω P W hW Z hZ Δ b t y ℓ p h N hΔ hℓp hph ht
  have hp : ∀ᵐ ω ∂P, ∀ n, 0 ≤ X n ω := by
    filter_upwards [GreensCDRP.isRnField_ae_positive Ω P W hW Z hZ] with ω hω
    intro n
    apply integral_nonneg
    intro u
    have hf : 0 ≤ F n u := by
      dsimp [F]
      exact div_nonneg (mul_nonneg (GreensCDRP.HeatKernel.heat_pos hΔ _).le
        (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr (hdt n)) _).le)
        (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr ((had n).trans (hdt n))) _).le
    exact mul_nonneg hf (mul_nonneg (hω _ _ _ _ _ _).le (hω _ _ _ _ _ _).le)
  refine ⟨c / 2, by positivity, ?_⟩
  have hslice : ∀ᵐ ω ∂P, ∀ n, IntegrableOn (fun u => F n u *
      (Z ω (⟨(a n, v n, d n, u), (had n).le⟩, 1) *
       Z ω (⟨(d n, u, t, y), (hdt n).le⟩, 1))) (E n) := by
    rw [ae_all_iff]
    exact fun n => (hjoint n).2.prod_right_ae
  filter_upwards [hslice, ae_eventually_le_of_quadratic_expectation P X hi hp A c hA hc hbound] with ω hi he
  exact ⟨hi, he⟩
/-- The fixed-gap Green bridge exterior concentration in `runs/KM-PROVE-BUSEMANN-SHIFT-ASSEMBLY/source-time-plan.md`, using `green_bridge_integrable_pos_ae`, `normalized_green_fixed_gap_exterior_eventually_le`, and `normalized_green_moving_inverse_eventually_le`. -/
theorem green_fixed_gap_bridge_outside_tendsto_zero_ae
    (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (Δ b t y ℓ p h : ℝ) (N : ℕ) (hΔ : 0 < Δ) (hℓp : ℓ < p) (hph : p < h)
    (ht : -((N : ℝ) + 1) < t) :
    let L : ℕ → ℝ := fun n => (n : ℝ) + (N : ℝ) + 1
    let d : ℕ → ℝ := fun n => -L n
    let a : ℕ → ℝ := fun n => d n - Δ
    let v : ℕ → ℝ := fun n => p * L n + b
    let E : ℕ → Set ℝ := fun n => (Set.Ioo (ℓ * L n) (h * L n))ᶜ
    let had : ∀ n, a n < d n := fun n => by dsimp [a]; linarith
    let hdt : ∀ n, d n < t := fun n => by
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      dsimp [d, L]; linarith only [ht, hn]
    ∀ᵐ ω ∂P,
      (∀ n, Integrable (fun u => AppendixC.green (Z ω) (d n) u t y (hdt n) *
        AppendixC.green (Z ω) (a n) (v n) (d n) u (had n))) ∧
      (∀ n, 0 < AppendixC.green (Z ω) (a n) (v n) t y ((had n).trans (hdt n))) ∧
      Tendsto (fun n => (∫ u in E n, AppendixC.green (Z ω) (d n) u t y (hdt n) *
        AppendixC.green (Z ω) (a n) (v n) (d n) u (had n)) /
        AppendixC.green (Z ω) (a n) (v n) t y ((had n).trans (hdt n))) atTop (nhds 0) := by
  intro L d a v E had hdt
  let F : ℕ → ℝ → ℝ := fun n u => GreensCDRP.heat Δ (u - v n) *
    GreensCDRP.heat (t - d n) (y - u) / GreensCDRP.heat (t - a n) (y - v n)
  let X : ℕ → Ω → ℝ := fun n ω => ∫ u in E n, F n u *
    (Z ω (⟨(a n, v n, d n, u), (had n).le⟩, 1) *
     Z ω (⟨(d n, u, t, y), (hdt n).le⟩, 1))
  -- The weighted expectation and Borel–Cantelli yield quadratic exterior decay.
  obtain ⟨c, hc, htail⟩ := normalized_green_fixed_gap_exterior_eventually_le
    Ω P W hW Z hZ Δ b t y ℓ p h N hΔ hℓp hph ht
  let D : ℝ := |t| + (N : ℝ) + Δ + 2
  have hD : 0 < D := by dsimp [D]; positivity
  have hdur (n : ℕ) : t - a n ≤ D * ((n : ℝ) + 1) := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have ht' := le_abs_self t
    dsimp [D, a, d, L]
    nlinarith [mul_nonneg hN hn, mul_nonneg hΔ.le hn, mul_nonneg (abs_nonneg t) hn]
  -- The denominator's normalized factor has a smaller quadratic inverse bound.
  have hinv := normalized_green_moving_inverse_eventually_le Ω P W hW Z hZ
    a v (fun _ => t) (fun _ => y) (fun n => (had n).trans (hdt n)) D (c / 2)
    hD (by positivity) hdur
  have hck := green_bridge_integrable_pos_ae Ω P W hW Z hZ
  have hpos := GreensCDRP.isRnField_ae_positive Ω P W hW Z hZ
  -- The exponential upper bound tends to zero.
  have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hsq : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hnat
  have hexp : Tendsto (fun n : ℕ => Real.exp (-(c / 2) * ((n : ℝ) + 1) ^ 2))
      atTop (nhds 0) := by
    have hb : Tendsto (fun n : ℕ => -(c / 2) * ((n : ℝ) + 1) ^ 2) atTop atBot :=
      hsq.const_mul_atTop_of_neg (show -(c / 2) < 0 by linarith)
    exact Real.tendsto_exp_atBot.comp hb
  filter_upwards [htail, hinv, hck, hpos] with ω htailω hinvω hckω hpω
  refine ⟨fun n => (hckω _ _ _ _ _ (had n) (hdt n)).1,
    fun n => (hckω _ _ _ _ _ (had n) (hdt n)).2, ?_⟩
  have hXpos (n : ℕ) : 0 ≤ X n ω := by
    apply integral_nonneg
    intro u
    have hFpos : 0 ≤ F n u := by
      dsimp [F]
      exact div_nonneg (mul_nonneg (GreensCDRP.HeatKernel.heat_pos hΔ _).le
        (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr (hdt n)) _).le)
        (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr ((had n).trans (hdt n))) _).le
    exact mul_nonneg hFpos (mul_nonneg (hpω _ _ _ _ _ _).le (hpω _ _ _ _ _ _).le)
  have hid (n : ℕ) :
      (∫ u in E n, AppendixC.green (Z ω) (d n) u t y (hdt n) *
        AppendixC.green (Z ω) (a n) (v n) (d n) u (had n)) /
        AppendixC.green (Z ω) (a n) (v n) t y ((had n).trans (hdt n)) =
      X n ω * (Z ω (⟨(a n, v n, t, y), ((had n).trans (hdt n)).le⟩, 1))⁻¹ := by
    have hheat : 0 < GreensCDRP.heat (t - a n) (y - v n) :=
      GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr ((had n).trans (hdt n))) _
    have hgap : d n - a n = Δ := by dsimp [a]; ring
    have heq : (∫ u in E n, AppendixC.green (Z ω) (d n) u t y (hdt n) *
        AppendixC.green (Z ω) (a n) (v n) (d n) u (had n)) =
        X n ω * GreensCDRP.heat (t - a n) (y - v n) := by
      dsimp [X]
      rw [← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with u
      dsimp [F, AppendixC.green, GreensCDRP.greenFunction, GreensCDRP.normalizedGreen]
      rw [hgap]
      field_simp
    rw [heq]
    dsimp [AppendixC.green, GreensCDRP.greenFunction, GreensCDRP.normalizedGreen]
    field_simp
  apply squeeze_zero_norm' ?_ hexp
  filter_upwards [htailω.2, hinvω] with n hn hi
  rw [hid, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hXpos n) (inv_nonneg.mpr (hpω _ _ _ _ _ _).le))]
  calc
    _ ≤ Real.exp (-c * ((n : ℝ) + 1) ^ 2) *
        Real.exp ((c / 2) * ((n : ℝ) + 1) ^ 2) :=
      mul_le_mul hn hi (inv_nonneg.mpr (hpω _ _ _ _ _ _).le) (Real.exp_pos _).le
    _ = Real.exp (-(c / 2) * ((n : ℝ) + 1) ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
end KPZErgodicity

end
