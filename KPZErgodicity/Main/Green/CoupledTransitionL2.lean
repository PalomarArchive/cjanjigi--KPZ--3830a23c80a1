module

public import ErgodicTheory.MarkovSemigroup
public import Mathlib.MeasureTheory.Integral.Prod

/-! Shared-driver estimates for the stationary L² operator. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace ErgodicTheory

private theorem pair_square {X : Type*} [MeasurableSpace X]
    (P : ProbabilityMeasure X) (H : X → ℝ) (hH : MemLp H 2 (P : Measure X))
    (hzero : ∫ x, H x ∂(P : Measure X) = 0) :
    Integrable (fun z : X × X => (H z.1 - H z.2) ^ 2)
      ((P : Measure X).prod (P : Measure X)) ∧
    (∫ z : X × X, (H z.1 - H z.2) ^ 2
      ∂((P : Measure X).prod (P : Measure X))) =
      2 * ∫ x, H x ^ 2 ∂(P : Measure X) := by
  -- Expand the square under the independent input law.
  have h1 := hH.integrable_sq.comp_fst (ν := (P : Measure X))
  have h2 := hH.integrable_sq.comp_snd (μ := (P : Measure X))
  have hc := (hH.integrable (by norm_num)).mul_prod (hH.integrable (by norm_num))
  have he : (fun z : X × X => (H z.1 - H z.2) ^ 2) =
      (fun z => H z.1 ^ 2 + H z.2 ^ 2 - 2 * (H z.1 * H z.2)) := by
    funext z
    ring
  rw [he]
  refine ⟨(h1.add h2).sub (hc.const_mul 2), ?_⟩
  -- The cross term vanishes because the common mean is zero.
  have hs := integral_sub (h1.add h2) (hc.const_mul 2)
  simp only [Pi.add_apply] at hs
  rw [hs, integral_add h1 h2,
    integral_const_mul, integral_prod_mul, hzero, integral_fun_fst (fun x => H x ^ 2), integral_fun_snd (fun x => H x ^ 2)]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, mul_zero, sub_zero]
  ring

/-- Bounded measurable tests are square integrable after centering. This supplies
representatives for `IsStationaryMarkovSemigroup.operator_coe`. -/
theorem memLp_centered_bounded {X : Type*} [MeasurableSpace X]
    (P : ProbabilityMeasure X) {f : X → ℝ} (hf : Measurable f)
    {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) :
    MemLp (fun x => f x - ∫ y, f y ∂(P : Measure X)) 2 (P : Measure X) := by
  -- Finite-measure domination gives L² membership before subtracting the mean.
  exact (MemLp.of_bound hf.aestronglyMeasurable B (ae_of_all _ hB)).sub (memLp_const _)

/-- Shared-driver square estimate for a bounded test. The kernel representation
is used through `IsStationaryMarkovSemigroup.operator_coe`; invariance uses
`IsStationaryMarkovSemigroup.integral_integral`. -/
theorem IsStationaryMarkovSemigroup.coupled_transition_sq
    {X Ω : Type*} [MeasurableSpace X] [TopologicalSpace X] [MeasurableSpace Ω]
    {P : ProbabilityMeasure X} {K : ℝ≥0 → Kernel X X}
    (hK : IsStationaryMarkovSemigroup P K) (Q : ProbabilityMeasure Ω)
    (A : ℝ≥0 → Ω × X → X) (hA : ∀ t, Measurable (A t))
    (hmap : ∀ t x, K t x = Measure.map (fun ω => A t (ω, x)) (Q : Measure Ω))
    {f : X → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B)
    (t : ℝ≥0) :
    Integrable (fun z : Ω × (X × X) =>
      (f (A t (z.1, z.2.1)) - f (A t (z.1, z.2.2))) ^ 2)
      ((Q : Measure Ω).prod ((P : Measure X).prod (P : Measure X))) ∧
    2 * ‖hK.operator t ((memLp_centered_bounded P hf hB).toLp
      (fun x => f x - ∫ y, f y ∂(P : Measure X)))‖ ^ 2 ≤
      ∫ z : Ω × (X × X),
        (f (A t (z.1, z.2.1)) - f (A t (z.1, z.2.2))) ^ 2
        ∂((Q : Measure Ω).prod ((P : Measure X).prod (P : Measure X))) := by
  let g : X → ℝ := fun x => f x - ∫ y, f y ∂(P : Measure X)
  have hg : MemLp g 2 (P : Measure X) := memLp_centered_bounded P hf hB
  have hgm : Measurable g := hf.sub measurable_const
  have hgb : ∀ x, ‖g x‖ ≤ B + |∫ y, f y ∂(P : Measure X)| := by
    intro x
    simpa only [Real.norm_eq_abs] using
      (norm_sub_le (f x) _).trans (add_le_add (hB x) (le_refl ‖∫ y, f y ∂(P : Measure X)‖))
  let H : X → ℝ := fun x => ∫ y, g y ∂K t x
  have hH : MemLp H 2 (P : Measure X) := (hK.memLp_integral t hg).2
  -- Invariance preserves the centered mean.
  have hi : Integrable f (P : Measure X) :=
    (MemLp.of_bound hf.aestronglyMeasurable B (ae_of_all _ hB) : MemLp f 2 _).integrable
      (by norm_num)
  have hzero : ∫ x, H x ∂(P : Measure X) = 0 := by
    rw [(hK.integral_integral t (hg.integrable (by norm_num))).2.2]
    dsimp only [g]
    rw [integral_sub hi (integrable_const _)]
    simp
  have hp := pair_square P H hH hzero
  -- Dominate the literal shared-driver difference on the triple product.
  let D : Ω × (X × X) → ℝ := fun z =>
    f (A t (z.1, z.2.1)) - f (A t (z.1, z.2.2))
  have hDm : Measurable D := by
    exact (hf.comp ((hA t).comp (measurable_fst.prodMk measurable_snd.fst))).sub
      (hf.comp ((hA t).comp (measurable_fst.prodMk measurable_snd.snd)))
  have hDb : ∀ z, ‖D z‖ ≤ 2 * B := by
    intro z
    exact (norm_sub_le _ _).trans (by
      have hb := add_le_add (hB (A t (z.1, z.2.1))) (hB (A t (z.1, z.2.2)))
      linarith only [hb])
  have hD : MemLp D 2
      ((Q : Measure Ω).prod ((P : Measure X).prod (P : Measure X))) :=
    MemLp.of_bound hDm.aestronglyMeasurable (2 * B) (ae_of_all _ hDb)
  refine ⟨hD.integrable_sq, ?_⟩
  -- The driver mean is the difference of the two conditional means.
  have hmean : ∀ z : X × X, (∫ ω, D (ω, z) ∂(Q : Measure Ω)) = H z.1 - H z.2 := by
    intro z
    have hcomp : ∀ x, Measurable (fun ω => A t (ω, x)) := fun x =>
      (hA t).comp (measurable_id.prodMk measurable_const)
    have hgi : ∀ x, Integrable (fun ω => g (A t (ω, x))) (Q : Measure Ω) := fun x =>
      (MemLp.of_bound (hgm.comp (hcomp x)).aestronglyMeasurable
        (B + |∫ y, f y ∂(P : Measure X)|) (ae_of_all _ fun ω => hgb _) :
        MemLp _ 2 _).integrable (by norm_num)
    have he : ∀ x, H x = ∫ ω, g (A t (ω, x)) ∂(Q : Measure Ω) := by
      intro x
      dsimp only [H]
      rw [hmap t x]
      exact integral_map (hcomp x).aemeasurable hgm.aestronglyMeasurable
    rw [he, he, ← integral_sub (hgi z.1) (hgi z.2)]
    apply integral_congr_ae
    exact ae_of_all _ fun ω => by dsimp only [D, g]; ring
  -- Nonnegative variance gives Jensen's square inequality in each driver fiber.
  have hj : ∀ z : X × X, (H z.1 - H z.2) ^ 2 ≤
      ∫ ω, D (ω, z) ^ 2 ∂(Q : Measure Ω) := by
    intro z
    have hd : MemLp (fun ω => D (ω, z)) 2 (Q : Measure Ω) :=
      MemLp.of_bound (hDm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (2 * B) (ae_of_all _ fun ω => hDb _)
    have hv := variance_nonneg (fun ω => D (ω, z)) (Q : Measure Ω)
    rw [variance_eq_sub hd, hmean z] at hv
    exact sub_nonneg.mp hv
  have hle := integral_mono_ae hp.1 hD.integrable_sq.integral_prod_right (ae_of_all _ hj)
  rw [hp.2, ← integral_prod_symm (fun z => D z ^ 2) hD.integrable_sq] at hle
  -- Identify the conditional-mean square integral with the L² operator norm.
  have hn : ‖hK.operator t (hg.toLp g)‖ ^ 2 = ∫ x, H x ^ 2 ∂(P : Measure X) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hK.operator_coe t hg).2] with x hx
    simp only [hx, inner_self_eq_norm_sq_to_K, Real.norm_eq_abs, sq_abs,
      RCLike.ofReal_real_eq_id, id_eq, H]
  rw [← hn] at hle
  exact hle

/-- Orbit norms decrease with time, by the accepted interfaces
`IsStationaryMarkovSemigroup.operator_add` and
`IsStationaryMarkovSemigroup.operator_norm`. -/
theorem IsStationaryMarkovSemigroup.operator_norm_antitone
    {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    {P : ProbabilityMeasure X} {K : ℝ≥0 → Kernel X X}
    (hK : IsStationaryMarkovSemigroup P K) (v : Lp ℝ 2 (P : Measure X)) :
    Antitone (fun t => ‖hK.operator t v‖) := by
  -- Factor the later operator through the earlier one and use contraction.
  intro s t hst
  have he : t = s + (t - s) := (add_tsub_cancel_of_le hst).symm
  change ‖hK.operator t v‖ ≤ ‖hK.operator s v‖
  rw [he, hK.operator_add]
  change ‖hK.operator (t - s) (hK.operator s v)‖ ≤ ‖hK.operator s v‖
  calc
    ‖hK.operator (t - s) (hK.operator s v)‖ ≤
        ‖hK.operator (t - s)‖ * ‖hK.operator s v‖ :=
      (hK.operator (t - s)).le_opNorm _
    _ ≤ 1 * ‖hK.operator s v‖ :=
      mul_le_mul_of_nonneg_right (hK.operator_norm _) (norm_nonneg _)
    _ = ‖hK.operator s v‖ := one_mul _

/-- Shared-driver L¹ coupling along cofinal times implies full-time L² decay.
This combines `IsStationaryMarkovSemigroup.coupled_transition_sq` with
`IsStationaryMarkovSemigroup.operator_norm_antitone`, which follows from
`IsStationaryMarkovSemigroup.operator_add` and `IsStationaryMarkovSemigroup.operator_norm`. -/
theorem IsStationaryMarkovSemigroup.coupled_transition_tendsto
    {X Ω : Type*} [MeasurableSpace X] [TopologicalSpace X] [MeasurableSpace Ω]
    {P : ProbabilityMeasure X} {K : ℝ≥0 → Kernel X X}
    (hK : IsStationaryMarkovSemigroup P K) (Q : ProbabilityMeasure Ω)
    (A : ℝ≥0 → Ω × X → X) (hA : ∀ t, Measurable (A t))
    (hmap : ∀ t x, K t x = Measure.map (fun ω => A t (ω, x)) (Q : Measure Ω))
    {f : X → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B)
    (r : ℕ → ℝ≥0) (hr : Tendsto r atTop atTop)
    (hc : Tendsto (fun n => ∫ z : Ω × (X × X),
      |f (A (r n) (z.1, z.2.1)) - f (A (r n) (z.1, z.2.2))|
      ∂((Q : Measure Ω).prod ((P : Measure X).prod (P : Measure X)))) atTop (𝓝 0)) :
    (∀ t, Integrable (fun z : Ω × (X × X) =>
      |f (A t (z.1, z.2.1)) - f (A t (z.1, z.2.2))|)
      ((Q : Measure Ω).prod ((P : Measure X).prod (P : Measure X)))) ∧
    Tendsto (fun t => ‖hK.operator t ((memLp_centered_bounded P hf hB).toLp
      (fun x => f x - ∫ y, f y ∂(P : Measure X)))‖) atTop (𝓝 0) := by
  let v := (memLp_centered_bounded P hf hB).toLp
    (fun x => f x - ∫ y, f y ∂(P : Measure X))
  let D : ℝ≥0 → Ω × (X × X) → ℝ := fun t z =>
    f (A t (z.1, z.2.1)) - f (A t (z.1, z.2.2))
  -- Boundedness supplies both absolute integrability and the square-to-L¹ bound.
  have hDb : ∀ t z, ‖D t z‖ ≤ 2 * B := by
    intro t z
    exact (norm_sub_le _ _).trans (by
      have hb := add_le_add (hB (A t (z.1, z.2.1))) (hB (A t (z.1, z.2.2)))
      linarith only [hb])
  have hD : ∀ t, MemLp (D t) 2
      ((Q : Measure Ω).prod ((P : Measure X).prod (P : Measure X))) := by
    intro t
    have hm : Measurable (D t) :=
      (hf.comp ((hA t).comp (measurable_fst.prodMk measurable_snd.fst))).sub
        (hf.comp ((hA t).comp (measurable_fst.prodMk measurable_snd.snd)))
    exact MemLp.of_bound hm.aestronglyMeasurable (2 * B) (ae_of_all _ (hDb t))
  have hi : ∀ t, Integrable (fun z => |D t z|)
      ((Q : Measure Ω).prod ((P : Measure X).prod (P : Measure X))) :=
    fun t => ((hD t).integrable (by norm_num)).abs
  refine ⟨hi, ?_⟩
  have hbound : ∀ t, ‖hK.operator t v‖ ^ 2 ≤
      B * ∫ z, |D t z| ∂((Q : Measure Ω).prod ((P : Measure X).prod (P : Measure X))) := by
    intro t
    have hs := hK.coupled_transition_sq Q A hA hmap hf hB t
    have hab : ∀ z, D t z ^ 2 ≤ (2 * B) * |D t z| := by
      intro z
      calc
        D t z ^ 2 = |D t z| * |D t z| := by rw [← sq_abs]; ring
        _ ≤ (2 * B) * |D t z| :=
          mul_le_mul_of_nonneg_right (hDb t z) (abs_nonneg _)
    have hl := integral_mono_ae hs.1 ((hi t).const_mul (2 * B)) (ae_of_all _ hab)
    rw [integral_const_mul] at hl
    have hquant : 2 * ‖hK.operator t v‖ ^ 2 ≤ _ := hs.2
    linarith only [hquant, hl]
  -- The coupling limit first yields decay along the deterministic sequence.
  have hsq : Tendsto (fun n => ‖hK.operator (r n) v‖ ^ 2) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => sq_nonneg _) (fun n => hbound (r n))
    simpa only [mul_zero] using hc.const_mul B
  have hn : Tendsto (fun n => ‖hK.operator (r n) v‖) atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hsq.sqrt
  -- Choose a positive cofinal sample with small norm; contraction controls every later time.
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he := (Metric.tendsto_nhds.mp hn) ε hε
  obtain ⟨n, hnsmall, hnpos⟩ := (he.and (hr.eventually (eventually_ge_atTop 1))).exists
  filter_upwards [eventually_ge_atTop (max (r n) 1)] with t ht
  have hnt : r n ≤ t := by
    rwa [max_eq_left hnpos] at ht
  have hsmall : ‖hK.operator (r n) v‖ < ε := by
    simpa only [Real.dist_eq, sub_zero, abs_norm] using hnsmall
  have hle := hK.operator_norm_antitone v hnt
  simpa only [Real.dist_eq, sub_zero, abs_norm] using hle.trans_lt hsmall

end ErgodicTheory
