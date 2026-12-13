module

public import PathLaws.Brownian.TwoSided
public import GaussianAnalysis.WhiteNoise.Defs
public import GaussianAnalysis.Isonormal.BrownianIntervals
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open MeasureTheory ProbabilityTheory GaussianAnalysis Filter Set
open scoped ENNReal Topology

namespace PathLaws.RowWhiteNoise

private noncomputable abbrev rowMeasure (R : Type*) [MeasurableSpace R] :=
  (Measure.count : Measure R).prod (volume : Measure ℝ)

private noncomputable abbrev Line := Lp ℝ 2 (volume : Measure ℝ)

variable {R : Type*} [MeasurableSpace R] [MeasurableSingletonClass R] [Countable R] [DecidableEq R]

omit [MeasurableSingletonClass R] [Countable R] [DecidableEq R] in
private theorem measure_eq_sum :
    rowMeasure R = Measure.sum (fun r : R => Measure.map (Prod.mk r) volume) := by
  unfold rowMeasure Measure.count
  rw [Measure.prod_sum_left]
  simp only [Measure.dirac_prod]

omit [MeasurableSingletonClass R] [DecidableEq R] in
private theorem ae_rows {p : R × ℝ → Prop} (hp : MeasurableSet {z | p z}) :
    (∀ᵐ z ∂rowMeasure R, p z) ↔ ∀ r : R, ∀ᵐ t ∂volume, p (r, t) := by
  rw [measure_eq_sum, Measure.ae_sum_iff]
  exact forall_congr' fun r => ae_map_iff measurable_prodMk_left.aemeasurable hp

omit [Countable R] in
private theorem lift_memLp (r : R) (f : Line) :
    MemLp (fun z : R × ℝ => if z.1 = r then f z.2 else 0) 2 (rowMeasure R) := by
  classical
  let g := fun z : R × ℝ => if z.1 = r then f z.2 else 0
  have hm : Measurable g :=
    Measurable.ite (measurable_fst (measurableSet_singleton r))
      ((Lp.stronglyMeasurable f).measurable.comp measurable_snd) measurable_const
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  apply (integrable_prod_iff (hm.pow_const 2).aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ fun s => ?_, ?_⟩
  · by_cases h : s = r
    · simpa only [g, h, ite_true] using (Lp.memLp f).integrable_sq
    · simp only [g, h, ite_false, zero_pow (by decide : 2 ≠ 0)]
      exact integrable_zero ℝ ℝ volume
  · have he : (fun s : R => ∫ t : ℝ, ‖g (s, t) ^ 2‖) =
        ({r} : Set R).indicator (fun _ => ∫ t : ℝ, ‖f t ^ 2‖) := by
      funext s
      by_cases h : s = r <;>
        simp only [g, mem_singleton_iff, h, indicator_apply, ite_true, ite_false,
          zero_pow (by decide : 2 ≠ 0), norm_zero, integral_zero]
    rw [he]
    exact (integrable_indicator_iff (measurableSet_singleton r)).mpr
      (integrableOn_const (by simp))

private noncomputable def liftRow (r : R) : Line →ₗ[ℝ] Lp ℝ 2 (rowMeasure R) := by
  classical
  refine ⟨⟨fun f => (lift_memLp r f).toLp _, ?_⟩, ?_⟩
  · intro f g
    apply Lp.ext
    filter_upwards [(lift_memLp r (f + g)).coeFn_toLp, (lift_memLp r f).coeFn_toLp,
      (lift_memLp r g).coeFn_toLp,
      Lp.coeFn_add ((lift_memLp r f).toLp _) ((lift_memLp r g).toLp _),
      (ae_rows (measurableSet_eq_fun
        ((Lp.stronglyMeasurable (f + g)).measurable.comp measurable_snd)
        (((Lp.stronglyMeasurable f).measurable.add (Lp.stronglyMeasurable g).measurable).comp
          measurable_snd))).mpr (fun _ => Lp.coeFn_add f g)]
      with z hz hf hg ha hadd
    rw [hz, ha, Pi.add_apply, hf, hg]
    by_cases h : z.1 = r
    · simpa only [h, ite_true, Function.comp_apply, Pi.add_apply] using hadd
    · simp only [h, ite_false, zero_add]
  · intro c f
    apply Lp.ext
    filter_upwards [(lift_memLp r (c • f)).coeFn_toLp, (lift_memLp r f).coeFn_toLp,
      Lp.coeFn_smul c ((lift_memLp r f).toLp _),
      (ae_rows (measurableSet_eq_fun
        ((Lp.stronglyMeasurable (c • f)).measurable.comp measurable_snd)
        ((measurable_const.smul (Lp.stronglyMeasurable f).measurable).comp
          measurable_snd))).mpr (fun _ => Lp.coeFn_smul c f)]
      with z hz hf hs hsmul
    rw [hz, RingHom.id_apply, hs, Pi.smul_apply, hf]
    by_cases h : z.1 = r
    · change (c • f : Line) z.2 = c • f z.2 at hsmul
      simpa only [h, ite_true] using hsmul
    · simp only [h, ite_false, smul_zero]

omit [MeasurableSingletonClass R] [Countable R] [DecidableEq R] in
private theorem slice_memLp (F : Lp ℝ 2 (rowMeasure R)) (r : R) :
    MemLp (fun t : ℝ => F (r, t)) 2 volume := by
  have h_le := Measure.le_sum (fun s : R => Measure.map (Prod.mk s) (volume : Measure ℝ)) r
  rw [← measure_eq_sum] at h_le
  exact ((Lp.memLp F).mono_measure h_le).comp_of_map measurable_prodMk_left.aemeasurable

private theorem inner_liftRow (r : R) (f : Line) (F : Lp ℝ 2 (rowMeasure R)) :
    inner ℝ (liftRow r f) F = inner ℝ f ((slice_memLp F r).toLp _) := by
  classical
  rw [L2.inner_def, L2.inner_def]
  let g : R × ℝ → ℝ := fun z => F z * (if z.1 = r then f z.2 else 0)
  have h_eq : (fun z => inner ℝ (liftRow r f z) (F z)) =ᵐ[rowMeasure R] g := by
    filter_upwards [(lift_memLp r f).coeFn_toLp] with z hz
    change inner ℝ (((lift_memLp r f).toLp _) z) (F z) = _
    rw [hz, Real.inner_apply]; exact mul_comm _ _
  have hg := (L2.integrable_inner (𝕜 := ℝ) (liftRow r f) F).congr h_eq
  rw [integral_congr_ae h_eq]
  have hsplit : ∫ z, g z ∂rowMeasure R =
      ∑' s : R, ∫ z, g z ∂Measure.map (Prod.mk s) volume := by
    rw [measure_eq_sum] at hg ⊢
    exact integral_sum_measure hg
  have hle (s : R) : Measure.map (Prod.mk s) (volume : Measure ℝ) ≤ rowMeasure R :=
    (measure_eq_sum (R := R)).symm ▸ Measure.le_sum (fun j : R => Measure.map (Prod.mk j) (volume : Measure ℝ)) s
  have hm (s : R) : Measurable (Prod.mk s : ℝ → R × ℝ) := measurable_prodMk_left
  rw [hsplit, tsum_eq_single r]
  · rw [integral_map (hm r).aemeasurable ((hg.mono_measure (hle r)).aestronglyMeasurable)]
    apply integral_congr_ae
    filter_upwards [(slice_memLp F r).coeFn_toLp] with t ht
    simp only [g, ite_true, Real.inner_apply, ht, mul_comm]
  · intro s hs
    rw [integral_map (hm s).aemeasurable ((hg.mono_measure (hle s)).aestronglyMeasurable)]
    simp only [g, hs, ite_false, mul_zero, integral_zero]

private theorem slice_liftRow (r s : R) (f : Line) :
    (slice_memLp (liftRow s f) r).toLp _ = if r = s then f else 0 := by
  classical
  have h := (lift_memLp s f).coeFn_toLp
  have h' : ∀ᵐ t ∂volume, liftRow s f (r, t) = if r = s then f t else 0 :=
    (ae_rows (measurableSet_eq_fun (Lp.stronglyMeasurable (liftRow s f)).measurable
      (Measurable.ite (measurable_fst (measurableSet_singleton s))
        ((Lp.stronglyMeasurable f).measurable.comp measurable_snd) measurable_const))).mp h r
  apply Lp.ext
  filter_upwards [(slice_memLp (liftRow s f) r).coeFn_toLp, h',
    Lp.coeFn_zero (E := ℝ) (p := 2) (μ := volume)] with t ht ht' hz
  rw [ht, ht']
  by_cases hrs : r = s <;> simp only [hrs, ite_true, ite_false, hz, Pi.zero_apply]

private theorem dense_liftRow :
    Dense (Submodule.span ℝ (Set.range (fun d : R × Line => liftRow d.1 d.2)) :
      Set (Lp ℝ 2 (rowMeasure R))) := by
  let S := Submodule.span ℝ (Set.range (fun d : R × Line => liftRow d.1 d.2))
  change Dense (S : Set (Lp ℝ 2 (rowMeasure R)))
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← S.orthogonal_orthogonal_eq_closure]
  suffices h : Sᗮ = ⊥ by rw [h, Submodule.bot_orthogonal_eq_top]
  apply (Submodule.eq_bot_iff _).mpr
  intro F hF
  have hz (r : R) : (slice_memLp F r).toLp _ = 0 := by
    let f := (slice_memLp F r).toLp _
    have h := (S.mem_orthogonal F).mp hF (liftRow r f)
      (Submodule.subset_span ⟨(r, f), rfl⟩)
    rw [inner_liftRow, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h
    exact h
  have hzero : ∀ᵐ z ∂rowMeasure R, F z = 0 := by
    apply (ae_rows (measurableSet_eq_fun (Lp.stronglyMeasurable F).measurable
      measurable_const)).mpr
    intro r
    have h := (slice_memLp F r).coeFn_toLp
    rw [hz r] at h
    exact h.symm.trans (Lp.coeFn_zero ℝ 2 volume)
  exact Lp.ext (Filter.EventuallyEq.trans hzero (Lp.coeFn_zero ℝ 2 (rowMeasure R)).symm)

omit [MeasurableSpace R] [MeasurableSingletonClass R] [Countable R] [DecidableEq R] in
private theorem independent_completed {Ω E F : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Ω) (Y : R → Ω → E) (Z : R → Ω → F)
    (hind : iIndepFun Y P)
    (hZ : ∀ r, Measurable[eventuallyMeasurableSpace
      (MeasurableSpace.comap (Y r) inferInstance) (ae P)] (Z r)) :
    iIndepFun Z P := by
  classical
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro s A hA
  have hev (r : s) : ∃ U : Set E, MeasurableSet U ∧
      (Z r ⁻¹' A r) =ᵐ[P] (Y r ⁻¹' U) := by
    obtain ⟨V, hV, he⟩ := hZ r (hA r r.property)
    obtain ⟨U, hU, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hV
    exact ⟨U, hU, he⟩
  choose U hU he using hev
  let V (r : R) := if hr : r ∈ s then U ⟨r, hr⟩ else univ
  have hV (r : R) (hr : r ∈ s) : V r = U ⟨r, hr⟩ := dite_eq_left hr
  have hsets : (⋂ r ∈ s, Z r ⁻¹' A r) =ᵐ[P] (⋂ r ∈ s, Y r ⁻¹' V r) := by
    filter_upwards [ae_all_iff.mpr he] with ω hω
    simp only [mem_iInter]
    apply propext
    exact ⟨fun h r hr => hV r hr ▸ (hω ⟨r, hr⟩).mp (h r hr),
      fun h r hr => (hω ⟨r, hr⟩).mpr (hV r hr ▸ h r hr)⟩
  rw [measure_congr hsets, hind.measure_inter_preimage_eq_mul s
    (fun r hr => (hV r hr).symm ▸ hU ⟨r, hr⟩)]
  exact Finset.prod_congr rfl fun r hr => by rw [hV r hr, measure_congr (he ⟨r, hr⟩)]

omit [DecidableEq R] in
/-- Independent two-sided Brownian rows determine a single white noise on counting
measure times Lebesgue measure on the given probability space, with the row
increment normalization of H, OCYchaos. -/
theorem exists_row_whiteNoise {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : R → Ω → C(ℝ, ℝ)) (hB : ∀ r, IsTwoSidedBrownianReal (B r) P)
    (hind : iIndepFun B P) :
    ∃ W : Lp ℝ 2 ((Measure.count : Measure R).prod volume) → Ω → ℝ,
      IsWhiteNoise ((Measure.count : Measure R).prod volume) P W ∧
      ∀ (r : R) (a b : ℝ), a ≤ b →
        W (indicatorConstLp 2
          ((measurableSet_singleton r).prod (measurableSet_Ioc (a := a) (b := b)))
          (by simp [Measure.prod_prod]) (1 : ℝ)) =ᵐ[P] fun ω => B r ω b - B r ω a := by
  classical
  -- Extend the increment map on each line, preserving its own sigma algebra.
  choose T hinc _ hT hm using fun r =>
    (exists_brownian_interval_linearIsometry_provider P (B r)
      (hB r).1 (hB r).2.1 (hB r).2.2).exists
  have hind' (f : R → Line) : iIndepFun (fun r => (T r (f r) : Ω → ℝ)) P :=
    independent_completed P B _ hind fun r => (measurable_pi_apply (f r)).comp (hm r)
  -- The input and output row embeddings have the same inner products.
  have hinner (d e : R × Line) :
      inner ℝ (T d.1 d.2) (T e.1 e.2) = inner ℝ (liftRow d.1 d.2) (liftRow e.1 e.2) := by
    obtain ⟨r, f⟩ := d
    obtain ⟨s, g⟩ := e
    change inner ℝ (T r f) (T s g) = inner ℝ (liftRow r f) (liftRow s g)
    rw [inner_liftRow, slice_liftRow]
    by_cases h : r = s
    · subst s
      rw [ite_eq_left rfl, (T r).inner_map_map]
    · rw [ite_eq_right h, inner_zero_right, L2.inner_def]
      let v (j : R) := if j = r then f else g
      have hh := (hind' v).indepFun (Ne.symm h)
      simp only [v, ite_eq_left rfl, ite_eq_right (Ne.symm h)] at hh
      simp only [Real.inner_apply]
      rw [hh.symm.integral_fun_mul_eq_mul_integral
        ((hT r).1 f).aestronglyMeasurable ((hT s).1 g).aestronglyMeasurable,
        (hT r).2.2.1 f |>.2, zero_mul]
  obtain ⟨U, hU⟩ := exists_linearIsometry_of_inner_dense_span
    (fun d : R × Line => liftRow d.1 d.2) (fun d : R × Line => T d.1 d.2)
    dense_liftRow hinner
  let L : (R →₀ Line) →ₗ[ℝ] Lp ℝ 2 (rowMeasure R) := Finsupp.lsum ℝ liftRow
  have hL : DenseRange L := by
    apply dense_liftRow.mono
    change _ ⊆ (LinearMap.range L : Set (Lp ℝ 2 (rowMeasure R)))
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨r, f⟩, rfl⟩
    exact ⟨Finsupp.single r f, Finsupp.lsum_single ℝ liftRow r f⟩
  have hfinite (f : R →₀ Line) :
      HasGaussianLaw (U (L f) : Ω → ℝ) P ∧
      (Integrable (U (L f) : Ω → ℝ) P ∧ ∫ ω, U (L f) ω ∂P = 0) := by
    have heq : U (L f) = ∑ r ∈ f.support, T r (f r) := by
      simp only [L, Finsupp.lsum_apply, Finsupp.sum, map_sum]
      exact Finset.sum_congr rfl fun r _ => hU (r, f r)
    have hae : (U (L f) : Ω → ℝ) =ᵐ[P] fun ω => ∑ r : f.support, T r (f r) ω := by
      rw [heq]
      exact (Lp.coeFn_fun_finsetSum _ _).trans (ae_of_all _ fun ω =>
        (Finset.sum_coe_sort f.support (fun r => T r (f r) ω)).symm)
    have hi : iIndepFun (fun (r : f.support) => (T r (f r) : Ω → ℝ)) P :=
      (hind' f).precomp Subtype.val_injective
    have hcenter (r : f.support) := (hT r).2.2.1 (f r)
    refine ⟨(hi.hasGaussianLaw_fun_sum (fun r : f.support =>
      (hT r).2.1.hasGaussianLaw_eval (f r))).congr hae.symm,
      (integrable_finsetSum _ (fun r _ => (hcenter r).1)).congr hae.symm, ?_⟩
    rw [integral_congr_ae hae, integral_finsetSum _ (fun r _ => (hcenter r).1)]
    exact Finset.sum_eq_zero fun r _ => (hcenter r).2
  -- Approximate arbitrary row tests by finite sums; Gaussianity and centering pass to L² limits.
  have hall (f : Lp ℝ 2 (rowMeasure R)) :
      HasGaussianLaw (U f : Ω → ℝ) P ∧
        (Integrable (U f : Ω → ℝ) P ∧ ∫ ω, U f ω ∂P = 0) := by
    obtain ⟨xs, hxs, hlim⟩ := mem_closure_iff_seq_limit.mp (hL f)
    choose ys hys using hxs
    exact (gaussian_mean_measurable_of_tendsto_L2 P (⊤ : MeasurableSpace Ω)
      (fun n => U (xs n)) (U f) (fun n => hys n ▸ (hfinite (ys n)).1)
      (fun n => hys n ▸ (hfinite (ys n)).2) (fun n => by
        exact (Lp.stronglyMeasurable (U (xs n))).measurable.mono
          (le_top.trans le_eventuallyMeasurableSpace) le_rfl)
      ((U.continuous.tendsto f).comp hlim)).imp id And.left
  refine ⟨fun f => (U f : Ω → ℝ), isIsonormalProcess_of_linearIsometry P U
    (fun f => (hall f).2) (gaussian_process_of_L2_scalars P U fun f => (hall f).1), ?_⟩
  intro r a b hab
  let f := orientedIntervalTest b - orientedIntervalTest a
  have hmatch : liftRow r f = indicatorConstLp 2
      ((measurableSet_singleton r).prod (measurableSet_Ioc (a := a) (b := b)))
      (by simp [rowMeasure, Measure.prod_prod]) (1 : ℝ) := by
    have hf : (f : ℝ → ℝ) =ᵐ[volume] (Ioc a b).indicator (fun _ => (1 : ℝ)) := by
      filter_upwards [orientedIntervalTest_sub_ae_eq_indicator a b] with t ht
      change (f : ℝ → ℝ) t = _ at ht
      rw [ht]
      unfold orientedIntervalIndicator
      rw [Ioc_eq_empty_of_le hab, indicator_empty]
      exact sub_zero _
    have hfa := (ae_rows (R := R) (measurableSet_eq_fun
      ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)
      ((measurable_const.indicator measurableSet_Ioc).comp measurable_snd))).mpr (fun _ => hf)
    apply Lp.ext
    filter_upwards [(lift_memLp r f).coeFn_toLp, indicatorConstLp_coeFn (μ := rowMeasure R) (p := 2)
      (hs := (measurableSet_singleton r).prod (measurableSet_Ioc (a := a) (b := b)))
      (c := (1 : ℝ)), hfa] with z hz hi hfz
    change ((lift_memLp r f).toLp _) z = _
    change f z.2 = (Ioc a b).indicator (fun _ => (1 : ℝ)) z.2 at hfz
    rw [hz, hi, hfz]
    by_cases hr : z.1 = r <;> simp [indicator_apply, hr]
  change (U _ : Ω → ℝ) =ᵐ[P] _
  rw [← hmatch, show U (liftRow r f) = T r f from hU (r, f)]
  exact hinc r a b

end PathLaws.RowWhiteNoise

end
