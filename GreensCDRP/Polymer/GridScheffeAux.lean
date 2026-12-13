module

public import GreensCDRP.Frozen.Polymer.P2PFiniteDimLaw
public import PathLaws.Measure.ScheffeTV
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Tactic

/-! Finite-grid analytic steps for `prop:polyexist(iv)`. -/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace GreensCDRP

private theorem continuous_pad {A : Type*} [TopologicalSpace A] {k : ℕ}
    {y x : A → ℝ} {w : A → Fin k → ℝ}
    (hy : Continuous y) (hx : Continuous x) (hw : Continuous w) :
    Continuous (fun a => (Fin.cons (y a) (Fin.snoc (w a) (x a)) : Fin (k + 2) → ℝ)) := by
  exact hy.finCons (hw.finSnoc hx)

private theorem continuous_green_fixed_times (z : NormalizedGreenFunction)
    (s t : ℝ) (h : s < t) :
    Continuous (fun a : ℝ × ℝ × ℝ =>
      heat (t - s) (a.1 - a.2.1) *
        z (⟨(s, a.2.1, t, a.1), h.le⟩, a.2.2)) := by
  have hheat : Continuous (fun a : ℝ × ℝ × ℝ => heat (t - s) (a.1 - a.2.1)) := by
    unfold heat
    fun_prop
  have hz : Continuous (fun a : ℝ × ℝ × ℝ =>
      z (⟨(s, a.2.1, t, a.1), h.le⟩, a.2.2)) := by
    apply z.continuous.comp
    exact (Continuous.subtype_mk (by fun_prop) _).prodMk (by fun_prop)
  exact hheat.mul hz

private theorem integral_sub_le_variation {X : Type*} [MeasurableSpace X]
    (P Q : ProbabilityMeasure X) (f : X → ℝ) (C : ℝ)
    (hP : Integrable f P.toMeasure) (hQ : Integrable f Q.toMeasure)
    (hC : ∀ x, ‖f x‖ ≤ C) :
    ‖(∫ x, f x ∂P) - ∫ x, f x ∂Q‖ ≤
      C * ‖(ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).flip‖ *
        ((P.toMeasure.toSignedMeasure - Q.toMeasure.toSignedMeasure).totalVariation univ).toReal := by
  have hP' : P.toMeasure.toSignedMeasure.Integrable f := by
    simpa only [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using hP
  have hQ' : Q.toMeasure.toSignedMeasure.Integrable f := by
    simpa only [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using hQ
  let : IsFiniteMeasure
      (P.toMeasure.toSignedMeasure - Q.toMeasure.toSignedMeasure).variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    infer_instance
  have hb := VectorMeasure.norm_integral_le_of_norm_le_const
    (μ := P.toMeasure.toSignedMeasure - Q.toMeasure.toSignedMeasure)
    (B := (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).flip)
    (Eventually.of_forall hC)
  rw [VectorMeasure.integral_sub_vectorMeasure hP' hQ',
    VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure] at hb
  simpa only [SignedMeasure.totalVariation_eq_variation, Measure.real] using hb

private theorem tendsto_map_of_variation_of_tendsto
    {X Y : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
    [MeasurableSpace Y] [TopologicalSpace Y] [BorelSpace Y]
    (P : ℕ → ProbabilityMeasure X) (Q : ProbabilityMeasure X)
    (Tn : ℕ → X → Y) (T : X → Y)
    (hTn : ∀ n, Continuous (Tn n)) (hT : Continuous T)
    (hvar : Tendsto (fun n =>
      ((P n).toMeasure.toSignedMeasure - Q.toMeasure.toSignedMeasure).totalVariation univ)
      atTop (𝓝 0))
    (hpoint : ∀ x, Tendsto (fun n => Tn n x) atTop (𝓝 (T x))) :
    Tendsto (fun n => (P n).map (Tn n)) atTop (𝓝 (Q.map T)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  -- The change in the interior law is controlled by its full signed variation.
  have hzero : Tendsto (fun n => (∫ x, f (Tn n x) ∂P n) -
      ∫ x, f (Tn n x) ∂Q) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => integral_sub_le_variation (P n) Q
      (fun x => f (Tn n x)) ‖f‖
      (Integrable.of_bound (f.continuous.comp (hTn n)).measurable.aestronglyMeasurable
        ‖f‖ (Eventually.of_forall (fun x => f.norm_coe_le_norm (Tn n x))))
      (Integrable.of_bound (f.continuous.comp (hTn n)).measurable.aestronglyMeasurable
        ‖f‖ (Eventually.of_forall (fun x => f.norm_coe_le_norm (Tn n x))))
      (fun x => f.norm_coe_le_norm (Tn n x)))
    simpa only [ENNReal.toReal_zero, mul_zero, Function.comp_def] using
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hvar).const_mul
        (‖f‖ * ‖(ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).flip‖)
  -- With the limiting law fixed, moving endpoint values pass through bounded tests.
  have hfixed : Tendsto (fun n => ∫ x, f (Tn n x) ∂Q)
      atTop (𝓝 (∫ x, f (T x) ∂Q)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun n => (f.continuous.comp (hTn n)).measurable.aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall (fun x =>
        f.norm_coe_le_norm (Tn n x)))
    exact Eventually.of_forall (fun x => f.continuous.continuousAt.tendsto.comp (hpoint x))
  have hsum := hzero.add hfixed
  simp only [zero_add, sub_add_cancel] at hsum
  simpa only [ProbabilityMeasure.toMeasure_map,
    integral_map (hTn _).measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable,
    integral_map hT.measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable] using hsum

/-- In `prop:polyexist(iv)`, positive continuous grid densities of mass one
converge by Scheffé; adjoining the varying endpoints preserves weak convergence. -/
theorem tendsto_p2p_fullGrid_of_mass_one
    {k : ℕ} (z : NormalizedGreenFunction) (τ : Fin (k + 2) → ℝ)
    (hτ : StrictMono τ)
    (hp : ∀ β (s y t x : ℝ) (h : s < t),
      0 < normalizedGreen z β s y t x h.le)
    (hmass : ∀ β y x, IsProbabilityMeasure (p2pFiniteDimLaw z β y x τ hτ
      (hp β _ _ _ _ (hτ (Fin.castSucc_lt_last 0)))
      (fun _w _i => hp β _ _ _ _ (hτ Fin.castSucc_lt_succ))))
    (p : ℕ → ℝ × ℝ × ℝ) (l : ℝ × ℝ × ℝ)
    (hpl : Tendsto p atTop (𝓝 l)) :
    Tendsto (fun n =>
      ProbabilityMeasure.map (⟨p2pFiniteDimLaw z (p n).2.2 (p n).2.1 (p n).1 τ hτ
        (hp _ _ _ _ _ (hτ (Fin.castSucc_lt_last 0)))
        (fun _w _i => hp _ _ _ _ _ (hτ Fin.castSucc_lt_succ)), hmass _ _ _⟩ :
        ProbabilityMeasure (Fin k → ℝ))
          (fun w => (Fin.cons (p n).2.1 (Fin.snoc w (p n).1) : Fin (k + 2) → ℝ)))
      atTop (𝓝 (ProbabilityMeasure.map (⟨p2pFiniteDimLaw z l.2.2 l.2.1 l.1 τ hτ
        (hp _ _ _ _ _ (hτ (Fin.castSucc_lt_last 0)))
        (fun _w _i => hp _ _ _ _ _ (hτ Fin.castSucc_lt_succ)), hmass _ _ _⟩ :
        ProbabilityMeasure (Fin k → ℝ))
          (fun w => (Fin.cons l.2.1 (Fin.snoc w l.1) : Fin (k + 2) → ℝ)))) := by
  let pad (a : ℝ × ℝ × ℝ) (w : Fin k → ℝ) : Fin (k + 2) → ℝ :=
    Fin.cons a.2.1 (Fin.snoc w a.1)
  let density (a : ℝ × ℝ × ℝ) (w : Fin k → ℝ) : ℝ :=
    (∏ i : Fin (k + 1), heat (τ i.succ - τ i.castSucc)
      (pad a w i.succ - pad a w i.castSucc) *
      z (⟨(τ i.castSucc, pad a w i.castSucc, τ i.succ, pad a w i.succ),
        (hτ Fin.castSucc_lt_succ).le⟩, a.2.2)) /
    (heat (τ (Fin.last (k + 1)) - τ 0) (a.1 - a.2.1) *
      z (⟨(τ 0, a.2.1, τ (Fin.last (k + 1)), a.1), hτ.monotone (Fin.zero_le _)⟩, a.2.2))
  have hheat {d : ℝ} (hd : 0 < d) (u : ℝ) : 0 < heat d u := by
    rw [heat, indicator_of_mem (mem_Ioi.mpr hd), mul_one]
    exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr
      (mul_pos (mul_pos (by norm_num) Real.pi_pos) hd))) (Real.exp_pos _)
  have hden (a : ℝ × ℝ × ℝ) : 0 <
      heat (τ (Fin.last (k + 1)) - τ 0) (a.1 - a.2.1) *
      z (⟨(τ 0, a.2.1, τ (Fin.last (k + 1)), a.1), hτ.monotone (Fin.zero_le _)⟩, a.2.2) :=
    mul_pos (hheat (sub_pos.mpr (hτ (Fin.castSucc_lt_last 0))) _)
      (hp _ _ _ _ _ (hτ (Fin.castSucc_lt_last 0)))
  have hnonneg (a : ℝ × ℝ × ℝ) (w : Fin k → ℝ) : 0 ≤ density a w := by
    apply div_nonneg _ (hden a).le
    exact Finset.prod_nonneg (fun i _ => (mul_pos
      (hheat (sub_pos.mpr (hτ Fin.castSucc_lt_succ)) _)
      (hp _ _ _ _ _ (hτ Fin.castSucc_lt_succ))).le)
  have hpad : Continuous (fun aw : (ℝ × ℝ × ℝ) × (Fin k → ℝ) => pad aw.1 aw.2) :=
    continuous_pad (by fun_prop) (by fun_prop) continuous_snd
  have hnum : Continuous (fun aw : (ℝ × ℝ × ℝ) × (Fin k → ℝ) =>
      ∏ i : Fin (k + 1), heat (τ i.succ - τ i.castSucc)
        (pad aw.1 aw.2 i.succ - pad aw.1 aw.2 i.castSucc) *
        z (⟨(τ i.castSucc, pad aw.1 aw.2 i.castSucc, τ i.succ, pad aw.1 aw.2 i.succ),
          (hτ Fin.castSucc_lt_succ).le⟩, aw.1.2.2)) := by
    apply continuous_finsetProd
    intro i _
    have hi := (continuous_apply i.succ).comp hpad
    have hj := (continuous_apply i.castSucc).comp hpad
    have hβ : Continuous (fun aw : (ℝ × ℝ × ℝ) × (Fin k → ℝ) => aw.1.2.2) := by
      fun_prop
    simpa only [Function.comp_def] using
      (continuous_green_fixed_times z _ _ (hτ Fin.castSucc_lt_succ)).comp
        (hi.prodMk (hj.prodMk hβ))
  have hdencont : Continuous (fun aw : (ℝ × ℝ × ℝ) × (Fin k → ℝ) =>
      heat (τ (Fin.last (k + 1)) - τ 0) (aw.1.1 - aw.1.2.1) *
        z (⟨(τ 0, aw.1.2.1, τ (Fin.last (k + 1)), aw.1.1),
          hτ.monotone (Fin.zero_le _)⟩, aw.1.2.2)) := by
    simpa only [Function.comp_def, Fin.castSucc_zero] using
      (continuous_green_fixed_times z _ _ (hτ (Fin.castSucc_lt_last 0))).comp continuous_fst
  have hcont : Continuous (fun aw : (ℝ × ℝ × ℝ) × (Fin k → ℝ) => density aw.1 aw.2) := by
    exact hnum.div hdencont (fun aw => (hden aw.1).ne')
  have hcont_w (a) : Continuous (density a) := by
    simpa only [Function.comp_def, id_eq] using hcont.comp (continuous_const.prodMk continuous_id)
  have hcont_a (w) : Continuous (fun a => density a w) := by
    simpa only [Function.comp_def, id_eq] using hcont.comp (continuous_id.prodMk continuous_const)
  let L (a : ℝ × ℝ × ℝ) : ProbabilityMeasure (Fin k → ℝ) :=
    ⟨p2pFiniteDimLaw z a.2.2 a.2.1 a.1 τ hτ
      (hp _ _ _ _ _ (hτ (Fin.castSucc_lt_last 0)))
      (fun _w _i => hp _ _ _ _ _ (hτ Fin.castSucc_lt_succ)), hmass _ _ _⟩
  have hdensity (a) : (L a).toMeasure = volume.withDensity
      (fun w => ENNReal.ofReal (density a w)) := rfl
  have hint (a) : Integrable (density a) volume := by
    apply (lintegral_ofReal_ne_top_iff_integrable
      (hcont_w a).measurable.aestronglyMeasurable
      (Eventually.of_forall (hnonneg a))).mp
    have hmass' := measure_univ (μ := (L a).toMeasure)
    rw [hdensity, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hmass'
    rw [hmass']
    exact ENNReal.one_ne_top
  -- Scheffé applies on the interior grid, with mass one for every parameter.
  have hvar := PathLaws.tendsto_totalVariation_of_ae_tendsto_density volume
    (fun n => L (p n)) (L l) (fun n => density (p n)) (density l)
    (fun n => hint (p n)) (hint l)
    (fun n => Eventually.of_forall (hnonneg (p n))) (Eventually.of_forall (hnonneg l))
    (fun n => hdensity (p n)) (hdensity l)
    (Eventually.of_forall (fun w => by
      simpa only [Function.comp_def] using (hcont_a w).continuousAt.tendsto.comp hpl))
  exact tendsto_map_of_variation_of_tendsto (fun n => L (p n)) (L l)
    (fun n => pad (p n)) (pad l)
    (fun n => by
      simpa only [Function.comp_def, id_eq] using hpad.comp (continuous_const.prodMk continuous_id))
    (by simpa only [Function.comp_def, id_eq] using
      hpad.comp (continuous_const.prodMk continuous_id)) hvar
    (fun w => by
      simpa only [Function.comp_def, id_eq] using
        (hpad.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp hpl)

end GreensCDRP
