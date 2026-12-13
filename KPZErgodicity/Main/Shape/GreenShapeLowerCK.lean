module

public import KPZErgodicity.Main.Shape.GreenShapeLowerGeometry
public import KPZErgodicity.Frozen.Main.SameTimeBounds.GreenCrossing
public import KPZErgodicity.Frozen.Main.GreenGrid.GreenSourceGridBox
public import KPZErgodicity.Frozen.Main.GreenGrid.GreenTerminalGridBox
public import KPZErgodicity.Frozen.Main.GreenGrid.GreenPositive
public import GreensCDRP.Frozen.InitialConditions.GreenFunctionChapmanKolmogorov
import GreensCDRP.Chaos.Positivity.Positive
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! The two-cut and rank-two lower comparison in `thm:Z-cont`, `aux569`–`aux580`. -/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Set Filter
open scoped Topology ENNReal

private theorem lower_green_pos {z : GreensCDRP.NormalizedGreenFunction}
    (hz : green_positive z) {s t : ℝ} (hst : s < t) (x y : ℝ) :
    0 < GreensCDRP.greenFunction z 1 s x t y hst :=
  mul_pos (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hst) _)
    (hz ⟨(s, x, t, y), hst.le⟩)

private theorem lower_green_continuous (z : GreensCDRP.NormalizedGreenFunction)
    {α : Type*} [TopologicalSpace α] {s t : ℝ} (hst : s < t)
    (x y : α → ℝ) (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun a => GreensCDRP.greenFunction z 1 s (x a) t (y a) hst) := by
  apply ((GreensCDRP.HeatKernel.continuous_heat_space (t - s)).comp (hy.sub hx)).mul
  exact z.continuous.comp
    (((continuous_const.prodMk (hx.prodMk (continuous_const.prodMk hy))).subtype_mk
      (fun _ => hst.le)).prodMk continuous_const)

/-- On a common event the rank-two crossing lower bound holds on closed cells;
the left edges use the exact identity (`aux569`). -/
theorem green_lower_crossing_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, green_positive (Z ω) ∧ ∀ s t : ℝ, ∀ hst : s < t,
      ∀ a c u w : ℝ, a ≤ u → c ≤ w →
        GreensCDRP.greenFunction (Z ω) 1 s a t w hst *
            GreensCDRP.greenFunction (Z ω) 1 s u t c hst /
            GreensCDRP.greenFunction (Z ω) 1 s a t c hst ≤
          GreensCDRP.greenFunction (Z ω) 1 s u t w hst := by
  obtain ⟨E, hE, hPE, hcross⟩ := green_crossing P W hW Z hZ
  have hEae : ∀ᵐ ω ∂P, ω ∈ E := (mem_ae_iff_prob_eq_one hE).2 hPE
  filter_upwards [hEae, GreensCDRP.isRnField_ae_positive Ω P W hW Z hZ]
    with ω hω hpos
  have hz : green_positive (Z ω) := fun p =>
    hpos p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 1 p.2
  refine ⟨hz, fun s t hst a c u w hau hcw => ?_⟩
  have hcorner := lower_green_pos hz hst a c
  rcases hau.eq_or_lt with rfl | hau
  · rw [mul_div_cancel_right₀ _ hcorner.ne']
  rcases hcw.eq_or_lt with rfl | hcw
  · rw [mul_comm, mul_div_cancel_right₀ _ hcorner.ne']
  obtain ⟨qa, qu, ha, hu, hratio⟩ := hcross ω hω c w hcw s t hst a u hau
  obtain ⟨_, _, _, rfl⟩ := ha
  obtain ⟨_, _, _, rfl⟩ := hu
  change GreensCDRP.greenFunction (Z ω) 1 s a t w hst /
      GreensCDRP.greenFunction (Z ω) 1 s a t c hst <
    GreensCDRP.greenFunction (Z ω) 1 s u t w hst /
      GreensCDRP.greenFunction (Z ω) 1 s u t c hst at hratio
  have huc := lower_green_pos hz hst u c
  exact (div_le_iff₀ hcorner).2
    (by simpa only [mul_comm] using ((div_lt_div_iff₀ hcorner huc).1 hratio).le)

/-- Two successive Chapman–Kolmogorov cuts give the actual three-factor
integrability and equality on the product space (`greenFunction_chapman_kolmogorov`,
`thm:Z-cont`, aux569–aux580). -/
theorem green_two_cut_of_chapman_kolmogorov
    (z : GreensCDRP.NormalizedGreenFunction) (hz : green_positive z)
    (s r q t x y : ℝ) (hsr : s < r) (hrq : r < q) (hqt : q < t)
    (hck : ∀ (a b c d v : ℝ) (hav : a < v) (hvc : v < c),
      Integrable (fun w => GreensCDRP.greenFunction z 1 v w c d hvc *
        GreensCDRP.greenFunction z 1 a b v w hav) ∧
      GreensCDRP.greenFunction z 1 a b c d (hav.trans hvc) =
        ∫ w, GreensCDRP.greenFunction z 1 v w c d hvc *
          GreensCDRP.greenFunction z 1 a b v w hav) :
    let f := fun p : ℝ × ℝ => GreensCDRP.greenFunction z 1 q p.2 t y hqt *
      GreensCDRP.greenFunction z 1 r p.1 q p.2 hrq *
      GreensCDRP.greenFunction z 1 s x r p.1 hsr
    Integrable f (volume.prod volume) ∧
      GreensCDRP.greenFunction z 1 s x t y (hsr.trans (hrq.trans hqt)) =
        ∫ p, f p ∂(volume.prod volume) := by
  dsimp only
  let f := fun p : ℝ × ℝ => GreensCDRP.greenFunction z 1 q p.2 t y hqt *
    GreensCDRP.greenFunction z 1 r p.1 q p.2 hrq *
    GreensCDRP.greenFunction z 1 s x r p.1 hsr
  have hf : Continuous f :=
    ((lower_green_continuous z hqt Prod.snd (fun _ => y) continuous_snd continuous_const).mul
      (lower_green_continuous z hrq Prod.fst Prod.snd continuous_fst continuous_snd)).mul
      (lower_green_continuous z hsr (fun _ => x) Prod.fst continuous_const continuous_fst)
  have hfpos (p) : 0 ≤ f p := (mul_pos
    (mul_pos (lower_green_pos hz hqt p.2 y) (lower_green_pos hz hrq p.1 p.2))
    (lower_green_pos hz hsr x p.1)).le
  -- The second CK cut gives each inner integral and its integrability.
  have hinner (u : ℝ) : Integrable (fun w => f (u, w)) ∧
      (∫ w, f (u, w)) = GreensCDRP.greenFunction z 1 r u t y (hrq.trans hqt) *
        GreensCDRP.greenFunction z 1 s x r u hsr := by
    obtain ⟨hi, he⟩ := hck r u t y q hrq hqt
    exact ⟨hi.mul_const (GreensCDRP.greenFunction z 1 s x r u hsr),
      by dsimp only [f]; rw [integral_mul_const, ← he]⟩
  -- Nonnegativity identifies the norm integral with the first CK integrand.
  have hnorm : (fun u => ∫ w, ‖f (u, w)‖) = fun u =>
      GreensCDRP.greenFunction z 1 r u t y (hrq.trans hqt) *
        GreensCDRP.greenFunction z 1 s x r u hsr := by
    funext u
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (hfpos _)]
    exact (hinner u).2
  have hi : Integrable f (volume.prod volume) :=
    (integrable_prod_iff hf.aestronglyMeasurable).2
      ⟨Eventually.of_forall fun u => (hinner u).1, by
        rw [hnorm]; exact (hck s x t y r hsr (hrq.trans hqt)).1⟩
  refine ⟨hi, ?_⟩
  change GreensCDRP.greenFunction z 1 s x t y _ = ∫ p, f p ∂(volume.prod volume)
  rw [← integral_integral (f := fun u w => f (u, w)) hi]
  simp_rw [(hinner _).2]
  exact (hck s x t y r hsr (hrq.trans hqt)).2

private theorem lower_rectangle_factor
    (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfpos : ∀ v, 0 < f v) (hgpos : ∀ v, 0 < g v)
    (a c δ k : ℝ) (hδ : 0 < δ) (hk : 0 < k) :
    IntegrableOn f (Icc a (a + δ)) ∧ IntegrableOn g (Icc c (c + δ)) ∧
    IntegrableOn (fun p : ℝ × ℝ => f p.1 * g p.2 / k)
      (Icc a (a + δ) ×ˢ Icc c (c + δ)) (volume.prod volume) ∧
    0 < (∫ v in Icc a (a + δ), f v) ∧
    0 < (∫ v in Icc c (c + δ), g v) ∧
    (∫ p in Icc a (a + δ) ×ˢ Icc c (c + δ), f p.1 * g p.2 / k
      ∂(volume.prod volume)) =
      (∫ v in Icc a (a + δ), f v) * (∫ v in Icc c (c + δ), g v) / k ∧
    Real.log ((∫ v in Icc a (a + δ), f v) *
        (∫ v in Icc c (c + δ), g v) / k) =
      Real.log (∫ v in Icc a (a + δ), f v) +
        Real.log (∫ v in Icc c (c + δ), g v) - Real.log k := by
  have hfi := hf.integrableOn_Icc (μ := volume) (a := a) (b := a + δ)
  have hgi := hg.integrableOn_Icc (μ := volume) (a := c) (b := c + δ)
  have hprod : IntegrableOn (fun p : ℝ × ℝ => f p.1 * g p.2 / k)
      (Icc a (a + δ) ×ˢ Icc c (c + δ)) (volume.prod volume) :=
    (((hf.comp continuous_fst).mul (hg.comp continuous_snd)).div_const k).continuousOn
      |>.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hpositive (v : ℝ → ℝ) (hv : ∀ x, 0 < v x) (b : ℝ)
      (hi : IntegrableOn v (Icc b (b + δ))) : 0 < ∫ x in Icc b (b + δ), v x := by
    apply (integral_pos_iff_support_of_nonneg (fun x => (hv x).le) hi).2
    have hs : Function.support v = univ := by
      ext x
      simp only [Function.mem_support, mem_univ, iff_true]
      exact (hv x).ne'
    rw [hs, Measure.restrict_apply_univ, Real.volume_Icc, add_sub_cancel_left]
    exact ENNReal.ofReal_pos.mpr hδ
  have hfp := hpositive f hfpos a hfi
  have hgp := hpositive g hgpos c hgi
  refine ⟨hfi, hgi, hprod, hfp, hgp, ?_, ?_⟩
  · simp only [div_eq_mul_inv, integral_mul_const, setIntegral_prod_mul]
  · rw [Real.log_div (mul_pos hfp hgp).ne' hk.ne', Real.log_mul hfp.ne' hgp.ne']

private theorem lower_interpolation_of_bounds
    (z : GreensCDRP.NormalizedGreenFunction) (hz : green_positive z)
    (C : ℝ) (n : ℕ+) (s x t y α L R A B D : ℝ)
    (hC : 0 < C)
    (hbox : (s, x, t, y) ∈ GreensCDRP.timeSpaceBox (C * (n : ℝ)) (C * (n : ℝ)))
    (hst : 1 < t - s) (hn8 : (8 : ℝ) ≤ (n : ℝ) ^ 2)
    (hpre : 1 ≤ (n : ℝ) ^ 2 / (4 * Real.pi * Real.exp 1))
    (hcross : ∀ r q : ℝ, ∀ hrq : r < q, ∀ a c u w : ℝ, a ≤ u → c ≤ w →
      GreensCDRP.greenFunction z 1 r a q w hrq *
          GreensCDRP.greenFunction z 1 r u q c hrq /
          GreensCDRP.greenFunction z 1 r a q c hrq ≤
        GreensCDRP.greenFunction z 1 r u q w hrq)
    (hck : ∀ (a b c d v : ℝ) (hav : a < v) (hvc : v < c),
      Integrable (fun w => GreensCDRP.greenFunction z 1 v w c d hvc *
        GreensCDRP.greenFunction z 1 a b v w hav) ∧
      GreensCDRP.greenFunction z 1 a b c d (hav.trans hvc) =
        ∫ w, GreensCDRP.greenFunction z 1 v w c d hvc *
          GreensCDRP.greenFunction z 1 a b v w hav) :
    let r := (↑(⌈(n : ℝ) ^ 2 * s⌉ + 1 : ℤ) : ℝ) / (n : ℝ) ^ 2
    let q := (↑(⌊(n : ℝ) ^ 2 * t⌋ - 1 : ℤ) : ℝ) / (n : ℝ) ^ 2
    let a := (⌊(n : ℝ) * x⌋ : ℝ) / (n : ℝ)
    let c := (⌊(n : ℝ) * y⌋ : ℝ) / (n : ℝ)
    ∀ (hsr : s < r) (hrq : r < q) (hqt : q < t),
    (∀ u ∈ Icc a (a + 1 / (n : ℝ)),
      -L ≤ Real.log (GreensCDRP.normalizedGreen z 1 s x r u hsr.le)) →
    (∀ w ∈ Icc c (c + 1 / (n : ℝ)),
      -R ≤ Real.log (GreensCDRP.normalizedGreen z 1 q w t y hqt.le)) →
    (∀ w ∈ Icc c (c + 1 / (n : ℝ)), -A ≤
      Real.log (GreensCDRP.greenFunction z 1 r a q w hrq) - α * (q - r) +
        (w - a) ^ 2 / (2 * (q - r))) →
    (∀ u ∈ Icc a (a + 1 / (n : ℝ)), -B ≤
      Real.log (GreensCDRP.greenFunction z 1 r u q c hrq) - α * (q - r) +
        (c - u) ^ 2 / (2 * (q - r))) →
    Real.log (GreensCDRP.greenFunction z 1 r a q c hrq) - α * (q - r) +
      (c - a) ^ 2 / (2 * (q - r)) ≤ D →
    -(L + R + A + B + D + (10 + 8 * C + 16 * C ^ 2) +
      2 * Real.log (n : ℝ) + 4 * |α| / (n : ℝ) ^ 2) ≤
      Real.log (GreensCDRP.greenFunction z 1 s x t y (hsr.trans (hrq.trans hqt))) -
        α * (t - s) + (y - x) ^ 2 / (2 * (t - s)) := by
  dsimp only
  intro hsr hrq hqt hL hR hA hB hD
  let r := (↑(⌈(n : ℝ) ^ 2 * s⌉ + 1 : ℤ) : ℝ) / (n : ℝ) ^ 2
  let q := (↑(⌊(n : ℝ) ^ 2 * t⌋ - 1 : ℤ) : ℝ) / (n : ℝ) ^ 2
  let a := (⌊(n : ℝ) * x⌋ : ℝ) / (n : ℝ)
  let c := (⌊(n : ℝ) * y⌋ : ℝ) / (n : ℝ)
  let U := Icc a (a + 1 / (n : ℝ))
  let V := Icc c (c + 1 / (n : ℝ))
  let K := 10 + 8 * C + 16 * C ^ 2
  let Q := (y - x) ^ 2 / (2 * (t - s))
  let H := α * (q - r) - A - B - D - K - Q
  let F := fun p : ℝ × ℝ => GreensCDRP.greenFunction z 1 q p.2 t y hqt *
    GreensCDRP.greenFunction z 1 r p.1 q p.2 hrq *
    GreensCDRP.greenFunction z 1 s x r p.1 hsr
  let J := fun p : ℝ × ℝ => GreensCDRP.greenFunction z 1 r p.1 q c hrq *
    GreensCDRP.greenFunction z 1 r a q p.2 hrq /
    GreensCDRP.greenFunction z 1 r a q c hrq
  have hn : 0 < (n : ℝ) := by exact_mod_cast n.pos
  have hcorner := lower_green_pos hz hrq a c
  have hJpos (p) : 0 < J p := div_pos
    (mul_pos (lower_green_pos hz hrq p.1 c) (lower_green_pos hz hrq a p.2)) hcorner
  obtain ⟨hFi, hFeq⟩ := green_two_cut_of_chapman_kolmogorov z hz s r q t x y hsr hrq hqt hck
  -- Factor the middle integral into the two one-discrete-endpoint slices.
  obtain ⟨_, _, hJi, hBp, hAp, hfactor, hlogfactor⟩ := lower_rectangle_factor
    (fun u => GreensCDRP.greenFunction z 1 r u q c hrq)
    (fun w => GreensCDRP.greenFunction z 1 r a q w hrq)
    (lower_green_continuous z hrq id (fun _ => c) continuous_id continuous_const)
    (lower_green_continuous z hrq (fun _ => a) id continuous_const continuous_id)
    (fun u => lower_green_pos hz hrq u c) (fun w => lower_green_pos hz hrq a w)
    a c (1 / (n : ℝ)) (GreensCDRP.greenFunction z 1 r a q c hrq) (by positivity) hcorner
  have hJint : IntegrableOn J (U ×ˢ V) (volume.prod volume) := hJi
  have hfactor' : (∫ p in U ×ˢ V, J p ∂(volume.prod volume)) =
      (∫ u in U, GreensCDRP.greenFunction z 1 r u q c hrq) *
        (∫ w in V, GreensCDRP.greenFunction z 1 r a q w hrq) /
        GreensCDRP.greenFunction z 1 r a q c hrq := hfactor
  have hJintegral_pos : 0 < ∫ p in U ×ˢ V, J p ∂(volume.prod volume) := by
    rw [hfactor']; exact div_pos (mul_pos hBp hAp) hcorner
  have hfactorLog : Real.log (∫ p in U ×ˢ V, J p ∂(volume.prod volume)) =
      Real.log (∫ u in U, GreensCDRP.greenFunction z 1 r u q c hrq) +
        Real.log (∫ w in V, GreensCDRP.greenFunction z 1 r a q w hrq) -
        Real.log (GreensCDRP.greenFunction z 1 r a q c hrq) := by
    rw [hfactor']; exact hlogfactor
  -- The quadratic comparison turns the two slice bounds and corner bound into a constant.
  have hJbound (p) (hp : p ∈ U ×ˢ V) : Real.exp H ≤ J p := by
    apply (Real.le_log_iff_exp_le (hJpos p)).1
    dsimp only [J]
    rw [Real.log_div (mul_pos (lower_green_pos hz hrq p.1 c)
      (lower_green_pos hz hrq a p.2)).ne' hcorner.ne',
      Real.log_mul (lower_green_pos hz hrq p.1 c).ne' (lower_green_pos hz hrq a p.2).ne']
    have hquad := green_lower_quadratic_cost C n s x t y p.1 p.2 hC hbox hst hn8 hp.1 hp.2
    have hcost : ((p.2 - a) ^ 2 + (c - p.1) ^ 2 - (c - a) ^ 2) /
        (2 * (q - r)) ≤ K + Q := hquad
    have hexpand : ((p.2 - a) ^ 2 + (c - p.1) ^ 2 - (c - a) ^ 2) /
        (2 * (q - r)) = (p.2 - a) ^ 2 / (2 * (q - r)) +
          (c - p.1) ^ 2 / (2 * (q - r)) - (c - a) ^ 2 / (2 * (q - r)) := by ring
    rw [hexpand] at hcost
    dsimp only [H]
    linarith only [hA p.2 hp.2, hB p.1 hp.1, hD, hcost]
  -- Restrict the positive two-cut integrand to the printed rectangle.
  have hFbound (p) (hp : p ∈ U ×ˢ V) : Real.exp (-L - R) * J p ≤ F p := by
    have hleft := (Real.le_log_iff_exp_le (hz ⟨(s, x, r, p.1), hsr.le⟩)).1 (hL p.1 hp.1)
    have hright := (Real.le_log_iff_exp_le (hz ⟨(q, p.2, t, y), hqt.le⟩)).1 (hR p.2 hp.2)
    have hconn : Real.exp (-L - R) ≤
        GreensCDRP.normalizedGreen z 1 q p.2 t y hqt.le *
          GreensCDRP.normalizedGreen z 1 s x r p.1 hsr.le := by
      rw [sub_eq_add_neg, add_comm (-L) (-R), Real.exp_add]
      exact mul_le_mul hright hleft (Real.exp_pos _).le
        (hz ⟨(q, p.2, t, y), hqt.le⟩).le
    have hheat := hpre.trans (green_lower_connector_heat n s x t y p.1 p.2 hst hn8 hp.1 hp.2)
    have hmiddle : J p ≤ GreensCDRP.greenFunction z 1 r p.1 q p.2 hrq := by
      dsimp only [J]
      rw [mul_comm (GreensCDRP.greenFunction z 1 r p.1 q c hrq)]
      exact hcross r q hrq a c p.1 p.2 hp.1.1 hp.2.1
    have hprod := mul_le_mul hconn hmiddle (hJpos p).le
      (mul_pos (hz ⟨(q, p.2, t, y), hqt.le⟩) (hz ⟨(s, x, r, p.1), hsr.le⟩)).le
    calc
      _ ≤ (GreensCDRP.normalizedGreen z 1 q p.2 t y hqt.le *
          GreensCDRP.normalizedGreen z 1 s x r p.1 hsr.le) *
          GreensCDRP.greenFunction z 1 r p.1 q p.2 hrq := hprod
      _ ≤ (GreensCDRP.heat (t - q) (y - p.2) * GreensCDRP.heat (r - s) (p.1 - x)) *
          ((GreensCDRP.normalizedGreen z 1 q p.2 t y hqt.le *
          GreensCDRP.normalizedGreen z 1 s x r p.1 hsr.le) *
          GreensCDRP.greenFunction z 1 r p.1 q p.2 hrq) :=
        le_mul_of_one_le_left
          (mul_pos (mul_pos (hz ⟨(q, p.2, t, y), hqt.le⟩)
            (hz ⟨(s, x, r, p.1), hsr.le⟩)) (lower_green_pos hz hrq p.1 p.2)).le hheat
      _ = F p := by dsimp only [F, GreensCDRP.greenFunction]; ring
  have hrestriction : Real.exp (-L - R) *
      (∫ p in U ×ˢ V, J p ∂(volume.prod volume)) ≤
        GreensCDRP.greenFunction z 1 s x t y (hsr.trans (hrq.trans hqt)) := by
    rw [← integral_const_mul]
    exact (setIntegral_mono_on (hJint.const_mul _) hFi.integrableOn
      (measurableSet_Icc.prod measurableSet_Icc) hFbound).trans
      ((setIntegral_le_integral hFi (Eventually.of_forall fun p =>
        (mul_pos (mul_pos (lower_green_pos hz hqt p.2 y)
          (lower_green_pos hz hrq p.1 p.2)) (lower_green_pos hz hsr x p.1)).le)).trans_eq hFeq.symm)
  have hconstant : (volume.prod volume).real (U ×ˢ V) * Real.exp H ≤
      ∫ p in U ×ˢ V, J p ∂(volume.prod volume) := by
    simpa only [integral_const, measureReal_restrict_apply_univ, smul_eq_mul] using
      setIntegral_mono_on (integrableOn_const (by
        exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne)) hJint
        (measurableSet_Icc.prod measurableSet_Icc) hJbound
  have hmeasure : (volume.prod volume).real (U ×ˢ V) = 1 / (n : ℝ) * (1 / (n : ℝ)) := by
    rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
    dsimp only [U, V, a, c]
    rw [green_lower_cell_measure, green_lower_cell_measure, ENNReal.toReal_ofReal (by positivity)]
  rw [hmeasure] at hconstant
  have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) hJintegral_pos)
    hrestriction
  rw [Real.log_mul (Real.exp_pos _).ne' hJintegral_pos.ne', Real.log_exp] at hlog
  have hlogJ := Real.log_le_log (mul_pos (mul_pos (by positivity) (by positivity)) (Real.exp_pos H)) hconstant
  rw [Real.log_mul (by positivity : 1 / (n : ℝ) * (1 / (n : ℝ)) ≠ 0)
    (Real.exp_pos H).ne', Real.log_exp, Real.log_mul (by positivity) (by positivity),
    Real.log_div one_ne_zero hn.ne', Real.log_one] at hlogJ
  rw [hfactorLog] at hlog hlogJ
  obtain ⟨_, _, hs, ht, _, _⟩ := green_lower_time_rounding n s t hst hn8
  have hgap : |(t - s) - (q - r)| ≤ 4 / (n : ℝ) ^ 2 := by
    rw [abs_of_nonneg (by linarith only [hs.1, ht.1, show (0 : ℝ) < 1 / (n : ℝ) ^ 2 by positivity])]
    linarith only [hs.2, ht.2, show 4 / (n : ℝ) ^ 2 = 2 / (n : ℝ) ^ 2 + 2 / (n : ℝ) ^ 2 by ring]
  have hdrift : α * ((t - s) - (q - r)) ≤ 4 * |α| / (n : ℝ) ^ 2 := by
    calc
      _ ≤ |α| * |(t - s) - (q - r)| := (le_abs_self _).trans_eq (abs_mul _ _)
      _ ≤ |α| * (4 / (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hgap (abs_nonneg α)
      _ = _ := by ring
  dsimp only [H, K, Q] at hlogJ
  nlinarith only [hlog, hlogJ, hdrift]

/-- The two middle slices and their corner lie in the accepted finite-window
grid boxes; neither slice needs two continuous endpoints (`aux569`, `aux580`). -/
theorem green_lower_slices_mem_grid (C : ℝ) (n : ℕ+) (s x t y : ℝ)
    (hbox : (s, x, t, y) ∈ GreensCDRP.timeSpaceBox (C * (n : ℝ)) (C * (n : ℝ)))
    (hst : 1 < t - s) (hn8 : (8 : ℝ) ≤ (n : ℝ) ^ 2) :
    let r := (↑(⌈(n : ℝ) ^ 2 * s⌉ + 1 : ℤ) : ℝ) / (n : ℝ) ^ 2
    let q := (↑(⌊(n : ℝ) ^ 2 * t⌋ - 1 : ℤ) : ℝ) / (n : ℝ) ^ 2
    let a := (⌊(n : ℝ) * x⌋ : ℝ) / (n : ℝ)
    let c := (⌊(n : ℝ) * y⌋ : ℝ) / (n : ℝ)
    ∀ (hrq : r < q) (u w : ℝ), u ∈ Icc a (a + 1 / (n : ℝ)) →
      w ∈ Icc c (c + 1 / (n : ℝ)) →
      (⟨(r, a, q, w), hrq⟩ : ↥GreensCDRP.strictTimeOrderedQuadruples) ∈
        greenSourceGridBox greenLowerTimeMesh greenLowerTimeMesh greenLowerSpaceMesh
          (C + 2) (C + 2) (1 / 2) n ∧
      (⟨(r, u, q, c), hrq⟩ : ↥GreensCDRP.strictTimeOrderedQuadruples) ∈
        greenTerminalGridBox greenLowerTimeMesh greenLowerTimeMesh greenLowerSpaceMesh
          (C + 2) (C + 2) (1 / 2) n ∧
      (⟨(r, a, q, c), hrq⟩ : ↥GreensCDRP.strictTimeOrderedQuadruples) ∈
        greenSourceGridBox greenLowerTimeMesh greenLowerTimeMesh greenLowerSpaceMesh
          (C + 2) (C + 2) (1 / 2) n := by
  dsimp only
  intro hrq u w hu hw
  obtain ⟨hr, hq, ha, haBox, hgap⟩ := green_lower_rounded_triple C n s t x
    (by simpa only [neg_mul] using hbox.2.1)
    (by simpa only [neg_mul] using hbox.2.2.1)
    (by simpa only [neg_mul] using hbox.2.2.2.1) hst hn8
  obtain ⟨_, _, hc, hcBox, _⟩ := green_lower_rounded_triple C n s t y
    (by simpa only [neg_mul] using hbox.2.1)
    (by simpa only [neg_mul] using hbox.2.2.1)
    (by simpa only [neg_mul] using hbox.2.2.2.2) hst hn8
  obtain ⟨_, _, hxcell, hycell⟩ := green_lower_spatial_cells n x y
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast n.pos
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast n.pos
  have hsmall : 1 / (n : ℝ) ≤ 1 := (div_le_iff₀ hn0).2 (by linarith only [hn])
  have hpad : greenRoundedRadius C n ≤ (C + 2) * (n : ℝ) := by
    dsimp only [greenRoundedRadius]
    linarith only [hn]
  have hwide {v : ℝ} (hv : v ∈ Icc (-greenRoundedRadius C n) (greenRoundedRadius C n)) :
      v ∈ Icc (-((C + 2) * (n : ℝ))) ((C + 2) * (n : ℝ)) :=
    ⟨(neg_le_neg hpad).trans hv.1, hv.2.trans hpad⟩
  have hcell {b z v : ℝ} (hz : z ∈ Icc (-(C * (n : ℝ))) (C * (n : ℝ)))
      (hzcell : z ∈ Icc b (b + 1 / (n : ℝ)))
      (hv : v ∈ Icc b (b + 1 / (n : ℝ))) : |v| ≤ (C + 2) * (n : ℝ) := by
    apply abs_le.2
    constructor <;> linarith only [hz.1, hz.2, hzcell.1, hzcell.2, hv.1, hv.2, hsmall, hn]
  have huBox := hcell hbox.2.2.2.1 hxcell hu
  have hwBox := hcell hbox.2.2.2.2 hycell hw
  have hcWide := hwide hcBox.2.2.2.1
  have hrBox := hwide haBox.2.1
  have hqBox := hwide haBox.2.2.1
  refine ⟨⟨hr, hq, ha, ?_, hgap, hwBox⟩,
    ⟨hr, hq, hc, ?_, hgap, huBox⟩, ⟨hr, hq, ha, ?_, hgap, abs_le.2 hcWide⟩⟩
  · exact ⟨hrq, hrBox, hqBox, hwide haBox.2.2.2.1, hgap.2⟩
  · exact ⟨hrq, hrBox, hqBox, hcWide, hgap.2⟩
  · exact ⟨hrq, hrBox, hqBox, hwide haBox.2.2.2.1, hgap.2⟩

private theorem lower_cell_bounds (n : ℕ+) (x : ℝ) (f : ℝ → ℝ)
    (hf : Continuous f) {u : ℝ}
    (hu : u ∈ Icc ((⌊(n : ℝ) * x⌋ : ℝ) / (n : ℝ))
      ((⌊(n : ℝ) * x⌋ : ℝ) / (n : ℝ) + 1 / (n : ℝ))) :
    -sSup ((fun v => |f v|) '' Icc ((⌊(n : ℝ) * x⌋ : ℝ) / (n : ℝ))
      ((⌊(n : ℝ) * x⌋ : ℝ) / (n : ℝ) + 1 / (n : ℝ))) ≤ f u ∧
    f u ≤ sSup ((fun v => |f v|) '' Icc ((⌊(n : ℝ) * x⌋ : ℝ) / (n : ℝ))
      ((⌊(n : ℝ) * x⌋ : ℝ) / (n : ℝ) + 1 / (n : ℝ))) := by
  exact abs_le.1 (le_csSup (isCompact_Icc.bddAbove_image hf.abs.continuousOn)
    (mem_image_of_mem _ hu))

private theorem lower_normalized_continuous (z : GreensCDRP.NormalizedGreenFunction)
    {s t : ℝ} (hst : s ≤ t) (x y : ℝ → ℝ) (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun u => GreensCDRP.normalizedGreen z 1 s (x u) t (y u) hst) :=
  z.continuous.comp
    (((continuous_const.prodMk (hx.prodMk (continuous_const.prodMk hy))).subtype_mk
      (fun _ => hst)).prodMk continuous_const)

/-- The quantitative lower interpolation on the accepted mesh (`aux569`, `aux561`,
`aux580`). The four compact-cell suprema are the actual short connector and
one-discrete-endpoint grid errors. The last absolute value is their discrete
corner. All parameters are chosen after the same probability-one event.
The centring parameter is arbitrary; no convergence premise is needed. -/
theorem green_lower_interpolation_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∃ _hz : green_positive (Z ω), ∀ (C : ℝ) (n : ℕ+)
      (s x t y α : ℝ), 0 < C →
      (s, x, t, y) ∈ GreensCDRP.timeSpaceBox (C * (n : ℝ)) (C * (n : ℝ)) →
      1 < t - s → (8 : ℝ) ≤ (n : ℝ) ^ 2 →
      1 ≤ (n : ℝ) ^ 2 / (4 * Real.pi * Real.exp 1) →
      let r := (↑(⌈(n : ℝ) ^ 2 * s⌉ + 1 : ℤ) : ℝ) / (n : ℝ) ^ 2
      let q := (↑(⌊(n : ℝ) ^ 2 * t⌋ - 1 : ℤ) : ℝ) / (n : ℝ) ^ 2
      let a := (⌊(n : ℝ) * x⌋ : ℝ) / (n : ℝ)
      let c := (⌊(n : ℝ) * y⌋ : ℝ) / (n : ℝ)
      let U := Icc a (a + 1 / (n : ℝ))
      let V := Icc c (c + 1 / (n : ℝ))
      ∀ (hsr : s < r) (hrq : r < q) (hqt : q < t),
      let sourceConnector := sSup ((fun u =>
        |Real.log (GreensCDRP.normalizedGreen (Z ω) 1 s x r u hsr.le)|) '' U)
      let terminalConnector := sSup ((fun w =>
        |Real.log (GreensCDRP.normalizedGreen (Z ω) 1 q w t y hqt.le)|) '' V)
      let sourceGrid := sSup ((fun w =>
        |Real.log (GreensCDRP.greenFunction (Z ω) 1 r a q w hrq) - α * (q - r) +
          (w - a) ^ 2 / (2 * (q - r))|) '' V)
      let terminalGrid := sSup ((fun u =>
        |Real.log (GreensCDRP.greenFunction (Z ω) 1 r u q c hrq) - α * (q - r) +
          (c - u) ^ 2 / (2 * (q - r))|) '' U)
      let corner := |Real.log (GreensCDRP.greenFunction (Z ω) 1 r a q c hrq) -
        α * (q - r) + (c - a) ^ 2 / (2 * (q - r))|;
      -(sourceConnector + terminalConnector + sourceGrid + terminalGrid + corner +
        (10 + 8 * C + 16 * C ^ 2) + 2 * Real.log (n : ℝ) +
        4 * |α| / (n : ℝ) ^ 2) ≤
        Real.log (GreensCDRP.greenFunction (Z ω) 1 s x t y (hsr.trans (hrq.trans hqt))) -
          α * (t - s) + (y - x) ^ 2 / (2 * (t - s)) := by
  -- Intersect the simultaneous CK, crossing, and positivity events first.
  filter_upwards [green_lower_crossing_ae P W hW Z hZ,
    GreensCDRP.greenFunction_chapman_kolmogorov Ω P W hW Z hZ] with ω hcross hck
  obtain ⟨hz, hcross⟩ := hcross
  refine ⟨hz, ?_⟩
  intro C n s x t y α hC hbox hst hn8 hpre
  dsimp only
  intro hsr hrq hqt
  let r := (↑(⌈(n : ℝ) ^ 2 * s⌉ + 1 : ℤ) : ℝ) / (n : ℝ) ^ 2
  let q := (↑(⌊(n : ℝ) ^ 2 * t⌋ - 1 : ℤ) : ℝ) / (n : ℝ) ^ 2
  let a := (⌊(n : ℝ) * x⌋ : ℝ) / (n : ℝ)
  let c := (⌊(n : ℝ) * y⌋ : ℝ) / (n : ℝ)
  have hck' (b d e f v : ℝ) (hbv : b < v) (hve : v < e) :=
    hck b d e f 1 v hbv hve
  have hLs : Continuous (fun u => Real.log (GreensCDRP.normalizedGreen (Z ω) 1 s x r u hsr.le)) :=
    (lower_normalized_continuous (Z ω) hsr.le (fun _ => x) id continuous_const continuous_id).log
      (fun u => (hz ⟨(s, x, r, u), hsr.le⟩).ne')
  have hRs : Continuous (fun w => Real.log (GreensCDRP.normalizedGreen (Z ω) 1 q w t y hqt.le)) :=
    (lower_normalized_continuous (Z ω) hqt.le id (fun _ => y) continuous_id continuous_const).log
      (fun w => (hz ⟨(q, w, t, y), hqt.le⟩).ne')
  have hAg : Continuous (fun w => Real.log (GreensCDRP.greenFunction (Z ω) 1 r a q w hrq)) :=
    (lower_green_continuous (Z ω) hrq (fun _ => a) id continuous_const continuous_id).log
      (fun w => (lower_green_pos hz hrq a w).ne')
  have hBg : Continuous (fun u => Real.log (GreensCDRP.greenFunction (Z ω) 1 r u q c hrq)) :=
    (lower_green_continuous (Z ω) hrq id (fun _ => c) continuous_id continuous_const).log
      (fun u => (lower_green_pos hz hrq u c).ne')
  have hAs : Continuous (fun w => Real.log (GreensCDRP.greenFunction (Z ω) 1 r a q w hrq) -
      α * (q - r) + (w - a) ^ 2 / (2 * (q - r))) := by fun_prop
  have hBs : Continuous (fun u => Real.log (GreensCDRP.greenFunction (Z ω) 1 r u q c hrq) -
      α * (q - r) + (c - u) ^ 2 / (2 * (q - r))) := by fun_prop
  exact lower_interpolation_of_bounds (Z ω) hz C n s x t y α _ _ _ _ _
    hC hbox hst hn8 hpre hcross hck' hsr hrq hqt
    (fun u hu => (lower_cell_bounds n x _ hLs hu).1)
    (fun w hw => (lower_cell_bounds n y _ hRs hw).1)
    (fun w hw => (lower_cell_bounds n y _ hAs hw).1)
    (fun u hu => (lower_cell_bounds n x _ hBs hu).1)
    (le_abs_self _)

end KPZErgodicity

end
