module

public import KPZErgodicity.Frozen.Main.StrictEdges.IsBusemannBackwardKernel
public import GreensCDRP.Frozen.KMG.HasStrictlyTotallyPositiveGreenFunction
public import PathLaws.Measure.MonotoneDensityOrder
import Mathlib.Tactic

/-! Deterministic comparisons from the accepted Green and cocycle interfaces.
No manuscript was checked; see `runs/KM-PROVE-KERNEL-COMPARISON/assessment.md`. -/

@[expose] public section

namespace KPZErgodicity

/-- The order-two `GreensCDRP.HasStrictlyTotallyPositiveGreenFunction` determinant
and `original_noise_busemann_additivity` give the terminal-point cross-product
inequality for the actual `busemannBackwardDensity`. -/
theorem busemann_backward_density_terminal_cross
    (z : GreensCDRP.NormalizedGreenFunction)
    (hz : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction z)
    (b : SignedCocycle) (lam : ℝ) (sig : BusemannSign)
    (r t : ℝ) (hrt : r < t)
    (ha : ∀ p q s : ℝ × ℝ, b lam sig (p,q) + b lam sig (q,s) = b lam sig (p,s))
    (v y a c : ℝ) (hvy : v ≤ y) (hac : a < c) :
    busemannBackwardDensity z b lam sig r t hrt y a *
        busemannBackwardDensity z b lam sig r t hrt v c ≤
      busemannBackwardDensity z b lam sig r t hrt v a *
        busemannBackwardDensity z b lam sig r t hrt y c := by
  -- The equal endpoint case is equality.
  rcases hvy.eq_or_lt with rfl | hvy
  · exact le_rfl
  -- Rank two gives the ordered Green product.
  have hd := hz 2 (by decide) r t hrt 1 ![v,y] ![a,c]
    (strictMono_vecEmpty.vecCons hvy) (strictMono_vecEmpty.vecCons hac)
  change 0 < Matrix.det (Matrix.of (fun (i j : Fin 2) =>
    AppendixC.green z r (![a,c] i) t (![v,y] j) hrt)) at hd
  rw [Matrix.det_fin_two] at hd
  change 0 < AppendixC.green z r a t v hrt * AppendixC.green z r c t y hrt -
    AppendixC.green z r a t y hrt * AppendixC.green z r c t v hrt at hd
  -- Additivity makes the two exponential products equal.
  have he : b lam sig ((t,y),(r,a)) + b lam sig ((t,v),(r,c)) =
      b lam sig ((t,v),(r,a)) + b lam sig ((t,y),(r,c)) := by
    have h₁ := ha (t,y) (r,a) (r,c)
    have h₂ := ha (t,v) (r,a) (r,c)
    linarith
  have hexp : Real.exp (b lam sig ((t,y),(r,a))) *
      Real.exp (b lam sig ((t,v),(r,c))) =
      Real.exp (b lam sig ((t,v),(r,a))) *
      Real.exp (b lam sig ((t,y),(r,c))) := by
    rw [← Real.exp_add, ← Real.exp_add, he]
  have hp : 0 ≤ Real.exp (b lam sig ((t,v),(r,a))) *
      Real.exp (b lam sig ((t,y),(r,c))) := by positivity
  have hm := mul_le_mul_of_nonneg_right (sub_pos.mp hd).le hp
  unfold busemannBackwardDensity signedRecoveryIntegrand
  change AppendixC.green z r a t y hrt * _ * (AppendixC.green z r c t v hrt * _) ≤
    AppendixC.green z r a t v hrt * _ * (AppendixC.green z r c t y hrt * _)
  calc
    _ = (AppendixC.green z r a t y hrt * AppendixC.green z r c t v hrt) *
        (Real.exp (b lam sig ((t,y),(r,a))) * Real.exp (b lam sig ((t,v),(r,c)))) := by ring
    _ = (AppendixC.green z r a t y hrt * AppendixC.green z r c t v hrt) *
        (Real.exp (b lam sig ((t,v),(r,a))) * Real.exp (b lam sig ((t,y),(r,c)))) := by rw [hexp]
    _ ≤ _ := hm
    _ = _ := by ring

/-- The spatial ordering from `original_noise_busemann_spatial_slope_monotonicity`
 and `original_noise_busemann_additivity` orders actual backward density products. -/
theorem busemann_backward_density_slope_cross
    (z : GreensCDRP.NormalizedGreenFunction)
    (hz : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction z)
    (b : SignedCocycle) (lam mu : ℝ) (sig tau : BusemannSign)
    (r t : ℝ) (hrt : r < t)
    (ha : ∀ p q s : ℝ × ℝ, b lam sig (p,q) + b lam sig (q,s) = b lam sig (p,s))
    (hb : ∀ p q s : ℝ × ℝ, b mu tau (p,q) + b mu tau (q,s) = b mu tau (p,s))
    (v a c : ℝ)
    (horder : b lam sig ((r,a),(r,c)) ≤ b mu tau ((r,a),(r,c))) :
    busemannBackwardDensity z b mu tau r t hrt v a *
        busemannBackwardDensity z b lam sig r t hrt v c ≤
      busemannBackwardDensity z b lam sig r t hrt v a *
        busemannBackwardDensity z b mu tau r t hrt v c := by
  -- Additivity transfers spatial increment order to the profile products.
  have he : b mu tau ((t,v),(r,a)) + b lam sig ((t,v),(r,c)) ≤
      b lam sig ((t,v),(r,a)) + b mu tau ((t,v),(r,c)) := by
    have h₁ := ha (t,v) (r,a) (r,c)
    have h₂ := hb (t,v) (r,a) (r,c)
    linarith
  have hexp : Real.exp (b mu tau ((t,v),(r,a))) *
      Real.exp (b lam sig ((t,v),(r,c))) ≤
      Real.exp (b lam sig ((t,v),(r,a))) *
      Real.exp (b mu tau ((t,v),(r,c))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr he
  -- Rank one makes the common Green product nonnegative.
  have hp (w : ℝ) : 0 < AppendixC.green z r w t v hrt := by
    have h := hz 1 (by decide) r t hrt 1 (fun _ => v) (fun _ => w)
      (by intro i j hij; exact (ne_of_lt hij (Subsingleton.elim _ _)).elim)
      (by intro i j hij; exact (ne_of_lt hij (Subsingleton.elim _ _)).elim)
    change 0 < Matrix.det (Matrix.of (fun (_ : Fin 1) (_ : Fin 1) =>
      AppendixC.green z r w t v hrt)) at h
    rw [Matrix.det_fin_one] at h
    exact h
  have hm := mul_le_mul_of_nonneg_left hexp (mul_nonneg (hp a).le (hp c).le)
  unfold busemannBackwardDensity signedRecoveryIntegrand
  change AppendixC.green z r a t v hrt * _ * (AppendixC.green z r c t v hrt * _) ≤
    AppendixC.green z r a t v hrt * _ * (AppendixC.green z r c t v hrt * _)
  nlinarith only [hm]


open MeasureTheory Set ProbabilityTheory

-- The normalized Green field and the continuous cocycle give a continuous density.
private theorem backward_density_measurable (z : GreensCDRP.NormalizedGreenFunction)
    (b : SignedCocycle) (lam : ℝ) (sig : BusemannSign) (r t : ℝ) (hrt : r < t) (v : ℝ) :
    Measurable (busemannBackwardDensity z b lam sig r t hrt v) := by
  have hg : Continuous (fun w : ℝ => AppendixC.green z r w t v hrt) := by
    have hf : Continuous (fun w : ℝ => z (⟨(r, w, t, v), hrt.le⟩, (1 : ℝ))) := by
      apply z.continuous.comp
      fun_prop
    have hh : Continuous (fun w : ℝ => GreensCDRP.heat (t - r) (v - w)) := by
      unfold GreensCDRP.heat
      fun_prop
    exact hh.mul hf
  have hc : Continuous (fun w : ℝ => b lam sig ((t,v),(r,w))) := by
    apply (b lam sig).continuous.comp
    fun_prop
  exact (hg.mul (Real.continuous_exp.comp hc)).measurable

-- The rank-one determinant supplies positivity of the Green factor.
private theorem backward_density_nonneg (z : GreensCDRP.NormalizedGreenFunction)
    (hz : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction z)
    (b : SignedCocycle) (lam : ℝ) (sig : BusemannSign) (r t : ℝ) (hrt : r < t)
    (v w : ℝ) : 0 ≤ busemannBackwardDensity z b lam sig r t hrt v w := by
  have h := hz 1 (by decide) r t hrt 1 (fun _ => v) (fun _ => w)
    (by intro i j hij; exact (ne_of_lt hij (Subsingleton.elim _ _)).elim)
    (by intro i j hij; exact (ne_of_lt hij (Subsingleton.elim _ _)).elim)
  change 0 < Matrix.det (Matrix.of (fun (_ : Fin 1) (_ : Fin 1) =>
    AppendixC.green z r w t v hrt)) at h
  rw [Matrix.det_fin_one] at h
  change 0 ≤ AppendixC.green z r w t v hrt * Real.exp (b lam sig ((t,v),(r,w)))
  exact mul_nonneg h.le (Real.exp_pos _).le

-- Apply the accepted increasing-test theorem to the upper-ray indicator.
private theorem backward_kernel_cdf_of_cross
    (z : GreensCDRP.NormalizedGreenFunction)
    (hz : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction z)
    (b : SignedCocycle) (lam mu : ℝ) (sig tau : BusemannSign)
    (r t : ℝ) (hrt : r < t) (v y : ℝ) (Q R : ProbabilityMeasure ℝ)
    (hQ : is_busemann_backward_kernel z b lam sig r t hrt v Q)
    (hR : is_busemann_backward_kernel z b mu tau r t hrt y R)
    (hc : ∀ a c, a < c →
      busemannBackwardDensity z b mu tau r t hrt y a *
        busemannBackwardDensity z b lam sig r t hrt v c ≤
      busemannBackwardDensity z b lam sig r t hrt v a *
        busemannBackwardDensity z b mu tau r t hrt y c) (d : ℝ) :
    cdf R d ≤ cdf Q d := by
  let f : ℝ → ℝ := (Ioi d).indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator measurableSet_Ioi
  have hmono : Monotone f := by
    intro x y hxy
    by_cases hx : d < x
    · have hy : d < y := hx.trans_le hxy
      simp [f, hx, hy]
    · by_cases hy : d < y <;> simp [f, hx, hy]
  have hbound : ∃ C : ℝ, ∀ x, |f x| ≤ C := by
    refine ⟨1, fun x => ?_⟩
    by_cases hx : d < x <;> simp [f, hx]
  have h := (PathLaws.integral_monotone_le_of_density_cross_mul Q R
    (busemannBackwardDensity z b lam sig r t hrt v)
    (busemannBackwardDensity z b mu tau r t hrt y)
    ⟨backward_density_measurable z b lam sig r t hrt v,
      backward_density_nonneg z hz b lam sig r t hrt v, hQ.1⟩
    ⟨backward_density_measurable z b mu tau r t hrt y,
      backward_density_nonneg z hz b mu tau r t hrt y, hR.1⟩
    hQ.2 hR.2 hc f hf hmono hbound).2.2
  have hupper : Q.toMeasure.real (Ioi d) ≤ R.toMeasure.real (Ioi d) := by
    simpa only [f, integral_indicator_const (1 : ℝ) measurableSet_Ioi, smul_eq_mul, mul_one] using h
  rw [cdf_eq_real, cdf_eq_real]
  have hq := measureReal_add_measureReal_compl (μ := Q.toMeasure) (measurableSet_Iic : MeasurableSet (Iic d))
  have hr := measureReal_add_measureReal_compl (μ := R.toMeasure) (measurableSet_Iic : MeasurableSet (Iic d))
  simp only [compl_Iic, probReal_univ] at hq hr
  linarith


/-- The three forward inequalities from `original_noise_busemann_spatial_slope_monotonicity`,
with `original_noise_busemann_additivity`, order the CDFs of the four supplied
`is_busemann_backward_kernel` measures. No manuscript was checked; the scope is recorded
in `runs/KM-PROVE-KERNEL-COMPARISON/assessment.md`. -/
theorem busemann_backward_kernel_slope_cdf
    (z : GreensCDRP.NormalizedGreenFunction)
    (hz : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction z)
    (b : SignedCocycle) (lam mu : ℝ) (hlm : lam < mu) (r t : ℝ) (hrt : r < t)
    (ha : ∀ s : ℝ, ∀ sig : BusemannSign, s = lam ∨ s = mu →
      ∀ p q u : ℝ × ℝ, b s sig (p,q) + b s sig (q,u) = b s sig (p,u))
    (horder : lam < mu → ∀ a c : ℝ, a < c →
      b lam .minus ((r,a),(r,c)) ≤ b lam .plus ((r,a),(r,c)) ∧
      b lam .plus ((r,a),(r,c)) ≤ b mu .minus ((r,a),(r,c)) ∧
      b mu .minus ((r,a),(r,c)) ≤ b mu .plus ((r,a),(r,c)))
    (v : ℝ) (Qlm Qlp Qmm Qmp : ProbabilityMeasure ℝ)
    (hQlm : is_busemann_backward_kernel z b lam .minus r t hrt v Qlm)
    (hQlp : is_busemann_backward_kernel z b lam .plus r t hrt v Qlp)
    (hQmm : is_busemann_backward_kernel z b mu .minus r t hrt v Qmm)
    (hQmp : is_busemann_backward_kernel z b mu .plus r t hrt v Qmp)
    (d : ℝ) : cdf Qmp d ≤ cdf Qmm d ∧ cdf Qmm d ≤ cdf Qlp d ∧
      cdf Qlp d ≤ cdf Qlm d := by
  -- The cross-product inequalities apply to each adjacent signed pair.
  have hcross (s u : ℝ) (sig tau : BusemannSign)
      (hs : s = lam ∨ s = mu) (hu : u = lam ∨ u = mu)
      (ho : ∀ a c : ℝ, a < c → b s sig ((r,a),(r,c)) ≤ b u tau ((r,a),(r,c)))
      (Q R : ProbabilityMeasure ℝ)
      (hQ : is_busemann_backward_kernel z b s sig r t hrt v Q)
      (hR : is_busemann_backward_kernel z b u tau r t hrt v R) : cdf R d ≤ cdf Q d := by
    apply backward_kernel_cdf_of_cross z hz b s u sig tau r t hrt v v Q R hQ hR
    intro a c hac
    exact busemann_backward_density_slope_cross z hz b s u sig tau r t hrt
      (ha s sig hs) (ha u tau hu) v a c (ho a c hac)
  exact ⟨hcross mu mu .minus .plus (Or.inr rfl) (Or.inr rfl)
      (fun a c hac => (horder hlm a c hac).2.2) Qmm Qmp hQmm hQmp,
    hcross lam mu .plus .minus (Or.inl rfl) (Or.inr rfl)
      (fun a c hac => (horder hlm a c hac).2.1) Qlp Qmm hQlp hQmm,
    hcross lam lam .minus .plus (Or.inl rfl) (Or.inl rfl)
      (fun a c hac => (horder hlm a c hac).1) Qlm Qlp hQlm hQlp⟩

/-- The rank-two `GreensCDRP.HasStrictlyTotallyPositiveGreenFunction` determinant
and `original_noise_busemann_additivity` order the CDFs of supplied
`is_busemann_backward_kernel` measures at ordered terminal points. No manuscript was
checked; see `runs/KM-PROVE-KERNEL-COMPARISON/assessment.md`. -/
theorem busemann_backward_kernel_terminal_cdf
    (z : GreensCDRP.NormalizedGreenFunction)
    (hz : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction z)
    (b : SignedCocycle) (lam : ℝ) (sig : BusemannSign) (r t : ℝ) (hrt : r < t)
    (ha : ∀ p q u : ℝ × ℝ, b lam sig (p,q) + b lam sig (q,u) = b lam sig (p,u))
    (v y : ℝ) (hvy : v ≤ y) (Qv Qy : ProbabilityMeasure ℝ)
    (hQv : is_busemann_backward_kernel z b lam sig r t hrt v Qv)
    (hQy : is_busemann_backward_kernel z b lam sig r t hrt y Qy)
    (d : ℝ) : cdf Qy d ≤ cdf Qv d := by
  -- The Green determinant and additivity provide the cross-product inequality.
  apply backward_kernel_cdf_of_cross z hz b lam lam sig sig r t hrt v y Qv Qy hQv hQy
  intro a c hac
  exact busemann_backward_density_terminal_cross z hz b lam sig r t hrt ha v y a c hvy hac

end KPZErgodicity
