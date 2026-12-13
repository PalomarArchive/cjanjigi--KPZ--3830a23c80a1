module

public import KPZErgodicity.Frozen.AppendixC.Green
public import KPZErgodicity.Frozen.Main.ExtendedBusemann.SignedRecoveryIntegrand
public import GreensCDRP.Frozen.KMG.HasStrictlyTotallyPositiveGreenFunction
public import Mathlib.Order.Fin.Tuple
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! Deterministic ingredients for strict Green propagation. No manuscript was checked. -/

@[expose] public section

namespace KPZErgodicity

/-- Rank one of `GreensCDRP.HasStrictlyTotallyPositiveGreenFunction` gives a
positive Green kernel (`strict-green-propagation`). -/
theorem strict_green_positive (z : GreensCDRP.NormalizedGreenFunction)
    (hz : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction z)
    (r t : ℝ) (hrt : r < t) (u x : ℝ) :
    0 < AppendixC.green z r u t x hrt := by
  have h := hz 1 (by decide) r t hrt 1 (fun _ => x) (fun _ => u)
    (by intro i j hij; exact (ne_of_lt hij (Subsingleton.elim _ _)).elim)
    (by intro i j hij; exact (ne_of_lt hij (Subsingleton.elim _ _)).elim)
  change 0 < Matrix.det (Matrix.of (fun (_ : Fin 1) (_ : Fin 1) =>
    AppendixC.green z r u t x hrt)) at h
  rw [Matrix.det_fin_one] at h
  exact h

/-- Rank two of `GreensCDRP.HasStrictlyTotallyPositiveGreenFunction` gives the
strict Green determinant (`strict-green-propagation`). -/
theorem strict_green_determinant (z : GreensCDRP.NormalizedGreenFunction)
    (hz : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction z)
    (r t : ℝ) (hrt : r < t) (u v x y : ℝ) (huv : u < v) (hxy : x < y) :
    0 < AppendixC.green z r u t x hrt * AppendixC.green z r v t y hrt -
      AppendixC.green z r u t y hrt * AppendixC.green z r v t x hrt := by
  have h := hz 2 (by decide) r t hrt 1 ![x, y] ![u, v]
    (strictMono_vecEmpty.vecCons hxy) (strictMono_vecEmpty.vecCons huv)
  change 0 < Matrix.det (Matrix.of (fun (i j : Fin 2) =>
    AppendixC.green z r (![u, v] i) t (![x, y] j) hrt)) at h
  rw [Matrix.det_fin_two] at h
  exact h


open MeasureTheory

-- Continuity of the Green kernel in the integration coordinate.
private theorem green_continuous (z : GreensCDRP.NormalizedGreenFunction)
    (r t : ℝ) (hrt : r < t) (x : ℝ) :
    Continuous (fun u => AppendixC.green z r u t x hrt) := by
  have hf : Continuous (fun u : ℝ => z (⟨(r, u, t, x), hrt.le⟩, (1 : ℝ))) := by
    apply z.continuous.comp
    fun_prop
  have hh : Continuous (fun u : ℝ => GreensCDRP.heat (t - r) (x - u)) := by
    unfold GreensCDRP.heat
    fun_prop
  exact hh.mul hf

/-- `Continuous.div` and a strict profile pair produce an open rectangle of strict
profile order (`strict-green-propagation`). -/
theorem strict_profile_rectangle (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hgpos : ∀ u, 0 < g u) (a b : ℝ) (hab : a < b)
    (hstrict : f a / g a < f b / g b) :
    ∃ ε > 0, ∀ u v, |u - a| < ε → |v - b| < ε →
      u < v ∧ f u / g u < f v / g v := by
  have hr : Continuous (fun u => f u / g u) := hf.div hg (fun u => (hgpos u).ne')
  have ho : IsOpen {p : ℝ × ℝ | p.1 < p.2 ∧ f p.1 / g p.1 < f p.2 / g p.2} :=
    (isOpen_lt continuous_fst continuous_snd).inter
      (isOpen_lt (hr.comp continuous_fst) (hr.comp continuous_snd))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho (a,b) ⟨hab, hstrict⟩
  refine ⟨ε, hε, ?_⟩
  intro u v hu hv
  apply hball (show (u,v) ∈ Metric.ball (a,b) ε from ?_)
  simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq]
  exact max_lt hu hv


/-- `Integrable.mul_prod` and `integral_prod_mul` show the symmetrized determinant is integrable and its integral factors, from
four integrable kernel-profile products (`strict-green-propagation`). -/
theorem symmetrized_product_integral (A B C D : ℝ → ℝ)
    (hA : Integrable A) (hB : Integrable B) (hC : Integrable C) (hD : Integrable D) :
    Integrable (fun p : ℝ × ℝ =>
      (A p.1 * D p.2 - B p.1 * C p.2) -
        (C p.1 * B p.2 - D p.1 * A p.2)) (volume.prod volume) ∧
    (∫ p : ℝ × ℝ,
      (A p.1 * D p.2 - B p.1 * C p.2) -
        (C p.1 * B p.2 - D p.1 * A p.2) ∂(volume.prod volume)) =
      2 * ((∫ u, A u) * (∫ v, D v) - (∫ u, B u) * (∫ v, C v)) := by
  have hAD := hA.mul_prod hD
  have hBC := hB.mul_prod hC
  have hCB := hC.mul_prod hB
  have hDA := hD.mul_prod hA
  refine ⟨(hAD.sub hBC).sub (hCB.sub hDA), ?_⟩
  have h₁ := integral_sub (hAD.sub hBC) (hCB.sub hDA)
  have h₂ := integral_sub hAD hBC
  have h₃ := integral_sub hCB hDA
  simp only [Pi.sub_apply] at h₁
  rw [h₁, h₂, h₃]
  rw [integral_prod_mul, integral_prod_mul, integral_prod_mul, integral_prod_mul]
  ring


/-- Strict convolution of two profiles by the rank-one and rank-two Green
kernel `GreensCDRP.HasStrictlyTotallyPositiveGreenFunction`
(`strict-green-propagation`). -/
theorem strict_green_convolution (z : GreensCDRP.NormalizedGreenFunction)
    (hz : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction z)
    (r t : ℝ) (hrt : r < t) (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfpos : ∀ u, 0 < f u) (hgpos : ∀ u, 0 < g u)
    (hmono : Monotone (fun u => f u / g u))
    (hstrict : ∃ a b, a < b ∧ f a / g a < f b / g b)
    (x y : ℝ) (hxy : x < y)
    (hfx : Integrable (fun u => AppendixC.green z r u t x hrt * f u))
    (hgx : Integrable (fun u => AppendixC.green z r u t x hrt * g u))
    (hfy : Integrable (fun u => AppendixC.green z r u t y hrt * f u))
    (hgy : Integrable (fun u => AppendixC.green z r u t y hrt * g u)) :
    0 < (∫ u, AppendixC.green z r u t x hrt * f u) ∧
    0 < (∫ u, AppendixC.green z r u t x hrt * g u) ∧
    0 < (∫ u, AppendixC.green z r u t y hrt * f u) ∧
    0 < (∫ u, AppendixC.green z r u t y hrt * g u) ∧
    (∫ u, AppendixC.green z r u t x hrt * f u) /
      (∫ u, AppendixC.green z r u t x hrt * g u) <
    (∫ u, AppendixC.green z r u t y hrt * f u) /
      (∫ u, AppendixC.green z r u t y hrt * g u) := by
  let K : ℝ → ℝ → ℝ := fun q u => AppendixC.green z r u t q hrt
  have hk (q : ℝ) : Continuous (K q) := green_continuous z r t hrt q
  have hp (q u : ℝ) : 0 < K q u := strict_green_positive z hz r t hrt u q
  have hfp (q : ℝ) (hi : Integrable (fun u => K q u * f u)) :
      0 < ∫ u, K q u * f u := by
    apply integral_pos_of_integrable_nonneg_nonzero ((hk q).mul hf) hi
      (fun u => (mul_pos (hp q u) (hfpos u)).le)
    exact (mul_pos (hp q 0) (hfpos 0)).ne'
  have hgp (q : ℝ) (hi : Integrable (fun u => K q u * g u)) :
      0 < ∫ u, K q u * g u := by
    apply integral_pos_of_integrable_nonneg_nonzero ((hk q).mul hg) hi
      (fun u => (mul_pos (hp q u) (hgpos u)).le)
    exact (mul_pos (hp q 0) (hgpos 0)).ne'
  have hxF := hfp x hfx
  have hxG := hgp x hgx
  have hyF := hfp y hfy
  have hyG := hgp y hgy
  refine ⟨hxF, hxG, hyF, hyG, ?_⟩
  -- Integrability comes from the four actual Green-profile products.
  let H : ℝ × ℝ → ℝ := fun p =>
    (K x p.1 * K y p.2 - K y p.1 * K x p.2) *
      (f p.2 * g p.1 - f p.1 * g p.2)
  have hsym := symmetrized_product_integral (fun u => K x u * g u)
    (fun u => K y u * g u) (fun u => K x u * f u)
    (fun u => K y u * f u) hgx hgy hfx hfy
  have heq : H = fun p : ℝ × ℝ =>
      ((K x p.1 * g p.1) * (K y p.2 * f p.2) -
       (K y p.1 * g p.1) * (K x p.2 * f p.2)) -
      ((K x p.1 * f p.1) * (K y p.2 * g p.2) -
       (K y p.1 * f p.1) * (K x p.2 * g p.2)) := by
    funext p
    dsimp [H]
    ring
  have hH : Integrable H (volume.prod volume) := heq ▸ hsym.1
  -- Both determinants have the same sign, including on the diagonal.
  have hHnonneg : 0 ≤ H := by
    intro p
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · have hkdet := strict_green_determinant z hz r t hrt p.1 p.2 x y h hxy
      have hratio := (div_le_div_iff₀ (hgpos p.1) (hgpos p.2)).mp (hmono h.le)
      dsimp [H, K]
      exact mul_nonneg hkdet.le (sub_nonneg.mpr (by nlinarith only [hratio]))
    · simp [H, h]
    · have hkdet := strict_green_determinant z hz r t hrt p.2 p.1 x y h hxy
      have hratio := (div_le_div_iff₀ (hgpos p.2) (hgpos p.1)).mp (hmono h.le)
      dsimp [H, K]
      apply mul_nonneg_of_nonpos_of_nonpos
      · linarith only [hkdet]
      · linarith only [hratio]
  obtain ⟨a, b, hab, habstrict⟩ := hstrict
  obtain ⟨ε, hε, hrect⟩ := strict_profile_rectangle f g hf hg hgpos a b hab habstrict
  let R : Set (ℝ × ℝ) := Set.Ioo (a - ε) (a + ε) ×ˢ Set.Ioo (b - ε) (b + ε)
  have hRpos : 0 < (volume.prod volume) R := by
    apply IsOpen.measure_pos (volume.prod volume) (IsOpen.prod isOpen_Ioo isOpen_Ioo)
    refine ⟨(a,b), ?_⟩
    simp only [Set.mem_prod, Set.mem_Ioo]
    constructor <;> constructor <;> linarith
  have hRsub : R ⊆ Function.support H := by
    intro p hpR
    have hu : |p.1 - a| < ε := by
      apply abs_lt.mpr
      exact ⟨by linarith [hpR.1.1], by linarith [hpR.1.2]⟩
    have hv : |p.2 - b| < ε := by
      apply abs_lt.mpr
      exact ⟨by linarith [hpR.2.1], by linarith [hpR.2.2]⟩
    obtain ⟨huv, hstrictuv⟩ := hrect p.1 p.2 hu hv
    have hdet := strict_green_determinant z hz r t hrt p.1 p.2 x y huv hxy
    have hratio := (div_lt_div_iff₀ (hgpos p.1) (hgpos p.2)).mp hstrictuv
    change H p ≠ 0
    apply ne_of_gt
    dsimp [H, K]
    exact mul_pos hdet (sub_pos.mpr (by nlinarith only [hratio]))
  have hInt : 0 < ∫ p, H p ∂(volume.prod volume) := by
    apply (integral_pos_iff_support_of_nonneg hHnonneg hH).mpr
    exact lt_of_lt_of_le hRpos (measure_mono hRsub)
  have hfactor := hsym.2
  rw [← heq] at hfactor
  apply (div_lt_div_iff₀ hxG hyG).mpr
  nlinarith only [hInt, hfactor]


/-- Strict Green propagation applied to the actual `signedRecoveryIntegrand`
and its recovery identities (`strict-green-propagation`). -/
theorem strict_green_recovery (z : GreensCDRP.NormalizedGreenFunction)
    (hz : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction z)
    (b₁ b₀ : ContinuousCocycle) (s z₀ r t : ℝ) (hrt : r < t)
    (hmono : Monotone (fun u => Real.exp (b₁ ((s,z₀),(r,u))) /
      Real.exp (b₀ ((s,z₀),(r,u)))))
    (hstrict : ∃ a b, a < b ∧ Real.exp (b₁ ((s,z₀),(r,a))) /
      Real.exp (b₀ ((s,z₀),(r,a))) < Real.exp (b₁ ((s,z₀),(r,b))) /
      Real.exp (b₀ ((s,z₀),(r,b))))
    (x y : ℝ) (hxy : x < y)
    (h₁x : Integrable (signedRecoveryIntegrand z b₁ s z₀ r t x hrt))
    (h₀x : Integrable (signedRecoveryIntegrand z b₀ s z₀ r t x hrt))
    (h₁y : Integrable (signedRecoveryIntegrand z b₁ s z₀ r t y hrt))
    (h₀y : Integrable (signedRecoveryIntegrand z b₀ s z₀ r t y hrt))
    (hr₁x : (∫ u, signedRecoveryIntegrand z b₁ s z₀ r t x hrt u) =
      Real.exp (b₁ ((s,z₀),(t,x))))
    (hr₀x : (∫ u, signedRecoveryIntegrand z b₀ s z₀ r t x hrt u) =
      Real.exp (b₀ ((s,z₀),(t,x))))
    (hr₁y : (∫ u, signedRecoveryIntegrand z b₁ s z₀ r t y hrt u) =
      Real.exp (b₁ ((s,z₀),(t,y))))
    (hr₀y : (∫ u, signedRecoveryIntegrand z b₀ s z₀ r t y hrt u) =
      Real.exp (b₀ ((s,z₀),(t,y)))) :
    Real.exp (b₁ ((s,z₀),(t,x))) / Real.exp (b₀ ((s,z₀),(t,x))) <
      Real.exp (b₁ ((s,z₀),(t,y))) / Real.exp (b₀ ((s,z₀),(t,y))) := by
  have hc (b : ContinuousCocycle) :
      Continuous (fun u => Real.exp (b ((s,z₀),(r,u)))) := by
    apply Real.continuous_exp.comp
    apply b.continuous.comp
    fun_prop
  have h := strict_green_convolution z hz r t hrt
    (fun u => Real.exp (b₁ ((s,z₀),(r,u))))
    (fun u => Real.exp (b₀ ((s,z₀),(r,u)))) (hc b₁) (hc b₀)
    (fun _ => Real.exp_pos _) (fun _ => Real.exp_pos _) hmono hstrict x y hxy
    h₁x h₀x h₁y h₀y
  have hcmp := h.2.2.2.2
  change (∫ u, signedRecoveryIntegrand z b₁ s z₀ r t x hrt u) /
      (∫ u, signedRecoveryIntegrand z b₀ s z₀ r t x hrt u) <
    (∫ u, signedRecoveryIntegrand z b₁ s z₀ r t y hrt u) /
      (∫ u, signedRecoveryIntegrand z b₀ s z₀ r t y hrt u) at hcmp
  rw [hr₁x, hr₀x, hr₁y, hr₀y] at hcmp
  exact hcmp

end KPZErgodicity
