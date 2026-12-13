module

public import GreensCDRP.Polymer.InteriorGreenTest
public import GreensCDRP.Convergence.ICMGaussianDominated
import Mathlib.Tactic

/-! Local domination for endpoint integrals in `thm:polyreg(iii)`. -/

@[expose] public section

namespace GreensCDRP

open MeasureTheory Set Filter Topology

/-- The full-gap Green kernel has a uniform Gaussian envelope on a parameter box,
as used for endpoint integration in `thm:polyreg(iii)`. -/
theorem exists_m2m_green_gap_envelope (z : NormalizedGreenFunction)
    (T B K δ : ℝ) (hT : 0 < T) (hK : 0 < K) (hδ : 0 < δ)
    (hgr : ∃ C : ℝ, 0 < C ∧ ∀ (s y t x β : ℝ) (h : s ≤ t),
      s ∈ Icc (-T) T → t ∈ Icc (-T) T → β ∈ Icc (-B) B →
      |normalizedGreen z β s y t x h| ≤ C * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ))) :
    ∃ D : ℝ, 0 < D ∧ ∀ (s t β y a : ℝ) (h : s < t),
      s ∈ Icc (-T) T → t ∈ Icc (-T) T → β ∈ Icc (-B) B →
      y ∈ Icc (-K) K → δ ≤ t - s →
      |greenFunction z β s y t a h| ≤ D * Real.exp (-(a ^ 2 / (16 * T))) ∧
      |greenFunction z β s a t y h| ≤ D * Real.exp (-(a ^ 2 / (16 * T))) := by
  exact exists_green_gap_envelope z T B K δ hT hK hδ hgr

/-- Local Gaussian domination transfers pointwise parameter continuity through a fixed
ICM integral in `thm:polyreg(iii)`. -/
theorem continuous_icm_integral_of_local_gaussian_envelope
    {S : Type*} [TopologicalSpace S] [FirstCountableTopology S]
    (μ : ↥icm) (F : S → ℝ → ℝ)
    (hmeas : ∀ p, Measurable (F p))
    (hcont : ∀ u, Continuous (fun p => F p u))
    (hlocal : ∀ p, ∃ b C : ℝ, 0 < b ∧ 0 ≤ C ∧
      ∀ᶠ q in 𝓝 p, ∀ u, |F q u| ≤
        C * ((1 + |u| ^ (4 : ℝ)) * Real.exp (-(b * u ^ 2)))) :
    (∀ p, Integrable (F p) μ.1) ∧ Continuous (fun p => ∫ u, F p u ∂μ.1) := by
  classical
  -- At each point the local envelope also bounds the limiting integrand.
  have hint (p : S) : Integrable (F p) μ.1 := by
    obtain ⟨b, C, hb, hC, hbound⟩ := hlocal p
    have hp := mem_of_mem_nhds hbound
    exact (tendsto_icm_integral_of_gaussian_envelope μ
      (fun _ : ℕ => F p) (F p) b C hb hC (fun _ => hmeas p) (hmeas p)
      (fun _ => hp) (fun _ => tendsto_const_nhds)).2.1
  refine ⟨hint, continuous_iff_seqContinuous.mpr ?_⟩
  intro pn p hp
  obtain ⟨b, C, hb, hC, hbound⟩ := hlocal p
  have hboundp := mem_of_mem_nhds hbound
  have hev := hp.eventually hbound
  -- Replace the finitely many terms outside the local envelope by the limit.
  let fn (n : ℕ) (u : ℝ) :=
    if ∀ v, |F (pn n) v| ≤ C * ((1 + |v| ^ (4 : ℝ)) * Real.exp (-(b * v ^ 2)))
    then F (pn n) u else F p u
  have heq : ∀ᶠ n in atTop, fn n = F (pn n) := by
    filter_upwards [hev] with n hn
    exact funext (fun u => ite_eq_left hn)
  have hfn (n : ℕ) : Measurable (fn n) := by
    dsimp only [fn]
    split_ifs
    · exact hmeas (pn n)
    · exact hmeas p
  have hfn_bound (n : ℕ) (u : ℝ) : |fn n u| ≤
      C * ((1 + |u| ^ (4 : ℝ)) * Real.exp (-(b * u ^ 2))) := by
    dsimp only [fn]
    split_ifs with hn
    · exact hn u
    · exact hboundp u
  have hfn_lim (u : ℝ) : Tendsto (fun n => fn n u) atTop (𝓝 (F p u)) :=
    ((hcont u).tendsto p |>.comp hp).congr'
      (heq.mono (fun _ hn => congrFun hn u |>.symm))
  have hlim := (tendsto_icm_integral_of_gaussian_envelope μ fn (F p)
    b C hb hC hfn (hmeas p) hfn_bound hfn_lim).2.2
  exact hlim.congr' (heq.mono (fun _ hn =>
    congrArg (fun g : ℝ → ℝ => ∫ u, g u ∂μ.1) hn))

/-- A bounded multiple of the full-gap Green kernel admits local ICM domination
in either endpoint orientation, as used in `thm:polyreg(iii)`. -/
theorem continuous_icm_integral_of_green_bound
    {S : Type*} [TopologicalSpace S] [FirstCountableTopology S]
    (z : NormalizedGreenFunction)
    (hgr : ∀ (T B : ℝ), 1 < T → 1 < B → ∃ C : ℝ, 0 < C ∧
      ∀ (s y t x β : ℝ) (h : s ≤ t), s ∈ Icc (-T) T → t ∈ Icc (-T) T →
        β ∈ Icc (-B) B → |normalizedGreen z β s y t x h| ≤
          C * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)))
    (μ : ↥icm) (s t β x : S → ℝ) (hs : Continuous s) (ht : Continuous t)
    (hβ : Continuous β) (hx : Continuous x) (hgap : ∀ p, s p < t p)
    (forward : Bool) (F : S → ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hmeas : ∀ p, Measurable (F p)) (hcont : ∀ u, Continuous (fun p => F p u))
    (hbound : ∀ p u, |F p u| ≤ M * |if forward then
      greenFunction z (β p) (s p) (x p) (t p) u (hgap p) else
      greenFunction z (β p) (s p) u (t p) (x p) (hgap p)|) :
    (∀ p, Integrable (F p) μ.1) ∧ Continuous (fun p => ∫ u, F p u ∂μ.1) := by
  apply continuous_icm_integral_of_local_gaussian_envelope μ F hmeas hcont
  intro p
  let T := |s p| + |t p| + 2
  let B := |β p| + 2
  let K := |x p| + 1
  let δ := (t p - s p) / 2
  have hT : 1 < T := by dsimp [T]; linarith only [abs_nonneg (s p), abs_nonneg (t p)]
  have hB : 1 < B := by dsimp [B]; linarith only [abs_nonneg (β p)]
  have hK : 0 < K := by dsimp [K]; positivity
  have hδ : 0 < δ := half_pos (sub_pos.mpr (hgap p))
  obtain ⟨D, hD, henv⟩ := exists_green_gap_envelope z T B K δ
    (zero_lt_one.trans hT) hK hδ (hgr T B hT hB)
  have hsT : |s p| < T := by dsimp [T]; linarith only [abs_nonneg (t p)]
  have htT : |t p| < T := by dsimp [T]; linarith only [abs_nonneg (s p)]
  have hβB : |β p| < B := by dsimp [B]; linarith
  have hxK : |x p| < K := by dsimp [K]; linarith
  have hd : δ < t p - s p := by dsimp [δ]; linarith only [sub_pos.mpr (hgap p)]
  refine ⟨1 / (16 * T), M * D, by exact one_div_pos.mpr (mul_pos (by norm_num) (zero_lt_one.trans hT)), mul_nonneg hM hD.le, ?_⟩
  filter_upwards [(hs.abs.continuousAt.eventually_lt_const hsT),
    (ht.abs.continuousAt.eventually_lt_const htT),
    (hβ.abs.continuousAt.eventually_lt_const hβB),
    (hx.abs.continuousAt.eventually_lt_const hxK),
    ((ht.sub hs).continuousAt.eventually_const_lt hd)] with q hsq htq hbq hxq hdq
  intro u
  have he := henv (s q) (t q) (β q) (x q) u (hgap q)
    (abs_le.mp hsq.le) (abs_le.mp htq.le) (abs_le.mp hbq.le)
    (abs_le.mp hxq.le) hdq.le
  have hg : |if forward then greenFunction z (β q) (s q) (x q) (t q) u (hgap q)
      else greenFunction z (β q) (s q) u (t q) (x q) (hgap q)| ≤
      D * Real.exp (-(u ^ 2 / (16 * T))) := by
    cases forward
    · exact he.2
    · exact he.1
  calc
    |F q u| ≤ M * (D * Real.exp (-(u ^ 2 / (16 * T)))) :=
      (hbound q u).trans (mul_le_mul_of_nonneg_left hg hM)
    _ = (M * D) * Real.exp (-((1 / (16 * T)) * u ^ 2)) := by
      rw [show u ^ 2 / (16 * T) = (1 / (16 * T)) * u ^ 2 by ring]
      ring
    _ ≤ (M * D) * ((1 + |u| ^ (4 : ℝ)) * Real.exp (-((1 / (16 * T)) * u ^ 2))) := by
      have hp : (1 : ℝ) ≤ 1 + |u| ^ (4 : ℝ) :=
        le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg u) 4)
      have he := mul_le_mul_of_nonneg_right hp
        (Real.exp_pos (-((1 / (16 * T)) * u ^ 2))).le
      exact mul_le_mul_of_nonneg_left (by simpa only [one_mul] using he)
        (mul_nonneg hM hD.le)

end GreensCDRP

end
