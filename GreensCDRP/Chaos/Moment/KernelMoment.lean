module

public import GreensCDRP.Walsh.MomentInequality
public import GreensCDRP.MeasureTheory.MomentNorm

/-!
# Walsh kernel estimates for CDRP moments

The section estimate and deterministic kernel integration shared by
`lem:xymoment`, `lem:thmoment`, and `prop:nogapbd` (amended L15).
-/

@[expose] public section

namespace GreensCDRP.Chaos.Moment

open MeasureTheory
open scoped ENNReal

/-- The moment bound for a Walsh integral whose integrand has sections `c(q) (1 + V(q))`:
W15, the section norms through a bound `D` on the `p`-th moments where `c ≠ 0`, and a bound
on `∫ c²`. Auxiliary step for lem:thmoment. -/
lemma moment_le_of_kernel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (G : (r : ℝ) → 0 ≤ r → MeasurableSpace Ω)
    (hG : IsNoiseCompatible P W 0 G) (J : walshDomain P 0 G →ₗᵢ[ℝ] Lp ℝ 2 P)
    (hJ : IsWalshIntegral P W 0 G J) (p : ℝ) (hp : 2 ≤ p) (V : ℝ → ℝ → Lp ℝ 2 P)
    (D : ℝ≥0∞) (Δ : walshDomain P 0 G) (A : ℕ → Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))
    (hA : ∀ n, A n ∈ Submodule.span ℝ (walshElementaryIntegrands P 0 G (ENNReal.ofReal p)))
    (hAc : Filter.Tendsto (fun n => walshMNormSq P (ENNReal.ofReal p)
      (A n - (Δ : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))))) Filter.atTop (nhds 0))
    (c : ℝ × ℝ → ℝ) (hmc : Measurable c)
    (hsec : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)),
      (fun ω => ((Δ : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) :
        Ω × (ℝ × ℝ) → ℝ) (ω, q)) =ᵐ[P] fun ω => c q * (1 + V q.1 q.2 ω))
    (hD : ∀ q : ℝ × ℝ, c q ≠ 0 →
      eLpNorm (fun ω => 1 + V q.1 q.2 ω) (ENNReal.ofReal p) P ^ p ≤ D)
    (B : ℝ) (hB : ∫⁻ q, ENNReal.ofReal (c q ^ 2) ∂(volume : Measure (ℝ × ℝ)) ≤
      ENNReal.ofReal B) :
    eLpNorm (J Δ : Ω → ℝ) (ENNReal.ofReal p) P ^ p ≤
      (ENNReal.ofReal (p - 1) * eLpNorm (fun u : ℝ => u) (ENNReal.ofReal p)
        (ProbabilityTheory.gaussianReal 0 1) ^ 2) ^ (p / 2) *
        (ENNReal.ofReal B ^ (p / 2) * D) := by
  have hp0 : 0 < p := by linarith
  -- BDG applies to the supplied elementary approximants.
  have hW15 := eLpNorm_walshIntegral_sq_le_of_tendsto P W hW 0 G hG J hJ p hp Δ A hA hAc
  -- Bound each section by the same moment envelope, including infinite values.
  have hpt : ∀ q : ℝ × ℝ,
      eLpNorm (fun ω => c q * (1 + V q.1 q.2 ω)) (ENNReal.ofReal p) P ^ 2 ≤
        ENNReal.ofReal (c q ^ 2) * D ^ (2 / p) := by
    intro q
    have hsm : eLpNorm (fun ω => c q * (1 + V q.1 q.2 ω)) (ENNReal.ofReal p) P =
        ‖c q‖ₑ * eLpNorm (fun ω => 1 + V q.1 q.2 ω) (ENNReal.ofReal p) P :=
      eLpNorm_const_smul (c q) (fun ω => 1 + V q.1 q.2 ω) _ P
    have hc2 : ‖c q‖ₑ ^ 2 = ENNReal.ofReal (c q ^ 2) := by
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [hsm, mul_pow, hc2]
    by_cases hq : c q = 0
    · simp only [hq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        ENNReal.ofReal_zero, zero_mul, le_refl]
    · gcongr
      calc eLpNorm (fun ω => 1 + V q.1 q.2 ω) (ENNReal.ofReal p) P ^ 2
          = (eLpNorm (fun ω => 1 + V q.1 q.2 ω) (ENNReal.ofReal p) P ^ p) ^ (2 / p) := by
            rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
            congr 1
            field_simp
            norm_num
        _ ≤ D ^ (2 / p) := ENNReal.rpow_le_rpow (hD q hq) (by positivity)
  -- Integrate the section estimate and extract the deterministic squared kernel.
  have hM : walshMNormSq P (ENNReal.ofReal p) (Δ : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) ≤
      ENNReal.ofReal B * D ^ (2 / p) := by
    rw [walshMNormSq_eq]
    calc ∫⁻ q, eLpNorm (fun ω => ((Δ : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) :
          Ω × (ℝ × ℝ) → ℝ) (ω, q)) (ENNReal.ofReal p) P ^ 2 ∂(volume : Measure (ℝ × ℝ))
        = ∫⁻ q, eLpNorm (fun ω => c q * (1 + V q.1 q.2 ω)) (ENNReal.ofReal p) P ^ 2
            ∂(volume : Measure (ℝ × ℝ)) := by
          refine lintegral_congr_ae ?_
          filter_upwards [hsec] with q hq
          rw [eLpNorm_congr_ae hq]
      _ ≤ ∫⁻ q, ENNReal.ofReal (c q ^ 2) * D ^ (2 / p) ∂(volume : Measure (ℝ × ℝ)) :=
          lintegral_mono hpt
      _ = (∫⁻ q, ENNReal.ofReal (c q ^ 2) ∂(volume : Measure (ℝ × ℝ))) * D ^ (2 / p) :=
          lintegral_mul_const _ (hmc.pow_const 2).ennreal_ofReal
      _ ≤ ENNReal.ofReal B * D ^ (2 / p) := by gcongr
  -- Raise the squared estimate to p/2 and recover the original moment envelope.
  calc eLpNorm (J Δ : Ω → ℝ) (ENNReal.ofReal p) P ^ p
      = (eLpNorm (J Δ : Ω → ℝ) (ENNReal.ofReal p) P ^ 2) ^ (p / 2) := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        congr 1
        push_cast
        ring
    _ ≤ ((ENNReal.ofReal (p - 1) * eLpNorm (fun u : ℝ => u) (ENNReal.ofReal p)
          (ProbabilityTheory.gaussianReal 0 1) ^ 2) * (ENNReal.ofReal B * D ^ (2 / p))) ^
          (p / 2) := by
        gcongr
        exact hW15.trans (by gcongr)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ (ENNReal.ofReal B * D ^ (2 / p)) (by positivity),
          ENNReal.mul_rpow_of_nonneg (ENNReal.ofReal B) _ (by positivity), ← ENNReal.rpow_mul,
          show 2 / p * (p / 2) = 1 by field_simp, ENNReal.rpow_one]

/-- A difference equal to `β Y` in `L²` has positive absolute moment
`|β|^p ‖Y‖_p^p` (lem:thmoment). -/
lemma lintegral_sub_rpow_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (a b Y : Lp ℝ 2 P) (β : ℝ) (h1 : a - b = β • Y) {p : ℝ} (hp0 : 0 < p) :
    (∫⁻ ω, ENNReal.ofReal |a ω - b ω| ^ p ∂P) =
      ‖β‖ₑ ^ p * eLpNorm (Y : Ω → ℝ) (ENNReal.ofReal p) P ^ p := by
  have hdiff : (fun ω => (a : Ω → ℝ) ω - (b : Ω → ℝ) ω) =ᵐ[P] fun ω => β * (Y : Ω → ℝ) ω := by
    filter_upwards [Lp.coeFn_sub a b, Lp.coeFn_smul β Y] with ω h1' h2'
    rw [← Pi.sub_apply, ← h1', h1, h2']
    rfl
  rw [lintegral_ofReal_abs_rpow_eq_eLpNorm P (f := fun ω => (a : Ω → ℝ) ω - (b : Ω → ℝ) ω)
    ((Lp.aestronglyMeasurable a).sub (Lp.aestronglyMeasurable b)) hp0,
    eLpNorm_congr_ae hdiff, show (fun ω => β * (Y : Ω → ℝ) ω) = β • (Y : Ω → ℝ) from rfl,
    eLpNorm_const_smul, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]

end GreensCDRP.Chaos.Moment

end
