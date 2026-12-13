module

public import GreensCDRP.Frozen.Assumptions.NoiseCompatible
public import GreensCDRP.Frozen.Assumptions.WalshIntegral
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Walsh.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
import GreensCDRP.MeasureTheory.L2Sections
import GreensCDRP.Walsh.ElementaryMoment
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# W15: the moment inequality, sequence form

Interface of helper item W15 (Run 035 plan, revision 2.1, §4.2, row W15; the shape
`eLpNorm_walsh_sq_le_of_tendsto` of `runs/035/reviews/fprobe/fprobe4.lean.txt`, L1-T6, which
replaces a definition of Chen–Dalang's `𝒫_p` by an explicit approximating sequence).

* **The triangle inequality for the `M, p` norm** (Run 047 Mathlib-semantics review, note N-3):
  for real `p ≥ 1` and `X, Y ∈ L²(ℙ ⊗ dr dz)`,
  `‖X + Y‖_{M,p} ≤ ‖X‖_{M,p} + ‖Y‖_{M,p}`, written with `‖·‖_{M,p} = (walshMNormSq P p ·)^{1/2}`.
  It is the mixed-norm triangle inequality on `L²(dr dz; L^p(ℙ))`, which Mathlib does not have.
* **The moment inequality.** Let `W` be a white noise, `G` a filtration compatible with `W` from
  `s`, `J` a Walsh integral and `p ≥ 2` real. If `X ∈ 𝒫₂` is the limit, in the `M, p` norm, of
  finite sums `X_n` of elementary integrands with coefficients in `L^p(ℙ)`, then
  `‖J(X)‖²_{L^p} ≤ (p - 1) γ_p² ‖X‖²_{M,p}`, with `γ_p = ‖N(0,1)‖_{L^p}`, in `ℝ≥0∞`.

Proof of the second: W14 for each `X_n`; `‖·‖_{M,2} ≤ ‖·‖_{M,p}` (D0) and the identity
`‖·‖²_{M,2} = ‖·‖²_{L²(ℙ ⊗ dr dz)}` (X2a (ii)) give `X_n → X` in `L²`, so `J(X_n) → J(X)` in
`L²(ℙ)`; then an almost surely convergent subsequence, Fatou's lemma for `‖·‖_{L^p}`, and the
triangle inequality for `‖X_n‖_{M,p}`. Its consumer is X4b, which may also use the triangle
inequality.
-/

public section

namespace GreensCDRP

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

/-- W15, the triangle inequality for the `M, p` norm: for real `p ≥ 1`,
`‖X + Y‖_{M,p} ≤ ‖X‖_{M,p} + ‖Y‖_{M,p}`, where `‖X‖_{M,p} = (walshMNormSq P p X)^{1/2}`. -/
theorem walshMNormSq_add_rpow_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (p : ℝ) (hp : 1 ≤ p) (X Y : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) :
    walshMNormSq P (ENNReal.ofReal p) (X + Y) ^ (1 / 2 : ℝ) ≤
      walshMNormSq P (ENNReal.ofReal p) X ^ (1 / 2 : ℝ) +
        walshMNormSq P (ENNReal.ofReal p) Y ^ (1 / 2 : ℝ) := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  let a : ℝ × ℝ → ℝ≥0∞ := fun q =>
    eLpNorm (fun ω => (X : Ω × (ℝ × ℝ) → ℝ) (ω, q)) (ENNReal.ofReal p) P
  let b : ℝ × ℝ → ℝ≥0∞ := fun q =>
    eLpNorm (fun ω => (Y : Ω × (ℝ × ℝ) → ℝ) (ω, q)) (ENNReal.ofReal p) P
  have ha : Measurable a := measurable_eLpNorm_walshSection P ENNReal.ofReal_ne_top X
  have hb : Measurable b := measurable_eLpNorm_walshSection P ENNReal.ofReal_ne_top Y
  have hXY : walshMNormSq P (ENNReal.ofReal p) (X + Y) ≤
      ∫⁻ q, (a + b) q ^ (2 : ℝ) ∂(volume : Measure (ℝ × ℝ)) := by
    rw [walshMNormSq_congr_ae P _ (X + Y)
      (fun z => (X : Ω × (ℝ × ℝ) → ℝ) z + (Y : Ω × (ℝ × ℝ) → ℝ) z) (Lp.coeFn_add X Y)]
    refine lintegral_mono fun q => ?_
    rw [ENNReal.rpow_two]
    gcongr
    exact eLpNorm_add_le hp1
  have hXa : walshMNormSq P (ENNReal.ofReal p) X =
      ∫⁻ q, a q ^ (2 : ℝ) ∂(volume : Measure (ℝ × ℝ)) := by
    simp_rw [ENNReal.rpow_two]
    rfl
  have hYb : walshMNormSq P (ENNReal.ofReal p) Y =
      ∫⁻ q, b q ^ (2 : ℝ) ∂(volume : Measure (ℝ × ℝ)) := by
    simp_rw [ENNReal.rpow_two]
    rfl
  rw [hXa, hYb]
  exact (ENNReal.rpow_le_rpow hXY (by norm_num)).trans
    (ENNReal.lintegral_Lp_add_le ha.aemeasurable hb.aemeasurable one_le_two)

/-- W15, the moment inequality in sequence form: for a white noise `W`, a filtration `G`
compatible with `W` from `s`, a Walsh integral `J` and a real `p ≥ 2`, if finite sums `X_n` of
elementary integrands with coefficients in `L^p(ℙ)` converge to `X ∈ 𝒫₂` in the `M, p` norm,
then `‖J(X)‖²_{L^p} ≤ (p - 1) ‖N(0,1)‖²_{L^p} ‖X‖²_{M,p}`. -/
theorem eLpNorm_walshIntegral_sq_le_of_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (s : ℝ) (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω)
    (hG : IsNoiseCompatible P W s G) (J : walshDomain P s G →ₗᵢ[ℝ] Lp ℝ 2 P)
    (hJ : IsWalshIntegral P W s G J) (p : ℝ) (hp : 2 ≤ p) (X : walshDomain P s G)
    (Xn : ℕ → Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))
    (hXn : ∀ n, Xn n ∈ Submodule.span ℝ (walshElementaryIntegrands P s G (ENNReal.ofReal p)))
    (hconv : Tendsto (fun n => walshMNormSq P (ENNReal.ofReal p)
      (Xn n - (X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))))) atTop (𝓝 0)) :
    eLpNorm (J X : Ω → ℝ) (ENNReal.ofReal p) P ^ 2 ≤
      ENNReal.ofReal (p - 1) * eLpNorm (fun u : ℝ => u) (ENNReal.ofReal p) (gaussianReal 0 1) ^ 2 *
        walshMNormSq P (ENNReal.ofReal p) X := by
  set C : ℝ≥0∞ := ENNReal.ofReal (p - 1) *
    eLpNorm (fun u : ℝ => u) (ENNReal.ofReal p) (gaussianReal 0 1) ^ 2 with hC
  set M : ℝ≥0∞ := walshMNormSq P (ENNReal.ofReal p) X with hM
  have hq2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal hp
  have hCtop : C ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top
    (memLp_id_gaussianReal' (ENNReal.ofReal p) ENNReal.ofReal_ne_top).eLpNorm_lt_top.ne)
  let Y : ℕ → walshDomain P s G := fun n =>
    ⟨Xn n, span_walshElementarySet_le_walshDomain_of_two_le P s G hq2 (hXn n)⟩
  -- The approximants satisfy the inequality (W14).
  have h14 : ∀ n, eLpNorm (J (Y n) : Ω → ℝ) (ENNReal.ofReal p) P ^ 2 ≤
      C * walshMNormSq P (ENNReal.ofReal p) (Xn n) := fun n =>
    eLpNorm_walshIntegral_sq_le_of_mem_span P W hW s G hG J hJ p hp (Y n) (hXn n)
  -- `X_n → X` in `L²(ℙ ⊗ dr dz)`, so `J(X_n) → J(X)` in `L²(ℙ)`.
  have hM2 : Tendsto (fun n => walshMNormSq P 2
      (Xn n - (X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv (fun _ => zero_le)
      fun _ => walshMNormSq_mono_exponent P hq2 _
  have hL2 : Tendsto (fun n => eLpNorm
      ((Xn n - (X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))) : Ω × (ℝ × ℝ) → ℝ) 2
        (P.prod (volume : Measure (ℝ × ℝ)))) atTop (𝓝 0) := by
    have h := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp hM2
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h
    refine h.congr fun n => ?_
    rw [Function.comp_apply, walshMNormSq_eq, lintegral_eLpNorm_section_sq, ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul]
    norm_num
    exact eLpNorm_congr_ae (Lp.coeFn_sub _ _)
  have hXnX : Tendsto Xn atTop (𝓝 (X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    exact hL2
  have hJY : Tendsto (fun n => J (Y n)) atTop (𝓝 (J X)) :=
    (J.continuous.tendsto X).comp (tendsto_subtype_rng.2 hXnX)
  -- An almost surely convergent subsequence, and Fatou's lemma.
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hJY).exists_seq_tendsto_ae
  have hFatou := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := ENNReal.ofReal p)
    (fun i => Lp.aestronglyMeasurable (J (Y (ns i)))) (J X : Ω → ℝ) (Lp.aestronglyMeasurable _)
    hae
  -- The bound along the subsequence, with the triangle inequality for `‖X_n‖_{M,p}`.
  have hab : ∀ i, eLpNorm (J (Y (ns i)) : Ω → ℝ) (ENNReal.ofReal p) P ≤
      C ^ (1 / 2 : ℝ) * (M ^ (1 / 2 : ℝ) + walshMNormSq P (ENNReal.ofReal p)
        (Xn (ns i) - (X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))) ^ (1 / 2 : ℝ)) := by
    intro i
    have htri := walshMNormSq_add_rpow_le P p (by linarith) (X : Lp ℝ 2 _)
      (Xn (ns i) - (X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))))
    rw [add_sub_cancel] at htri
    calc eLpNorm (J (Y (ns i)) : Ω → ℝ) (ENNReal.ofReal p) P
        = (eLpNorm (J (Y (ns i)) : Ω → ℝ) (ENNReal.ofReal p) P ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
          norm_num
      _ ≤ (C * walshMNormSq P (ENNReal.ofReal p) (Xn (ns i))) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow (h14 _) (by norm_num)
      _ = C ^ (1 / 2 : ℝ) * walshMNormSq P (ENNReal.ofReal p) (Xn (ns i)) ^ (1 / 2 : ℝ) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
      _ ≤ _ := by gcongr
  have hb : Tendsto (fun i => C ^ (1 / 2 : ℝ) * (M ^ (1 / 2 : ℝ) +
      walshMNormSq P (ENNReal.ofReal p)
        (Xn (ns i) - (X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))) ^ (1 / 2 : ℝ)))
      atTop (𝓝 (C ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ))) := by
    have h0 := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp
      (hconv.comp hns.tendsto_atTop)
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h0
    have h1 := (tendsto_const_nhds (x := M ^ (1 / 2 : ℝ))).add h0
    rw [add_zero] at h1
    exact ENNReal.Tendsto.const_mul h1
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hCtop))
  have hlim : eLpNorm (J X : Ω → ℝ) (ENNReal.ofReal p) P ≤
      C ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ) :=
    hFatou.trans ((liminf_le_liminf (Eventually.of_forall hab)).trans_eq hb.liminf_eq)
  calc eLpNorm (J X : Ω → ℝ) (ENNReal.ofReal p) P ^ 2
      ≤ (C ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = C * M := by
      rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast (M ^ (1 / 2 : ℝ)),
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      norm_num

end GreensCDRP

end
