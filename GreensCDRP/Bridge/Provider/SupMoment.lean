module

public import PathLaws.Markov.Provider.MaximumMoment
public import PathLaws.Frozen.Assumptions.BrownianBridgeLaw
public import GreensCDRP.Polymer.PathLaw
public import GaussianAnalysis.Probability.GaussianAbsoluteMoments
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.ProperSpace.Real
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Prokhorov

@[expose] public section

namespace GreensCDRP

open MeasureTheory ProbabilityTheory Set PathLaws
open scoped NNReal

/-- In `lem:BBest`, the affine bridge is bounded by the Brownian maximum,
the terminal value, and its two deterministic endpoint terms. -/
theorem brownianBridgePath_norm_le {s t : ℝ} (h : s < t) (y x : ℝ)
    (w : C(ℝ≥0, ℝ)) (T : ℝ≥0) (hT : (T : ℝ) = t - s) :
    ‖brownianBridgePath h y x w‖ ≤
      ‖w.restrict (Icc 0 T)‖ +
        |w T| + |y| + |x - y| := by
  have hTeq : (⟨t - s, sub_nonneg.mpr h.le⟩ : ℝ≥0) = T := by
    apply NNReal.eq
    simpa only [NNReal.toReal] using hT.symm
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro u
  -- The elapsed fraction stays between zero and one.
  have ha : 0 ≤ (u.1 - s) / (t - s) :=
    div_nonneg (sub_nonneg.mpr u.2.1) (sub_pos.mpr h).le
  have hb : (u.1 - s) / (t - s) ≤ 1 :=
    (div_le_one (sub_pos.mpr h)).mpr (sub_le_sub_right u.2.2 s)
  have hu : (⟨u.1 - s, sub_nonneg.mpr u.2.1⟩ : ℝ≥0) ∈ Icc 0 T := by
    constructor
    · exact bot_le
    · change u.1 - s ≤ (T : ℝ)
      rw [hT]
      exact sub_le_sub_right u.2.2 s
  -- Each Brownian coordinate is dominated by the restricted path norm.
  have hw : |w ⟨u.1 - s, sub_nonneg.mpr u.2.1⟩| ≤ ‖w.restrict (Icc 0 T)‖ := by
    exact (w.restrict (Icc 0 T)).norm_coe_le_norm ⟨_, hu⟩
  change |w ⟨u.1 - s, sub_nonneg.mpr u.2.1⟩ -
      (u.1 - s) / (t - s) * w ⟨t-s, sub_nonneg.mpr h.le⟩ +
      y + (u.1 - s) / (t - s) * (x - y)| ≤ _
  rw [hTeq]
  calc
    _ ≤ |w ⟨u.1 - s, sub_nonneg.mpr u.2.1⟩| +
        |(u.1 - s) / (t - s) * w T| + |y| +
        |(u.1 - s) / (t - s) * (x - y)| := by
      calc
        _ ≤ |w ⟨u.1-s, sub_nonneg.mpr u.2.1⟩ - (u.1-s)/(t-s)*w T + y| +
            |(u.1-s)/(t-s)*(x-y)| := abs_add_le _ _
        _ ≤ (|w ⟨u.1-s, sub_nonneg.mpr u.2.1⟩ - (u.1-s)/(t-s)*w T| + |y|) +
            |(u.1-s)/(t-s)*(x-y)| := add_le_add (abs_add_le _ _) le_rfl
        _ ≤ _ := add_le_add (add_le_add
          (show |w ⟨u.1-s, sub_nonneg.mpr u.2.1⟩ - (u.1-s)/(t-s)*w T| ≤
              |w ⟨u.1-s, sub_nonneg.mpr u.2.1⟩| + |(u.1-s)/(t-s)*w T| from by
            simpa only [Real.norm_eq_abs] using norm_sub_le
              (w ⟨u.1-s, sub_nonneg.mpr u.2.1⟩) ((u.1-s)/(t-s)*w T)) le_rfl) le_rfl
    _ ≤ ‖w.restrict (Icc 0 T)‖ + |w T| + |y| + |x - y| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha]
      exact add_le_add (add_le_add (add_le_add hw
        (mul_le_of_le_one_left (abs_nonneg _) hb)) le_rfl)
        (mul_le_of_le_one_left (abs_nonneg _) hb)


private theorem four_rpow_le (a b c d p : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hp : 1 ≤ p) :
    (a + b + c + d) ^ p ≤ (2 ^ (p - 1)) ^ 2 * (a ^ p + b ^ p + c ^ p + d ^ p) := by
  have pair (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      (u + v) ^ p ≤ 2 ^ (p - 1) * (u ^ p + v ^ p) := by
    exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow
      (⟨u, hu⟩ : ℝ≥0) (⟨v, hv⟩ : ℝ≥0) hp
  calc
    _ = ((a + b) + (c + d)) ^ p := by congr 1; ring
    _ ≤ 2 ^ (p - 1) * ((a + b) ^ p + (c + d) ^ p) :=
      pair _ _ (add_nonneg ha hb) (add_nonneg hc hd)
    _ ≤ 2 ^ (p - 1) *
        (2 ^ (p - 1) * (a ^ p + b ^ p) + 2 ^ (p - 1) * (c ^ p + d ^ p)) := by
      gcongr
      · exact pair a b ha hb
      · exact pair c d hc hd
    _ = _ := by ring

/-- `lem:BBest (second display)`. The bridge supremum moment is bounded uniformly in the endpoints. -/
theorem brownianBridge_sup_moment_le_provider :
    ∀ p : ℝ, 1 < p →
      ∃ C : ℝ, 0 < C ∧
        ∀ P_BM : ProbabilityMeasure C(ℝ≥0, ℝ),
          IsBrownianReal (fun u w => w u) (P_BM : Measure C(ℝ≥0, ℝ)) →
          ∀ {s t : ℝ} (h : s < t) (y x : ℝ),
            let ν := (brownianBridgeLaw h y x P_BM : Measure (Path s t))
            Integrable (fun w : Path s t => ‖w‖ ^ p) ν ∧
              (∫ w : Path s t, ‖w‖ ^ p ∂ν) ^ (1 / p) ≤
                C * (|t - s| ^ (1 / 2 : ℝ) + |y| + |x - y|) := by
  intro p hp
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  obtain ⟨G, hG, hgauss⟩ := GaussianAnalysis.gaussianReal_abs_rpow_moment_le p hp
  let K : ℝ := (2 ^ (p - 1)) ^ 2
  let A : ℝ := K * (3 * G + 1)
  have hK : 0 < K := sq_pos_of_pos (Real.rpow_pos_of_pos (by norm_num) _)
  have hA : 0 < A := mul_pos hK (by positivity)
  refine ⟨A ^ (1 / p), Real.rpow_pos_of_pos hA _, ?_⟩
  intro P_BM hBM s t h y x
  let T : ℝ≥0 := NNReal.mk (t - s) (sub_nonneg.mpr h.le)
  let μ : Measure C(ℝ≥0, ℝ) := P_BM
  let M := fun w : C(ℝ≥0, ℝ) => ‖w.restrict (Icc 0 T)‖
  let B := fun w : C(ℝ≥0, ℝ) => ‖brownianBridgePath h y x w‖ ^ p
  let F := fun w : C(ℝ≥0, ℝ) => K * (M w ^ p + |w T| ^ p + |y| ^ p + |x-y| ^ p)
  -- Reflection bounds the maximum moment by the terminal Gaussian moment.
  obtain ⟨hiT, hiM, hmax⟩ := PathLaws.brownian_sup_moment_le_two_mul_terminal_moment_provider P_BM hBM T
    (show 0 < T from sub_pos.mpr h) p hp0
  have hterminal : (∫ w, |w T| ^ p ∂μ) ≤ G * ((t-s) ^ (p/2)) := by
    have heq := (hBM.toIsPreBrownianReal.hasLaw_eval T).integral_comp
      (f := fun a : ℝ => |a| ^ p) ((hgauss 0 T).1.aestronglyMeasurable)
    dsimp [Function.comp_def] at heq
    rw [heq]
    simpa only [T, NNReal.coe_mk, abs_zero, Real.zero_rpow hp0.ne', add_zero] using (hgauss 0 T).2
  -- The affine formula gives an integrable power envelope.
  have hpoint (w : C(ℝ≥0, ℝ)) : B w ≤ F w := by
    exact (Real.rpow_le_rpow (norm_nonneg _) (brownianBridgePath_norm_le h y x w T (by simp only [T, NNReal.coe_mk]))
      hp0.le).trans (four_rpow_le _ _ _ _ p (norm_nonneg _) (abs_nonneg _)
        (abs_nonneg _) (abs_nonneg _) hp.le)
  have hiF : Integrable F μ :=
    (((hiM.add hiT).add (integrable_const _)).add (integrable_const _)).const_mul K
  have hiB : Integrable B μ := by
    apply hiF.mono' (by
      exact ((measurable_brownianBridgePath h y x).norm.pow_const p).aestronglyMeasurable)
    exact Filter.Eventually.of_forall (fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact hpoint w)
  have hmoment : (∫ w, B w ∂μ) ≤ A * ((t-s) ^ (p/2) + |y| ^ p + |x-y| ^ p) := by
    calc
      _ ≤ ∫ w, F w ∂μ := integral_mono hiB hiF hpoint
      _ = K * ((∫ w, M w ^ p ∂μ) + (∫ w, |w T| ^ p ∂μ) + |y| ^ p + |x-y| ^ p) := by
        dsimp only [F]
        rw [integral_const_mul]
        congr 1
        rw [integral_add
          (f := fun w => M w ^ p + |w T| ^ p + |y| ^ p)
          (g := fun _ => |x-y| ^ p) ((hiM.add hiT).add (integrable_const _))
          (integrable_const _), integral_add
          (f := fun w => M w ^ p + |w T| ^ p)
          (g := fun _ => |y| ^ p) (hiM.add hiT) (integrable_const _),
          integral_add (f := fun w => M w ^ p) (g := fun w => |w T| ^ p) hiM hiT]
        simp only [μ, integral_const, probReal_univ, one_smul]
      _ ≤ _ := by
        have hD := Real.rpow_nonneg (sub_nonneg.mpr h.le) (p/2)
        have hY := Real.rpow_nonneg (abs_nonneg y) p
        have hX := Real.rpow_nonneg (abs_nonneg (x-y)) p
        have hsum : (∫ w, M w ^ p ∂μ) + (∫ w, |w T| ^ p ∂μ) ≤
            3 * G * (t-s) ^ (p/2) := by
          linarith only [hmax, hterminal]
        calc
          _ ≤ K * (3 * G * (t-s) ^ (p/2) + |y| ^ p + |x-y| ^ p) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (add_le_add hsum (le_refl _)) (le_refl _)) hK.le
          _ ≤ _ := by
            dsimp [A]
            rw [mul_assoc K (3 * G + 1)]
            apply mul_le_mul_of_nonneg_left _ hK.le
            nlinarith only [hD, hY, hX, mul_nonneg hG.le hY, mul_nonneg hG.le hX]
  -- Transfer through the bridge pushforward and take the positive p-root.
  have hmeas : AEStronglyMeasurable (fun w : Path s t => ‖w‖ ^ p)
      ((brownianBridgeLaw h y x P_BM).toMeasure) := by
    exact (measurable_norm.pow_const p).aestronglyMeasurable
  have hbridge : Integrable (fun w : Path s t => ‖w‖ ^ p)
      ((brownianBridgeLaw h y x P_BM).toMeasure) :=
    (integrable_map_measure hmeas (measurable_brownianBridgePath h y x).aemeasurable).mpr hiB
  refine ⟨hbridge, ?_⟩
  rw [show (∫ w : Path s t, ‖w‖ ^ p ∂(brownianBridgeLaw h y x P_BM).toMeasure) =
      ∫ w, B w ∂μ from integral_map (measurable_brownianBridgePath h y x).aemeasurable
        (measurable_norm.pow_const p).aestronglyMeasurable]
  let S : ℝ := |t-s| ^ (1/2 : ℝ) + |y| + |x-y|
  have hS : 0 ≤ S := by positivity
  have hpowers : (t-s) ^ (p/2) + |y| ^ p + |x-y| ^ p ≤ S ^ p := by
    have heq : (t-s) ^ (p/2) = (|t-s| ^ (1/2 : ℝ)) ^ p := by
      rw [abs_of_pos (sub_pos.mpr h), ← Real.rpow_mul (sub_nonneg.mpr h.le)]
      congr 1
      ring
    rw [heq]
    have hpair := Real.add_rpow_le_rpow_add
      (a := |t-s| ^ (1/2 : ℝ)) (b := |y|) (by positivity) (abs_nonneg _) hp.le
    have hthird := Real.add_rpow_le_rpow_add
      (a := |t-s| ^ (1/2 : ℝ) + |y|) (b := |x-y|)
      (by positivity) (abs_nonneg _) hp.le
    exact (add_le_add hpair (le_refl (|x-y| ^ p))).trans hthird
  calc
    _ ≤ (A * S ^ p) ^ (1/p) := Real.rpow_le_rpow
      (integral_nonneg (fun w => Real.rpow_nonneg (norm_nonneg _) _))
      (hmoment.trans (mul_le_mul_of_nonneg_left hpowers hA.le)) (by positivity)
    _ = A ^ (1/p) * S := by
      rw [Real.mul_rpow hA.le (Real.rpow_nonneg hS _), ← Real.rpow_mul hS,
        mul_one_div_cancel hp0.ne', Real.rpow_one]

end GreensCDRP

end
