module

public import GreensCDRP.Bridge.Provider.FiniteDimIncrementLaw
public import PathLaws.Brownian.Existence.OneSided
public import GaussianAnalysis.Probability.GaussianAbsoluteMoments
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The affine-increment argument of `lem:BBest`, including L18. -/

@[expose] public section

namespace GreensCDRP

open MeasureTheory ProbabilityTheory Set PathLaws
open scoped ENNReal NNReal

private theorem lpNorm_rpow_eq_integral_abs {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) (hf : AEStronglyMeasurable f μ)
    (p : ℝ) (hp : 0 < p) :
    lpNorm f (ENNReal.ofReal p) μ ^ p = ∫ w, |f w| ^ p ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp.le, ← Real.rpow_mul (integral_nonneg fun _ => by positivity),
    inv_mul_cancel₀ hp.ne', Real.rpow_one]
  simp only [Real.norm_eq_abs]

private theorem three_rpow_le (a b c p : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hp : 1 ≤ p) :
    (a + b + c) ^ p ≤ (2 ^ (p - 1)) ^ 2 * (a ^ p + b ^ p + c ^ p) := by
  have pair (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      (u + v) ^ p ≤ 2 ^ (p - 1) * (u ^ p + v ^ p) := by
    exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow
      (⟨u, hu⟩ : ℝ≥0) (⟨v, hv⟩ : ℝ≥0) hp
  have htwo : 1 ≤ (2 : ℝ) ^ (p - 1) := Real.one_le_rpow (by norm_num) (sub_nonneg.mpr hp)
  calc
    _ ≤ 2 ^ (p - 1) * ((a + b) ^ p + c ^ p) := pair _ _ (add_nonneg ha hb) hc
    _ ≤ 2 ^ (p - 1) * (2 ^ (p - 1) * (a ^ p + b ^ p) + 2 ^ (p - 1) * c ^ p) := by
      gcongr
      · exact pair a b ha hb
      · exact le_mul_of_one_le_left (Real.rpow_nonneg hc _) htwo
    _ = _ := by ring

/-- `lem:BBest / L18`: the affine Brownian increment, terminal correction and
endpoint drift give the bridge increment moment by the Lᵖ triangle inequality. -/
theorem brownianBridgePath_increment_moment_le :
    ∀ p : ℝ, 1 < p → ∃ C : ℝ, 0 < C ∧
      ∀ (P_BM : ProbabilityMeasure C(ℝ≥0, ℝ)),
        IsBrownianReal (fun u w => w u) (P_BM : Measure C(ℝ≥0, ℝ)) →
        ∀ {s t : ℝ} (h : s < t) (y x : ℝ) (a b : Icc s t), a < b →
          let L := t - s
          let d := b.1 - a.1
          let F := fun w => brownianBridgePath h y x w b - brownianBridgePath h y x w a
          Integrable (fun w => |F w| ^ p) (P_BM : Measure C(ℝ≥0, ℝ)) ∧
            (∫ w, |F w| ^ p ∂(P_BM : Measure C(ℝ≥0, ℝ))) ≤
              C * (d ^ (p / 2) + d ^ p / L ^ p * (L ^ (p / 2) + |x - y| ^ p)) := by
  intro p hp
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  obtain ⟨G, hG, hnormal⟩ := GaussianAnalysis.gaussianReal_abs_rpow_moment_le p hp
  let K : ℝ := (2 ^ (p - 1)) ^ 2
  refine ⟨K * (G + 1), mul_pos (sq_pos_of_pos (Real.rpow_pos_of_pos (by norm_num) _)) (by positivity), ?_⟩
  intro P_BM hBM s t h y x a b hab
  let μ : Measure C(ℝ≥0, ℝ) := P_BM
  let A : ℝ≥0 := ⟨a.1 - s, sub_nonneg.mpr a.2.1⟩
  let B : ℝ≥0 := ⟨b.1 - s, sub_nonneg.mpr b.2.1⟩
  let T : ℝ≥0 := ⟨t - s, sub_nonneg.mpr h.le⟩
  let d := b.1 - a.1
  let L := t - s
  let r := d / L
  let U := fun w : C(ℝ≥0, ℝ) => w B - w A
  let V := fun w : C(ℝ≥0, ℝ) => w T
  let F := fun w => brownianBridgePath h y x w b - brownianBridgePath h y x w a
  have hd : 0 < d := sub_pos.mpr hab
  have hL : 0 < L := sub_pos.mpr h
  have hr : 0 ≤ r := div_nonneg hd.le hL.le
  -- Subtract the two affine formulas, retaining the terminal correction.
  have hF : F = U - r • V + fun _ => r * (x - y) := by
    funext w
    change (w B - (b.1 - s) / L * w T + y + (b.1 - s) / L * (x-y)) -
      (w A - (a.1 - s) / L * w T + y + (a.1 - s) / L * (x-y)) =
      (w B - w A) - r * w T + r * (x-y)
    dsimp only [r, d]
    ring
  have hUlaw := hBM.toIsPreBrownianReal.hasLaw_sub B A
  have hVlaw := hBM.toIsPreBrownianReal.hasLaw_eval T
  have hU : MemLp U (ENNReal.ofReal p) μ :=
    hUlaw.memLp (memLp_id_gaussianReal' (ENNReal.ofReal p) ENNReal.ofReal_ne_top)
  have hV : MemLp V (ENNReal.ofReal p) μ :=
    hVlaw.memLp (memLp_id_gaussianReal' (ENNReal.ofReal p) ENNReal.ofReal_ne_top)
  have hFm : MemLp F (ENNReal.ofReal p) μ := by
    rw [hF]
    exact (hU.sub (hV.const_smul r)).add (memLp_const _)
  have hi : Integrable (fun w => |F w| ^ p) μ := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using
      hFm.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  -- Apply Minkowski to the Brownian increment, correction and deterministic drift.
  have htriangle : lpNorm F (ENNReal.ofReal p) μ ≤
      lpNorm U (ENNReal.ofReal p) μ + r * lpNorm V (ENNReal.ofReal p) μ + r * |x - y| := by
    rw [hF]
    have hp1 : 1 ≤ ENNReal.ofReal p := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le
    calc
      _ ≤ lpNorm (U - r • V) (ENNReal.ofReal p) μ +
          lpNorm (fun _ : C(ℝ≥0, ℝ) => r * (x - y)) (ENNReal.ofReal p) μ :=
        lpNorm_add_le (hU.sub (hV.const_smul r)) hp1
      _ ≤ (lpNorm U (ENNReal.ofReal p) μ + lpNorm (r • V) (ENNReal.ofReal p) μ) +
          lpNorm (fun _ : C(ℝ≥0, ℝ) => r * (x - y)) (ENNReal.ofReal p) μ :=
        add_le_add (lpNorm_sub_le (g := r • V) hU hp1) le_rfl
      _ = _ := by
        rw [lpNorm_const_smul, lpNorm_const' (by positivity) ENNReal.ofReal_ne_top]
        simp only [μ, probReal_univ, Real.one_rpow, mul_one, Real.norm_eq_abs,
          coe_nnnorm, abs_mul, abs_of_nonneg hr]
  -- Standard normal moments control the two Brownian terms after the triangle step.
  have hnormalU : (∫ w, |U w| ^ p ∂μ) ≤ G * d ^ (p / 2) := by
    have heq := hUlaw.integral_comp (hnormal 0 (nndist (B : ℝ) (A : ℝ))).1.aestronglyMeasurable
    change (∫ w, |U w| ^ p ∂μ) = _ at heq
    rw [heq]
    have hb := (hnormal 0 (nndist (B : ℝ) (A : ℝ))).2
    have hv : (nndist (B : ℝ) (A : ℝ) : ℝ) = d := by
      rw [coe_nndist, Real.dist_eq]
      change |(b.1 - s) - (a.1 - s)| = d
      rw [sub_sub_sub_cancel_right, abs_of_pos hd]
    rw [hv, abs_zero, Real.zero_rpow hp0.ne', add_zero] at hb
    exact hb
  have hnormalV : (∫ w, |V w| ^ p ∂μ) ≤ G * L ^ (p / 2) := by
    have heq := hVlaw.integral_comp (hnormal 0 T).1.aestronglyMeasurable
    change (∫ w, |V w| ^ p ∂μ) = _ at heq
    rw [heq]
    have hb := (hnormal 0 T).2
    change (∫ w : ℝ, |w| ^ p ∂gaussianReal 0 T) ≤ G * (L ^ (p / 2) + |0| ^ p) at hb
    simpa only [abs_zero, Real.zero_rpow hp0.ne', add_zero] using hb
  have hpower : (∫ w, |F w| ^ p ∂μ) ≤
      K * (G * d ^ (p / 2) + r ^ p * (G * L ^ (p / 2)) + r ^ p * |x - y| ^ p) := by
    rw [← lpNorm_rpow_eq_integral_abs μ F hFm.aestronglyMeasurable p hp0]
    calc
      _ ≤ (lpNorm U (ENNReal.ofReal p) μ + r * lpNorm V (ENNReal.ofReal p) μ + r * |x-y|) ^ p :=
        Real.rpow_le_rpow lpNorm_nonneg htriangle hp0.le
      _ ≤ K * (lpNorm U (ENNReal.ofReal p) μ ^ p +
          (r * lpNorm V (ENNReal.ofReal p) μ) ^ p + (r * |x-y|) ^ p) :=
        three_rpow_le _ _ _ p lpNorm_nonneg (mul_nonneg hr lpNorm_nonneg) (mul_nonneg hr (abs_nonneg _)) hp.le
      _ ≤ _ := by
        rw [Real.mul_rpow hr lpNorm_nonneg, Real.mul_rpow hr (abs_nonneg _),
          lpNorm_rpow_eq_integral_abs μ U hU.aestronglyMeasurable p hp0,
          lpNorm_rpow_eq_integral_abs μ V hV.aestronglyMeasurable p hp0]
        gcongr
  refine ⟨hi, hpower.trans ?_⟩
  change K * (G * d ^ (p / 2) + r ^ p * (G * L ^ (p / 2)) + r ^ p * |x-y| ^ p) ≤
    K * (G+1) * (d ^ (p/2) + d ^ p / L ^ p * (L ^ (p/2) + |x-y| ^ p))
  rw [show r ^ p = d ^ p / L ^ p from Real.div_rpow hd.le hL.le p]
  have hD := Real.rpow_nonneg hd.le (p / 2)
  have hT := Real.rpow_nonneg hL.le (p / 2)
  have hX := Real.rpow_nonneg (abs_nonneg (x-y)) p
  have hR : 0 ≤ d ^ p / L ^ p := by positivity
  rw [mul_assoc K (G + 1)]
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ K)
  nlinarith only [hD, mul_nonneg hR hT, mul_nonneg hR hX, mul_nonneg hG.le (mul_nonneg hR hX)]

/-- The endpoint-inclusive finite-grid increment estimate in `lem:BBest`,
with the same order-only constant as the affine path argument (L18). -/
theorem brownianBridgeFiniteDim_increment_moment_le_endpoints :
    ∀ p : ℝ, 1 < p → ∃ C : ℝ, 0 < C ∧
      ∀ (k : ℕ) (τ : Fin (k + 2) → ℝ) (hτ : StrictMono τ) (y x : ℝ)
        (i j : Fin (k + 2)), i < j →
        let L := τ (Fin.last (k + 1)) - τ 0
        let d := τ j - τ i
        let BB := p2pFiniteDimLaw 1 0 y x τ hτ (by simp) (by intro w i; simp)
        let z := pinnedCoordinates y x
        Integrable (fun w => |z w j - z w i| ^ p) BB ∧
          (∫ w, |z w j - z w i| ^ p ∂BB) ≤
            C * (d ^ (p / 2) + d ^ p / L ^ p * (L ^ (p / 2) + |x - y| ^ p)) := by
  intro p hp
  obtain ⟨C, hC, hmoment⟩ := brownianBridgePath_increment_moment_le p hp
  refine ⟨C, hC, ?_⟩
  intro k τ hτ y x i j hij
  let s := τ 0
  let t := τ (Fin.last (k + 1))
  have h : s < t := hτ (show (0 : Fin (k + 2)) < Fin.last (k + 1) from Nat.zero_lt_succ k)
  let σ (a : Fin (k + 2)) : Icc s t :=
    ⟨τ a, hτ.monotone (Fin.zero_le a), hτ.monotone (Fin.le_last a)⟩
  obtain ⟨P_BM, hBM, _⟩ := PathLaws.existsUnique_isBrownianReal_eval
  let F := fun q : Fin (k + 2) → ℝ => q j - q i
  have hfull := brownianBridgeFiniteDim_fullGrid_law P_BM hBM τ hτ y x
  change (brownianBridgeLaw h y x P_BM : Measure (Path s t)).map (pathGrid σ) = _ at hfull
  have hgridMeas : Measurable (pathGrid σ) := Measurable.of_eval fun a => ContinuousMap.measurable_eval _
  have hmap := congrArg (fun μ : Measure (Fin (k + 2) → ℝ) => μ.map F) hfull
  rw [Measure.map_map (by fun_prop : Measurable F) hgridMeas,
    Measure.map_map (by fun_prop : Measurable F) (measurable_pinnedCoordinates y x)] at hmap
  have hmap' := congrArg (fun μ : Measure ℝ => μ) hmap
  change ((P_BM : Measure C(ℝ≥0, ℝ)).map (brownianBridgePath h y x)).map
    (fun X : Path s t => X (σ j) - X (σ i)) = _ at hmap'
  rw [Measure.map_map (by fun_prop) (measurable_brownianBridgePath h y x)] at hmap'
  -- The full-grid identity transfers the same observable, including either pin.
  have hcoord (a : Fin (k + 2)) : Measurable (fun w : Fin k → ℝ => pinnedCoordinates y x w a) :=
    (measurable_pi_apply a).comp (measurable_pinnedCoordinates (k := k) y x)
  have hsame : IdentDistrib
      (fun w => brownianBridgePath h y x w (σ j) - brownianBridgePath h y x w (σ i))
      (fun w => pinnedCoordinates y x w j - pinnedCoordinates y x w i)
      (P_BM : Measure C(ℝ≥0, ℝ))
      (p2pFiniteDimLaw 1 0 y x τ hτ (by simp) (by intro w i; simp)) :=
    ⟨(((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)).comp
      (measurable_brownianBridgePath h y x)).aemeasurable,
      ((hcoord j).sub (hcoord i)).aemeasurable, hmap'⟩
  obtain ⟨hi, hm⟩ := hmoment P_BM hBM h y x (σ i) (σ j) (hτ hij)
  have htest : Measurable (fun a : ℝ => |a| ^ p) := by fun_prop
  exact ⟨(hsame.comp htest).integrable_iff.mp hi,
    ((hsame.comp htest).integral_eq.symm.le).trans hm⟩

/-- The terminal correction in `lem:BBest` has the Brownian increment scale
when the observation gap is at most the full duration (`eq:Q2pt`). -/
theorem brownianBridge_increment_terminal_scale_le (d L γ : ℝ)
    (hd : 0 < d) (hdL : d ≤ L) (hγ : 0 ≤ γ) :
    (d / L) ^ γ * L ^ (γ / 2) ≤ d ^ (γ / 2) := by
  have hL : 0 < L := hd.trans_le hdL
  have hratio : 0 < d / L := div_pos hd hL
  have hratio_one : d / L ≤ 1 := (div_le_one hL).mpr hdL
  calc
    _ ≤ (d / L) ^ (γ / 2) * L ^ (γ / 2) :=
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge hratio hratio_one (by linarith)) (by positivity)
    _ = _ := by
      rw [Real.div_rpow hd.le hL.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hL _).ne']

/-- For `eq:Q2pt`, taking the square root of the bridge moment at twice the
order gives the two affine increment scales of `lem:BBest`, including L18. -/
theorem brownianBridgeFiniteDim_increment_root_moment_le :
    ∀ γ : ℝ, 1 < γ → ∃ C : ℝ, 0 < C ∧
      ∀ (k : ℕ) (τ : Fin (k + 2) → ℝ) (hτ : StrictMono τ) (y x : ℝ)
        (i j : Fin (k + 2)), i < j →
        let L := τ (Fin.last (k + 1)) - τ 0
        let d := τ j - τ i
        let BB := p2pFiniteDimLaw 1 0 y x τ hτ (by simp) (by intro w i; simp)
        let z := pinnedCoordinates y x
        (∫⁻ w, ENNReal.ofReal (|z w j - z w i| ^ (2 * γ)) ∂BB) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (C * (d ^ (γ / 2) +
            (d / L) ^ γ * (L ^ (γ / 2) + |x - y| ^ γ))) := by
  intro γ hγ
  obtain ⟨K, hK, hmoment⟩ := brownianBridgeFiniteDim_increment_moment_le_endpoints (2 * γ) (by linarith)
  refine ⟨K ^ (1 / 2 : ℝ), Real.rpow_pos_of_pos hK _, ?_⟩
  intro k τ hτ y x i j hij
  let L := τ (Fin.last (k + 1)) - τ 0
  let d := τ j - τ i
  let r := d / L
  have hd : 0 < d := sub_pos.mpr (hτ hij)
  have hL : 0 < L := sub_pos.mpr
    (hτ (show (0 : Fin (k + 2)) < Fin.last (k + 1) from Nat.zero_lt_succ k))
  have hγ0 : 0 ≤ γ := le_trans zero_le_one hγ.le
  obtain ⟨hi, hm⟩ := hmoment k τ hτ y x i j hij
  have hlin : (∫⁻ w, ENNReal.ofReal (|pinnedCoordinates y x w j - pinnedCoordinates y x w i| ^ (2 * γ))
      ∂p2pFiniteDimLaw 1 0 y x τ hτ (by simp) (by intro w i; simp)) ≤
      ENNReal.ofReal (K * (d ^ γ + r ^ (2 * γ) * (L ^ γ + |x-y| ^ (2 * γ)))) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [show 2 * γ / 2 = γ by ring, Real.div_rpow hd.le hL.le, r, d, L] using hm
  have hsub (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      (a + b) ^ (1 / 2 : ℝ) ≤ a ^ (1 / 2 : ℝ) + b ^ (1 / 2 : ℝ) :=
    Real.rpow_add_le_add_rpow ha hb (by norm_num) (by norm_num)
  have hpowers (a : ℝ) (ha : 0 ≤ a) : (a ^ (2 * γ)) ^ (1 / 2 : ℝ) = a ^ γ := by
    rw [← Real.rpow_mul ha, show 2 * γ * (1 / 2 : ℝ) = γ by ring]
  have hhalf (a : ℝ) (ha : 0 ≤ a) : (a ^ γ) ^ (1 / 2 : ℝ) = a ^ (γ / 2) := by
    rw [← Real.rpow_mul ha, show γ * (1 / 2 : ℝ) = γ / 2 by ring]
  have hroot : (d ^ γ + r ^ (2 * γ) * (L ^ γ + |x-y| ^ (2 * γ))) ^ (1 / 2 : ℝ) ≤
      d ^ (γ / 2) + r ^ γ * (L ^ (γ / 2) + |x-y| ^ γ) := by
    calc
      _ ≤ (d ^ γ) ^ (1 / 2 : ℝ) +
          (r ^ (2 * γ) * (L ^ γ + |x-y| ^ (2 * γ))) ^ (1 / 2 : ℝ) :=
        hsub _ _ (by positivity) (by positivity)
      _ = d ^ (γ / 2) + r ^ γ * (L ^ γ + |x-y| ^ (2 * γ)) ^ (1 / 2 : ℝ) := by
        rw [hhalf d hd.le, Real.mul_rpow (by positivity) (by positivity),
          hpowers r (by dsimp [r]; positivity)]
      _ ≤ _ := by
        have hh := hsub (L ^ γ) (|x-y| ^ (2 * γ)) (by positivity) (by positivity)
        rw [hhalf L hL.le, hpowers |x-y| (abs_nonneg _)] at hh
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (by positivity))
  calc
    _ ≤ ENNReal.ofReal (K * (d ^ γ + r ^ (2 * γ) * (L ^ γ + |x-y| ^ (2 * γ)))) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow hlin (by norm_num)
    _ = ENNReal.ofReal (K ^ (1 / 2 : ℝ) *
        (d ^ γ + r ^ (2 * γ) * (L ^ γ + |x-y| ^ (2 * γ))) ^ (1 / 2 : ℝ)) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        Real.mul_rpow hK.le (by positivity)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hroot (Real.rpow_nonneg hK.le _))

/-- `lem:BBest (first display)`. The strict-interior bridge increment moment
has one constant depending only on its order. -/
theorem brownianBridgeFiniteDim_increment_moment_le_provider :
    ∀ p : ℝ, 1 < p → ∃ C : ℝ, 0 < C ∧
      ∀ (τ : Fin 4 → ℝ) (hτ : StrictMono τ) (y x : ℝ),
        let L := |τ 3 - τ 0|
        let d := |τ 2 - τ 1|
        let BB := p2pFiniteDimLaw (k := 2) 1 0 y x τ hτ
          (by simp) (by intro w i; simp)
        let moment := fun (w : Fin 2 → ℝ) => |w 0 - w 1| ^ p
        Integrable moment BB ∧
          (∫ w, moment w ∂BB) ≤ C * (d ^ (p / 2) + d ^ p / L ^ p *
            (L ^ (p / 2) + |x - y| ^ p)) := by
  intro p hp
  obtain ⟨C, hC, hm⟩ := brownianBridgeFiniteDim_increment_moment_le_endpoints p hp
  refine ⟨C, hC, ?_⟩
  intro τ hτ y x
  have hL := sub_pos.mpr (hτ (by decide : (0 : Fin 4) < 3))
  have hd := sub_pos.mpr (hτ (by decide : (1 : Fin 4) < 2))
  have hm' := hm 2 τ hτ y x 1 2 (by decide)
  change Integrable (fun w : Fin 2 → ℝ => |w 1 - w 0| ^ p)
      (p2pFiniteDimLaw 1 0 y x τ hτ (by simp) (by intro w i; simp)) ∧
    (∫ w, |w 1 - w 0| ^ p ∂p2pFiniteDimLaw 1 0 y x τ hτ (by simp) (by intro w i; simp)) ≤
      C * ((τ 2 - τ 1) ^ (p/2) + (τ 2 - τ 1) ^ p / (τ 3 - τ 0) ^ p *
        ((τ 3 - τ 0) ^ (p/2) + |x-y| ^ p)) at hm'
  simpa only [abs_of_pos hL, abs_of_pos hd, abs_sub_comm] using hm'


end GreensCDRP

end
