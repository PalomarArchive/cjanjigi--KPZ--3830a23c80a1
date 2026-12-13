module

public import GreensCDRP.Bridge.Provider.FiniteDimIncrementLaw
public import GreensCDRP.Bridge.Provider.SupMoment
public import PathLaws.Brownian.Existence.OneSided
public import GreensCDRP.Polymer.BridgeWeightMomentAux

@[expose] public section

namespace GreensCDRP

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- In `eq:Q2pt`, translating an increment from the initial pin gives the coordinate Gaussian law. -/
theorem bridge_coordinate_law
    {k : ℕ} (τ : Fin (k + 2) → ℝ) (hτ : StrictMono τ) (y x : ℝ)
    (i : Fin (k + 2)) (hi : 0 < i) :
    let L := τ (Fin.last (k + 1)) - τ 0
    let d := τ i - τ 0
    let variance := d * (L - d) / L
    let BB := p2pFiniteDimLaw 1 0 y x τ hτ (by simp) (by intro w i; simp)
    0 ≤ variance ∧
      BB.map (fun w => (Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ) i) =
        gaussianReal (d / L * (x - y) + y) variance.toNNReal := by

  -- Read the coordinate as its increment from the deterministic left endpoint.
  dsimp only
  obtain ⟨hv, hmap⟩ :=
    brownianBridgeFiniteDim_map_increment_eq_gaussianReal_provider k τ hτ y x 0 i hi
  refine ⟨hv, ?_⟩
  have hcoord : Measurable (fun w : Fin k → ℝ =>
      (Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ) i) := by
    fun_prop
  have hincr : Measurable (fun w : Fin k → ℝ =>
      (Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ) i - y) :=
    hcoord.sub_const y
  -- Translate the Gaussian increment by the pinned endpoint.
  calc
    _ = ((p2pFiniteDimLaw 1 0 y x τ hτ (by simp) (by intro w i; simp)).map
        (fun w => (Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ) i - y)).map
        (fun a : ℝ => y + a) := by
      rw [Measure.map_map (by fun_prop) hincr]
      congr 1
      funext w
      simp only [Function.comp_apply]
      ring
    _ = _ := by
      simpa only [Fin.cons_zero] using
        (congrArg (fun μ : Measure ℝ => μ.map (fun a : ℝ => y + a)) hmap).trans
          (gaussianReal_map_const_add y)

/-- For `eq:Q2pt`, a bridge coordinate is bounded by its path maximum, so the
maximum estimate of `lem:BBest` supplies its uniform thirty-second moment. -/
theorem bridge_coordinate_moment
    (L : ℝ) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {k : ℕ} (τ : Fin (k + 2) → ℝ) (hτ : StrictMono τ)
      (y x : ℝ) (i : Fin (k + 2)), τ (Fin.last (k + 1)) - τ 0 ≤ L →
      let BB := p2pFiniteDimLaw 1 0 y x τ hτ (by simp) (by intro w i; simp)
      let q := fun w => (Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ) i
      Integrable (fun w => |q w| ^ (32 : ℕ)) BB ∧
        (∫ w, |q w| ^ (32 : ℕ) ∂BB) ≤ C * (1 + |x| ^ (32 : ℕ) + |y| ^ (32 : ℕ)) := by
  obtain ⟨C, hC, hmax⟩ := brownianBridge_sup_moment_le_provider 32 (by norm_num)
  refine ⟨C ^ (32 : ℕ) * (2 ^ 63 * (1 + L ^ 16)), by positivity, ?_⟩
  intro k τ hτ y x i hlength
  let s := τ 0
  let t := τ (Fin.last (k + 1))
  have h : s < t := hτ (show (0 : Fin (k + 2)) < Fin.last (k + 1) from Nat.zero_lt_succ k)
  let σ (a : Fin (k + 2)) : Set.Icc s t :=
    ⟨τ a, hτ.monotone (Fin.zero_le a), hτ.monotone (Fin.le_last a)⟩
  obtain ⟨P_BM, hBM, _⟩ := PathLaws.existsUnique_isBrownianReal_eval
  let ν : Measure (Path s t) := PathLaws.brownianBridgeLaw h y x P_BM
  let BB := p2pFiniteDimLaw 1 0 y x τ hτ (by simp) (by intro w i; simp)
  let q := fun w : Fin k → ℝ => pinnedCoordinates y x w i
  -- Transfer this coordinate from the full-grid affine law, including the pins.
  have hfull := brownianBridgeFiniteDim_fullGrid_law P_BM hBM τ hτ y x
  change ν.map (pathGrid σ) = BB.map (pinnedCoordinates y x) at hfull
  have hgridMeas : Measurable (pathGrid σ) := Measurable.of_eval fun a => ContinuousMap.measurable_eval _
  have hm := congrArg (fun μ : Measure (Fin (k + 2) → ℝ) => μ.map (fun z => z i)) hfull
  rw [Measure.map_map (by fun_prop) hgridMeas,
    Measure.map_map (by fun_prop) (measurable_pinnedCoordinates y x)] at hm
  have hsame : IdentDistrib (fun X : Path s t => X (σ i)) q ν BB :=
    ⟨(ContinuousMap.measurable_eval _).aemeasurable,
      ((measurable_pi_apply i).comp (measurable_pinnedCoordinates y x)).aemeasurable, hm⟩
  obtain ⟨hiM, hroot⟩ := hmax P_BM hBM h y x
  norm_num only [Real.rpow_ofNat] at hiM hroot
  have hiM' : Integrable (fun X : Path s t => ‖X‖ ^ (32 : ℕ)) ν := by
    exact hiM
  have hiq : Integrable (fun X : Path s t => |X (σ i)| ^ (32 : ℕ)) ν := by
    apply hiM'.mono' ((((continuous_eval_const (σ i)).abs.pow 32).measurable).aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun X => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) 32)]
      exact pow_le_pow_left₀ (abs_nonneg _) (X.norm_coe_le_norm (σ i)) 32
  -- Raise the maximum bound, then absorb the duration and endpoint terms.
  let S := |t-s| ^ (1 / 2 : ℝ) + |y| + |x-y|
  have hmoment : (∫ X : Path s t, ‖X‖ ^ (32 : ℕ) ∂ν) ≤ C ^ (32 : ℕ) * S ^ (32 : ℕ) := by
    have hr := Real.rpow_le_rpow
      (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) (1 / 32 : ℝ)) hroot (by norm_num : (0 : ℝ) ≤ 32)
    simpa only [← Real.rpow_mul (integral_nonneg fun X : Path s t => pow_nonneg (norm_nonneg X) 32),
      one_div_mul_cancel (by norm_num : (32 : ℝ) ≠ 0), Real.rpow_one,
      Real.rpow_ofNat, mul_pow, S] using hr
  have htime : |t-s| ^ (1 / 2 : ℝ) ≤ L ^ (1 / 2 : ℝ) := by
    rw [abs_of_pos (sub_pos.mpr h)]
    exact Real.rpow_le_rpow (sub_nonneg.mpr h.le) hlength (by norm_num)
  have hsum : S ≤ L ^ (1 / 2 : ℝ) + |y| + (|x| + |y|) :=
    add_le_add (add_le_add htime le_rfl) (abs_sub _ _)
  have hhalf : (L ^ (1 / 2 : ℝ)) ^ (32 : ℕ) = L ^ (16 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    norm_num
  have hshape : S ^ (32 : ℕ) ≤
      (2 ^ 63 * (1 + L ^ 16)) * (1 + |x| ^ (32 : ℕ) + |y| ^ (32 : ℕ)) := by
    calc
      _ ≤ (L ^ (1 / 2 : ℝ) + |y| + (|x| + |y|)) ^ (32 : ℕ) :=
        pow_le_pow_left₀ (by positivity : 0 ≤ S) hsum 32
      _ ≤ 2 ^ 31 * ((L ^ (1 / 2 : ℝ) + |y|) ^ (32 : ℕ) + (|x| + |y|) ^ (32 : ℕ)) :=
        add_pow_le (by positivity) (by positivity) 32
      _ ≤ 2 ^ 31 * (2 ^ 31 * (L ^ 16 + |y| ^ (32 : ℕ)) +
          2 ^ 31 * (|x| ^ (32 : ℕ) + |y| ^ (32 : ℕ))) := by
        gcongr
        · simpa only [hhalf] using add_pow_le (by positivity : 0 ≤ L ^ (1/2 : ℝ)) (abs_nonneg y) 32
        · exact add_pow_le (abs_nonneg x) (abs_nonneg y) 32
      _ ≤ _ := by
        have ht := pow_nonneg hL.le 16
        have hx := pow_nonneg (abs_nonneg x) 32
        have hy := pow_nonneg (abs_nonneg y) 32
        nlinarith only [ht, hx, hy, mul_nonneg ht hx, mul_nonneg ht hy]
  have htest : Measurable (fun a : ℝ => |a| ^ (32 : ℕ)) := by fun_prop
  refine ⟨(hsame.comp htest).integrable_iff.mp hiq, ?_⟩
  calc
    _ = ∫ X : Path s t, |X (σ i)| ^ (32 : ℕ) ∂ν := (hsame.comp htest).integral_eq.symm
    _ ≤ ∫ X : Path s t, ‖X‖ ^ (32 : ℕ) ∂ν :=
      integral_mono hiq hiM' fun X => pow_le_pow_left₀ (abs_nonneg _) (X.norm_coe_le_norm (σ i)) 32
    _ ≤ _ := (hmoment.trans (mul_le_mul_of_nonneg_left hshape (by positivity))).trans_eq (by ring)

/-- In `eq:Q2pt`, the eighth quartic-weight moment follows from the bridge maximum estimate. -/
theorem bridge_weight_eighth_moment : ∀ L : ℝ, 0 < L → ∃ C : ℝ, 0 < C ∧
    ∀ {k : ℕ} (τ : Fin (k + 2) → ℝ) (hτ : StrictMono τ) (y x : ℝ) (i j : Fin (k + 2)),
      τ (Fin.last (k + 1)) - τ 0 ≤ L →
      (∫⁻ w, ENNReal.ofReal ((1 + |x|^4 + |y|^4 + |(Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ) i|^4 + |(Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ) j|^4)^8)
        ∂(p2pFiniteDimLaw 1 0 y x τ hτ (by simp) (by intro w i; simp))) ≤ ENNReal.ofReal (C * (1 + |x| ^ (32 : ℝ) + |y| ^ (32 : ℝ))) := by
  intro L hL
  obtain ⟨D, hD, hcoord⟩ := bridge_coordinate_moment L hL
  refine ⟨5 ^ 7 * (1 + 2 * D), by positivity, ?_⟩
  intro k τ hτ y x i j hlength
  let BB := p2pFiniteDimLaw 1 0 y x τ hτ (by simp) (by intro w i; simp)
  let q := fun w (a : Fin (k + 2)) => (Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ) a
  -- The terminal coordinate law recovers the total mass, also on the empty grid.
  have hlast := bridge_coordinate_law τ hτ y x
    (Fin.last (k + 1)) (by change (0 : ℕ) < k + 1; omega)
  have hmeas (a : Fin (k + 2)) : Measurable (fun w => q w a) := by fun_prop
  have hpmap : IsProbabilityMeasure (BB.map (fun w => q w (Fin.last (k + 1)))) := by
    change IsProbabilityMeasure ((p2pFiniteDimLaw 1 0 y x τ hτ (by simp)
      (by intro w i; simp)).map _)
    rw [hlast.2]
    infer_instance
  have := hpmap
  have : IsProbabilityMeasure BB :=
    Measure.isProbabilityMeasure_of_map (hmeas (Fin.last (k + 1))).aemeasurable
  obtain ⟨hii, hi⟩ := hcoord τ hτ y x i hlength
  obtain ⟨hji, hj⟩ := hcoord τ hτ y x j hlength
  -- Integrate the finite-sum power inequality and insert the coordinate bounds.
  obtain ⟨hwi, hw⟩ := quartic_weight_integral_le BB x y
    (fun w => q w i) (fun w => q w j) (hmeas i) (hmeas j) hii hji
  change (∫⁻ w, ENNReal.ofReal ((1 + |x| ^ 4 + |y| ^ 4 + |q w i| ^ 4 + |q w j| ^ 4) ^ 8) ∂BB) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hwi (Filter.Eventually.of_forall (by intro w; positivity))]
  apply ENNReal.ofReal_le_ofReal
  rw [show |x| ^ (32 : ℝ) = |x| ^ (32 : ℕ) from Real.rpow_natCast _ _,
    show |y| ^ (32 : ℝ) = |y| ^ (32 : ℕ) from Real.rpow_natCast _ _]
  calc
    _ ≤ 5 ^ 7 * (1 + |x| ^ (32 : ℕ) + |y| ^ (32 : ℕ) +
        (∫ w, |q w i| ^ (32 : ℕ) ∂BB) + (∫ w, |q w j| ^ (32 : ℕ) ∂BB)) := hw
    _ ≤ 5 ^ 7 * (1 + |x| ^ (32 : ℕ) + |y| ^ (32 : ℕ) +
        D * (1 + |x| ^ (32 : ℕ) + |y| ^ (32 : ℕ)) +
        D * (1 + |x| ^ (32 : ℕ) + |y| ^ (32 : ℕ))) := by gcongr
    _ = _ := by ring


end GreensCDRP

end
