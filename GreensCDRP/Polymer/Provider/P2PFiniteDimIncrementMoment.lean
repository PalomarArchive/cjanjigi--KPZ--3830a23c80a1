module

public import GreensCDRP.Polymer.PairDensityMoment
public import GreensCDRP.Bridge.Provider.FiniteDimIncrementMoment
public import GreensCDRP.Frozen.Polymer.P2PFiniteDimLaw
public import GreensCDRP.Polymer.Provider.P2PFiniteDimIncrementMomentAux

/-! # Raw finite-grid increment moments -/

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory ProbabilityTheory Set Topology PathLaws
open scoped Classical ENNReal NNReal
universe u

/-- `eq:Q2pt / E5 / L18`: pair comparison and the affine bridge increment
estimate give raw moments, with the positive duration gap fixed before the constant. -/
theorem p2pFiniteDim_increment_moment_le_ae_provider (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ T B γ δ : ℝ, 1 < T → 1 < B → 1 < γ → 0 < δ →
      ∃ C : ℝ, 0 < C ∧
        ∀ (k : ℕ) (τ : Fin (k + 2) → ℝ) (hτ : StrictMono τ),
          τ 0 ∈ Set.Icc (-T) T → τ (Fin.last (k + 1)) ∈ Set.Icc (-T) T →
          δ ≤ τ (Fin.last (k + 1)) - τ 0 →
        ∀ (y x β : ℝ), β ∈ Set.Icc (-B) B →
          ∃ hden hstep,
            let Q := p2pFiniteDimLaw (Z ω) β y x τ hτ hden hstep
            ∀ (i j : Fin (k + 2)), i < j →
              let z := fun (w : Fin k → ℝ) =>
                (Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ)
              let moment := fun (w : Fin k → ℝ) => |z w j - z w i| ^ γ
              Integrable moment Q ∧
                (∫ w, moment w ∂Q) ≤
                  C * |τ j - τ i| ^ (γ / 2) * (1 + |x| ^ (16 + γ) + |y| ^ (16 + γ)) := by
  filter_upwards [p2p_pair_lintegral_le Ω P W hW Z hZ] with ω hω
  intro T B γ δ hT hB hγ hδ
  obtain ⟨A, hA, hpair⟩ := hω T B hT hB
  obtain ⟨C, hC, hbridge⟩ := brownianBridgeFiniteDim_increment_root_moment_le γ hγ
  let D := (2 : ℝ) ^ (γ - 1) * δ ^ (-(γ / 2))
  have hD : 0 ≤ D := mul_nonneg (Real.rpow_nonneg (by norm_num) _)
    (Real.rpow_nonneg hδ.le _)
  refine ⟨9 * A * C * (2 + D), by positivity, ?_⟩
  intro k τ hτ hs ht hgap y x β hβ
  obtain ⟨hden, hstep, hpair⟩ := hpair τ hτ hs ht y x β hβ
  refine ⟨hden, hstep, ?_⟩
  dsimp only
  intro i j hij
  let z := fun w : Fin k → ℝ => (Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ)
  let f := fun w : Fin k → ℝ => z w j - z w i
  let BB := p2pFiniteDimLaw 1 0 y x τ hτ (by simp) (by intro w i; simp)
  let d := τ j - τ i
  let L := τ (Fin.last (k + 1)) - τ 0
  have hγ0 : 0 ≤ γ := by linarith
  have hd : 0 < d := sub_pos.mpr (hτ hij)
  have hdL : d ≤ L := by
    have hleft := hτ.monotone (Fin.zero_le i)
    have hright := hτ.monotone (Fin.le_last j)
    dsimp [d, L]
    linarith
  have hL : 0 < L := lt_of_lt_of_le hd hdL
  -- Padded coordinates, including either endpoint, are measurable.
  have hz (a : Fin (k + 2)) : Measurable (fun w => z w a) :=
    (measurable_pi_apply a).comp (measurable_pinnedCoordinates (k := k) y x)
  have hf : Measurable f := (hz j).sub (hz i)
  -- The terminal correction has the same increment scale as the Brownian term.
  have hterminal := brownianBridge_increment_terminal_scale_le d L γ hd hdL hγ0
  -- E5 absorbs the drift using the fixed lower duration gap.
  have hdiff : |x - y| ^ γ ≤ (2 : ℝ) ^ (γ - 1) * (|x| ^ γ + |y| ^ γ) := by
    calc
      _ ≤ (|x| + |y|) ^ γ := Real.rpow_le_rpow (abs_nonneg _) (by simpa only [sub_zero, zero_sub, abs_neg] using (abs_sub_le x 0 y)) hγ0
      _ ≤ _ := by
        exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow
          (⟨|x|, abs_nonneg x⟩ : ℝ≥0) (⟨|y|, abs_nonneg y⟩ : ℝ≥0) hγ.le
  have hmean : |d / L * (x - y)| ^ γ ≤
      d ^ (γ / 2) * D * (|x| ^ γ + |y| ^ γ) := by
    rw [abs_mul, abs_of_pos (div_pos hd hL), Real.mul_rpow (div_pos hd hL).le (abs_nonneg _)]
    calc
      _ ≤ (d ^ (γ / 2) * δ ^ (-(γ / 2))) *
          ((2 : ℝ) ^ (γ - 1) * (|x| ^ γ + |y| ^ γ)) :=
        mul_le_mul (raw_increment_drift_scale_le d L δ γ hd hdL hδ hgap hγ0)
          hdiff (Real.rpow_nonneg (abs_nonneg _) _) (by positivity)
      _ = _ := by dsimp [D]; ring
  -- Use the bridge increment estimate from lem:BBest at twice the order.
  have hroot := hbridge k τ hτ y x i j hij
  change (∫⁻ w, ENNReal.ofReal (|f w| ^ (2 * γ)) ∂BB) ^ (1 / 2 : ℝ) ≤
    ENNReal.ofReal (C * (d ^ (γ / 2) + (d / L) ^ γ * (L ^ (γ / 2) + |x-y| ^ γ))) at hroot
  have hrootBound :
      (∫⁻ w, ENNReal.ofReal (|f w| ^ (2 * γ)) ∂BB) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (C * d ^ (γ / 2) * (2 + D) * (1 + |x| ^ γ + |y| ^ γ)) := by
    apply hroot.trans
    apply ENNReal.ofReal_le_ofReal
    have hxγ := Real.rpow_nonneg (abs_nonneg x) γ
    have hyγ := Real.rpow_nonneg (abs_nonneg y) γ
    have hdγ := Real.rpow_nonneg hd.le (γ / 2)
    have hmean' : (d / L) ^ γ * |x-y| ^ γ ≤
        d ^ (γ / 2) * D * (|x| ^ γ + |y| ^ γ) := by
      simpa only [abs_mul, abs_of_pos (div_pos hd hL),
        Real.mul_rpow (div_pos hd hL).le (abs_nonneg _)] using hmean
    have hsum : d ^ (γ / 2) + (d / L) ^ γ * (L ^ (γ / 2) + |x-y| ^ γ) ≤
        d ^ (γ / 2) * (2 + D) * (1 + |x| ^ γ + |y| ^ γ) := by
      nlinarith only [hterminal, hmean', mul_nonneg hdγ hD,
        mul_nonneg hdγ (add_nonneg hxγ hyγ)]
    exact (mul_le_mul_of_nonneg_left hsum hC.le).trans_eq (by ring)
  -- Apply the pair comparison to the raw power and identify its squared test.
  have hcompare := hpair i j hij
    (fun p : ℝ × ℝ => ENNReal.ofReal (|p.2 - p.1| ^ γ)) (by fun_prop)
  have hsquare (w : Fin k → ℝ) : ENNReal.ofReal (|f w| ^ γ) ^ 2 =
      ENNReal.ofReal (|f w| ^ (2 * γ)) := by
    rw [← ENNReal.ofReal_pow (Real.rpow_nonneg (abs_nonneg _) _)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    ring
  change (∫⁻ w, ENNReal.ofReal (|f w| ^ γ) ∂p2pFiniteDimLaw (Z ω) β y x τ hτ hden hstep) ≤
    ENNReal.ofReal (A * (1 + |x| ^ (16 : ℝ) + |y| ^ (16 : ℝ))) *
      (∫⁻ w, ENNReal.ofReal (|f w| ^ γ) ^ 2 ∂BB) ^ (1 / 2 : ℝ) at hcompare
  simp_rw [hsquare] at hcompare
  -- Multiply endpoint weights and then recover Bochner integrability.
  have hpoly := raw_increment_endpoint_weight_le |x| |y| 16 γ
    (abs_nonneg _) (abs_nonneg _) (by norm_num) hγ0
  have hfinal : (∫⁻ w, ENNReal.ofReal (|f w| ^ γ)
      ∂p2pFiniteDimLaw (Z ω) β y x τ hτ hden hstep) ≤
      ENNReal.ofReal ((9 * A * C * (2 + D)) * |τ j - τ i| ^ (γ / 2) *
        (1 + |x| ^ (16 + γ) + |y| ^ (16 + γ))) := by
    calc
      _ ≤ ENNReal.ofReal (A * (1 + |x| ^ (16 : ℝ) + |y| ^ (16 : ℝ))) *
          ENNReal.ofReal (C * d ^ (γ / 2) * (2 + D) * (1 + |x| ^ γ + |y| ^ γ)) :=
        hcompare.trans (mul_le_mul_right hrootBound _)
      _ = ENNReal.ofReal ((A * C * (2 + D) * d ^ (γ / 2)) *
          ((1 + |x| ^ (16 : ℝ) + |y| ^ (16 : ℝ)) * (1 + |x| ^ γ + |y| ^ γ))) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have h := mul_le_mul_of_nonneg_left hpoly
          (show 0 ≤ A * C * (2 + D) * d ^ (γ / 2) by positivity)
        rw [abs_of_pos hd]
        convert h using 1
        ring
  exact raw_increment_integrable_of_lintegral_le
    (p2pFiniteDimLaw (Z ω) β y x τ hτ hden hstep) f hf γ _ hγ0 (by positivity) hfinal

end GreensCDRP

end
