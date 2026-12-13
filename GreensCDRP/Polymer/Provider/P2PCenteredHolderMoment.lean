module

public import GreensCDRP.Polymer.Provider.P2PFiniteDimCenteredIncrementMoment
public import GreensCDRP.Polymer.EndpointSupport
public import GreensCDRP.Polymer.Provider.P2PCenteredHolderMomentAux
public import GreensCDRP.Frozen.Assumptions.PathHolderSeminorm
import GreensCDRP.Polymer.EndpointGridMarginal
import GreensCDRP.Polymer.HolderFromIncrements
import GreensCDRP.Polymer.HolderMeasurable
import GreensCDRP.Chaos.Positivity.Positive
import Mathlib.Tactic

/-! The centered Hölder moment in `lem:Qbridge(ii)`. -/

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory ProbabilityTheory Set Topology PathLaws
open scoped Classical ENNReal NNReal
universe u

/-- `lem:Qbridge(ii)`. The centered Hölder moment has spatial degree sixteen uniformly over every positive duration. -/
theorem p2pPolymer_lintegral_pathHolderSeminorm_centeredPath_le_ae_provider (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (T B η : ℝ), 1 < T → 1 < B → η ∈ Ioo 0 (1 / 2) →
      ∃ K : ℝ, 0 < K ∧
        ∀ (β s y t x : ℝ) (h : s < t), s ∈ Icc (-T) T → t ∈ Icc (-T) T →
          β ∈ Icc (-B) B →
          ∀ Q : PathLaw s t,
            IsP2PPolymer (Z ω) β s y t x h Q →
              (∫⁻ X, pathHolderSeminorm η (PathLaws.centeredPath h X) ∂Q.toMeasure) ≤
              ENNReal.ofReal (K * (1 + |x| ^ (16 : ℝ) + |y| ^ (16 : ℝ))) := by
  -- Work on the common full event for the grid estimate, pins and positivity.
  filter_upwards [p2pFiniteDim_centered_increment_moment_le_ae_provider Ω P W hW Z hZ,
    isP2PPolymer_pins_ae Ω P W hW Z hZ,
    isRnField_ae_positive Ω P W hW Z hZ] with ω hinc hpins hpos
  intro T B η hT hB hη
  -- Choose one moment order depending only on the requested Hölder exponent.
  let γ := 8 / (1 - 2 * η)
  have hd : 0 < 1 - 2 * η := by linarith [hη.2]
  have hγ4 : 4 < γ := by
    dsimp [γ]
    apply (lt_div_iff₀ hd).2
    linarith [hη.1]
  have hγ : 0 < γ := lt_trans (by norm_num) hγ4
  have hηγ : η ∈ Ioo 0 (1 / 2 - 2 / γ) := by
    refine ⟨hη.1, ?_⟩
    have hq : 2 / γ = (1 - 2 * η) / 4 := by dsimp [γ]; field_simp [hd.ne']; ring
    rw [hq]
    linarith [hη.2]
  obtain ⟨C, hC, hgrid⟩ := hinc T B γ hT hB (by linarith)
  obtain ⟨D, hD, hKC⟩ := lintegral_pathHolder_le_of_increment_bound η γ hγ4 hηγ
  let L := (2 * T) ^ (1 / 2 - η)
  have hL : 0 < L := Real.rpow_pos_of_pos (by linarith) _
  refine ⟨D * C ^ (1 / γ) * L, mul_pos (mul_pos hD (Real.rpow_pos_of_pos hC _)) hL, ?_⟩
  intro β s y t x h hs ht hβ Q hQ
  let S := 1 + |x| ^ (16 : ℝ) + |y| ^ (16 : ℝ)
  have hS : 1 ≤ S := by
    dsimp [S]
    linarith only [Real.rpow_nonneg (abs_nonneg x) (16 : ℝ),
      Real.rpow_nonneg (abs_nonneg y) (16 : ℝ)]
  have hS0 : 0 ≤ S := le_trans zero_le_one hS
  let R : PathLaw s t := Q.map (centeredPath h)
  -- Pins turn the actual endpoint interpolant into the deterministic interpolant.
  have hp := hpins β s y t x h Q hQ
  have hfull : ∀ u v : ↥(Icc s t), u < v →
      (∫⁻ X, ENNReal.ofReal (|(centeredPath h X) v -
        (centeredPath h X) u| ^ γ) ∂Q.toMeasure) ≤
        ENNReal.ofReal ((C * S) * dist u v ^ (γ / 2)) := by
    intro u v huv
    obtain ⟨k, τ, hτ, hl, hr, i, j, hij, hi, hj⟩ := exists_grid_containing_pair h u v huv
    have hτr := (Subtype.strictMono_coe _).comp hτ
    have hleft : (τ 0).1 = s := congrArg Subtype.val hl
    have hright : (τ (Fin.last (k + 1))).1 = t := congrArg Subtype.val hr
    obtain ⟨hden, hstep, hm⟩ := hgrid k (Subtype.val ∘ τ) hτr
      (by simpa only [Function.comp_apply, hleft] using hs)
      (by simpa only [Function.comp_apply, hright] using ht) y x β hβ
    have hpad := pathMarginal_eq_fullGrid_provider (Z ω) β s y t x h
      (fun s y t x h => hpos s y t x β h.le) Q hQ hp τ hτ hl hr
    have hmij := hm i j hij
    dsimp only [Function.comp_apply] at hmij
    rw [hleft, hright] at hmij
    rw [← hi, ← hj, centered_grid_lintegral_eq h Q hp τ i j, hpad,
      lintegral_map (by fun_prop) (by fun_prop)]
    rw [← ofReal_integral_eq_lintegral_ofReal hmij.1
      (ae_of_all _ fun w => Real.rpow_nonneg (abs_nonneg _) _)]
    refine (ENNReal.ofReal_le_ofReal ?_)
    convert hmij.2 using 1
    simp only [Real.dist_eq, Subtype.dist_eq, S, abs_sub_comm]
    ring
  -- Push forward by the accepted measurable centering map and apply quantitative KC.
  have hRinc : ∀ u v : ↥(Icc s t),
      (∫⁻ w, ENNReal.ofReal (|w u - w v| ^ γ) ∂R.toMeasure) ≤
        ENNReal.ofReal ((C * S) * dist u v ^ (γ / 2)) := by
    intro u v
    change (∫⁻ w, ENNReal.ofReal (|w u - w v| ^ γ)
      ∂(Q.toMeasure.map (centeredPath h))) ≤ _
    rw [lintegral_map (by fun_prop) (measurable_centeredPath h)]
    rcases lt_trichotomy u v with huv | huv | huv
    · simpa only [abs_sub_comm] using hfull u v huv
    · subst v
      simp only [sub_self, abs_zero, Real.zero_rpow hγ.ne', ENNReal.ofReal_zero,
        lintegral_zero, dist_self, Real.zero_rpow (by linarith : γ / 2 ≠ 0),
        mul_zero, le_refl]
    · simpa only [dist_comm] using hfull v u huv
  have hbound := hKC s t h R (C * S) (mul_nonneg hC.le hS0) hRinc
  have hroot : S ^ (1 / γ) ≤ S := Real.rpow_le_self_of_one_le hS (by
    apply (div_le_iff₀ hγ).2
    linarith)
  have htime : (t - s) ^ (1 / 2 - η) ≤ L :=
    Real.rpow_le_rpow (sub_pos.mpr h).le (by linarith [hs.1, ht.2]) (by linarith [hη.2])
  have hreal : D * (C * S) ^ (1 / γ) * (t - s) ^ (1 / 2 - η) ≤
      (D * C ^ (1 / γ) * L) * S := by
    rw [Real.mul_rpow hC.le hS0]
    calc
      D * (C ^ (1 / γ) * S ^ (1 / γ)) * (t - s) ^ (1 / 2 - η)
        ≤ D * (C ^ (1 / γ) * S) * L := by gcongr
      _ = (D * C ^ (1 / γ) * L) * S := by ring
  have hmap : (∫⁻ w, pathHolderSeminorm η w ∂R.toMeasure) =
      ∫⁻ X, pathHolderSeminorm η (centeredPath h X) ∂Q.toMeasure :=
    lintegral_map (measurable_pathHolder s t η) (measurable_centeredPath h)
  rw [hmap] at hbound
  exact hbound.trans (ENNReal.ofReal_le_ofReal hreal)

end GreensCDRP

end
