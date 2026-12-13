module

public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Frozen.Assumptions.MultipleWienerIntegral
public import GreensCDRP.Frozen.Assumptions.ChaosSeriesSum
public import Mathlib.Probability.IdentDistrib
public import GreensCDRP.Frozen.Assumptions.RhoK

import GreensCDRP.Chaos.Law.ChaosSeries
import GreensCDRP.Chaos.Transform.MultipleIntegral
import GaussianAnalysis.Transform.Pullback
import GaussianAnalysis.Transform.Permutation
import GaussianAnalysis.Transform.Negation
import GreensCDRP.GaussianAdapters.PlaneSplitting
import GreensCDRP.WalshChaos.HeatKernelTransforms
import GreensCDRP.WalshChaos.RhoKReflection
import GreensCDRP.WalshChaos.RhoKShear
import GreensCDRP.WalshChaos.RhoKScaling
import GreensCDRP.WalshChaos.ChaosSumScaling
import Mathlib.Tactic

/-!
# Joint laws of CDRP chaos symmetries (`lem:cov`)

The weighted multiple-integral comparison is shared with the pathwise proof.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

/-- Joint law of a vector of chaos sums transported by a weighted plane map. -/
private theorem identDistrib_of_plane_map {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P))
    (n : ℕ) (β β' : Fin n → ℝ) (h h' : Fin n → (k : ℕ) → (Fin k → ℝ × ℝ) → ℝ)
    (V V' : Fin n → Lp ℝ 2 P)
    (hW : IsWhiteNoise P W) (hI : ∀ k, 1 ≤ k → IsMultipleWienerIntegral P W k (I k))
    (hV : ∀ j, HasChaosSeriesSum P I (β j) (h j) (V j))
    (hV' : ∀ j, HasChaosSeriesSum P I (β' j) (h' j) (V' j))
    (F : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ)) (d : ℝ) (hd : 0 < d)
    (hF : (volume : Measure (ℝ × ℝ)).map F = ENNReal.ofReal (d⁻¹) • volume)
    (σ : (k : ℕ) → Equiv.Perm (Fin k))
    (hker : ∀ j k, 1 ≤ k → ∀ q, β' j ^ k * (Real.sqrt d ^ k * h' j k (fun i => F (q i))) =
      β j ^ k * h j k (q ∘ σ k)) :
    IdentDistrib (fun ω j => 1 + (V' j : Ω → ℝ) ω) (fun ω j => 1 + (V j : Ω → ℝ) ω) P P := by
  obtain ⟨S, U, -, hU, hWS, hIU⟩ :=
    GaussianAnalysis.exists_whiteNoise_offDiagonalMultipleWienerIntegral_pullback
      volume P W hW F d hd hF
  have hV₂ : ∀ j, HasChaosSeriesSum P (fun k => (I k).comp (U k).toContinuousLinearMap)
      (β' j) (h' j) (V j) := by
    intro j
    obtain ⟨g, hg, hlim⟩ := hV j
    obtain ⟨g', hg', -⟩ := hV' j
    refine ⟨g', hg', Tendsto.congr (fun N => Finset.sum_congr rfl fun k hk => ?_) hlim⟩
    have hk1 := (Finset.mem_Icc.1 hk).1
    exact (transport_term P W k (I k) (hI k hk1) F _ hF (Real.sqrt d) (β j) (β' j) (σ k)
      (U k) (hU k) (h j k) (h' j k) (g k) (g' k) (hg k hk1) (hg' k hk1) (hker j k hk1)).symm
  exact chaosSeriesSum_joint_identDistrib P P W (fun f => W (S f)) I
    (fun k => (I k).comp (U k).toContinuousLinearMap) n β' h' V' V hW hWS hI
    (fun k hk => hIU k (I k) (hI k hk)) hV' hV₂

/-- CDRP chaos covariance under the indicated transformation (`lem:cov`). -/
theorem normalized_chaos_shift_joint_identDistrib {Ω : Type*} [MeasurableSpace Ω] :
    ∀ (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
      (I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P))
      (n : ℕ) (s y t x β : Fin n → ℝ) (u z : ℝ) (V V' : Fin n → Lp ℝ 2 P),
      IsWhiteNoise P W →
      (∀ k, 1 ≤ k → IsMultipleWienerIntegral P W k (I k)) →
      (∀ j, s j < t j) →
      (∀ j, HasChaosSeriesSum P I (β j)
        (fun k q => rhoK k (s j) (y j) (t j) (x j) q /
          heat (t j - s j) (x j - y j)) (V j)) →
      (∀ j, HasChaosSeriesSum P I (β j)
        (fun k q => rhoK k (s j + u) (y j + z) (t j + u) (x j + z) q /
          heat ((t j + u) - (s j + u)) ((x j + z) - (y j + z))) (V' j)) →
      IdentDistrib (fun ω j => 1 + (V' j : Ω → ℝ) ω)
        (fun ω j => 1 + (V j : Ω → ℝ) ω) P P ∧
      IdentDistrib
        (fun ω j => heat ((t j + u) - (s j + u)) ((x j + z) - (y j + z)) *
          (1 + (V' j : Ω → ℝ) ω))
        (fun ω j => heat (t j - s j) (x j - y j) * (1 + (V j : Ω → ℝ) ω)) P P := by
  intro P W I n s y t x β u z V V' hW hI _ hV hV'
  obtain ⟨F, hFq, hFm⟩ := plane_shift_map_volume u z
  have hF : (volume : Measure (ℝ × ℝ)).map F = ENNReal.ofReal ((1 : ℝ)⁻¹) • volume := by
    rw [inv_one, ENNReal.ofReal_one, one_smul]
    exact hFm
  have e : ∀ j, heat ((t j + u) - (s j + u)) ((x j + z) - (y j + z)) =
      heat (t j - s j) (x j - y j) := fun j => by
    congr 1 <;> ring
  have h1 := identDistrib_of_plane_map P W I n β β
    (fun j k q => rhoK k (s j) (y j) (t j) (x j) q / heat (t j - s j) (x j - y j))
    (fun j k q => rhoK k (s j + u) (y j + z) (t j + u) (x j + z) q /
      heat ((t j + u) - (s j + u)) ((x j + z) - (y j + z)))
    V V' hW hI hV hV' F 1 one_pos hF (fun _ => 1) (by
      intro j k _ q
      simp only [hFq, Real.sqrt_one, one_pow, one_mul, Equiv.Perm.coe_one, Function.comp_id]
      rw [rhoK_shift, e j])
  refine ⟨h1, ?_⟩
  simp only [e]
  exact h1.comp (measurable_pi_iff.2 fun j => (measurable_pi_apply j).const_mul _)

/-- CDRP chaos covariance under the indicated transformation (`lem:cov`). -/
theorem normalized_chaos_spaceReflection_joint_identDistrib
    {Ω : Type*} [MeasurableSpace Ω] :
    ∀ (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
      (I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P))
      (n : ℕ) (s y t x β : Fin n → ℝ) (V V' : Fin n → Lp ℝ 2 P),
      IsWhiteNoise P W →
      (∀ k, 1 ≤ k → IsMultipleWienerIntegral P W k (I k)) →
      (∀ j, s j < t j) →
      (∀ j, HasChaosSeriesSum P I (β j)
        (fun k q => rhoK k (s j) (y j) (t j) (x j) q /
          heat (t j - s j) (x j - y j)) (V j)) →
      (∀ j, HasChaosSeriesSum P I (β j)
        (fun k q => rhoK k (s j) (-y j) (t j) (-x j) q /
          heat (t j - s j) ((-x j) - (-y j))) (V' j)) →
      IdentDistrib (fun ω j => 1 + (V' j : Ω → ℝ) ω)
        (fun ω j => 1 + (V j : Ω → ℝ) ω) P P ∧
      IdentDistrib
        (fun ω j => heat (t j - s j) ((-x j) - (-y j)) *
          (1 + (V' j : Ω → ℝ) ω))
        (fun ω j => heat (t j - s j) (x j - y j) * (1 + (V j : Ω → ℝ) ω)) P P := by
  intro P W I n s y t x β V V' hW hI _ hV hV'
  obtain ⟨F, hFq, hFm⟩ := plane_spaceReflection_map_volume
  have hF : (volume : Measure (ℝ × ℝ)).map F = ENNReal.ofReal ((1 : ℝ)⁻¹) • volume := by
    rw [inv_one, ENNReal.ofReal_one, one_smul]
    exact hFm
  have e : ∀ j, heat (t j - s j) ((-x j) - (-y j)) = heat (t j - s j) (x j - y j) := fun j => by
    rw [show (-x j) - (-y j) = y j - x j by ring, heat_sub_comm]
  have h1 := identDistrib_of_plane_map P W I n β β
    (fun j k q => rhoK k (s j) (y j) (t j) (x j) q / heat (t j - s j) (x j - y j))
    (fun j k q => rhoK k (s j) (-y j) (t j) (-x j) q / heat (t j - s j) ((-x j) - (-y j)))
    V V' hW hI hV hV' F 1 one_pos hF (fun _ => 1) (by
      intro j k _ q
      simp only [hFq, Real.sqrt_one, one_pow, one_mul, Equiv.Perm.coe_one, Function.comp_id]
      rw [rhoK_space_reflection, e j])
  refine ⟨h1, ?_⟩
  simp only [e]
  exact h1.comp (measurable_pi_iff.2 fun j => (measurable_pi_apply j).const_mul _)

/-- CDRP chaos covariance under the indicated transformation (`lem:cov`). -/
theorem normalized_chaos_timeReflection_joint_identDistrib
    {Ω : Type*} [MeasurableSpace Ω] :
    ∀ (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
      (I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P))
      (n : ℕ) (s y t x β : Fin n → ℝ) (V V' : Fin n → Lp ℝ 2 P),
      IsWhiteNoise P W →
      (∀ k, 1 ≤ k → IsMultipleWienerIntegral P W k (I k)) →
      (∀ j, s j < t j) →
      (∀ j, HasChaosSeriesSum P I (β j)
        (fun k q => rhoK k (s j) (y j) (t j) (x j) q /
          heat (t j - s j) (x j - y j)) (V j)) →
      (∀ j, HasChaosSeriesSum P I (β j)
        (fun k q => rhoK k (-t j) (x j) (-s j) (y j) q /
          heat ((-s j) - (-t j)) (y j - x j)) (V' j)) →
      IdentDistrib (fun ω j => 1 + (V' j : Ω → ℝ) ω)
        (fun ω j => 1 + (V j : Ω → ℝ) ω) P P ∧
      IdentDistrib
        (fun ω j => heat ((-s j) - (-t j)) (y j - x j) *
          (1 + (V' j : Ω → ℝ) ω))
        (fun ω j => heat (t j - s j) (x j - y j) * (1 + (V j : Ω → ℝ) ω)) P P := by
  intro P W I n s y t x β V V' hW hI _ hV hV'
  obtain ⟨F, hFq, hFm⟩ := plane_timeReflection_map_volume
  have hF : (volume : Measure (ℝ × ℝ)).map F = ENNReal.ofReal ((1 : ℝ)⁻¹) • volume := by
    rw [inv_one, ENNReal.ofReal_one, one_smul]
    exact hFm
  have e : ∀ j, heat ((-s j) - (-t j)) (y j - x j) = heat (t j - s j) (x j - y j) := fun j => by
    rw [show (-s j) - (-t j) = t j - s j by ring, heat_sub_comm]
  have h1 := identDistrib_of_plane_map P W I n β β
    (fun j k q => rhoK k (s j) (y j) (t j) (x j) q / heat (t j - s j) (x j - y j))
    (fun j k q => rhoK k (-t j) (x j) (-s j) (y j) q / heat ((-s j) - (-t j)) (y j - x j))
    V V' hW hI hV hV' F 1 one_pos hF (fun _ => Fin.revPerm) (by
      intro j k _ q
      have hr := rhoK_time_reflection_reverse k (s j) (y j) (t j) (x j) (q ∘ Fin.revPerm)
      simp only [Function.comp_apply, Fin.revPerm_apply, Fin.rev_rev] at hr
      simp only [hFq, Real.sqrt_one, one_pow, one_mul]
      rw [hr, e j])
  refine ⟨h1, ?_⟩
  simp only [e]
  exact h1.comp (measurable_pi_iff.2 fun j => (measurable_pi_apply j).const_mul _)

/-- CDRP chaos covariance under the indicated transformation (`lem:cov`). -/
theorem normalized_chaos_shear_joint_identDistrib {Ω : Type*} [MeasurableSpace Ω] :
    ∀ (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
      (I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P))
      (n : ℕ) (s y t x β : Fin n → ℝ) (r ν : ℝ) (V V' : Fin n → Lp ℝ 2 P),
      IsWhiteNoise P W →
      (∀ k, 1 ≤ k → IsMultipleWienerIntegral P W k (I k)) →
      (∀ j, s j < t j) →
      (∀ j, HasChaosSeriesSum P I (β j)
        (fun k q => rhoK k (s j) (y j) (t j) (x j) q /
          heat (t j - s j) (x j - y j)) (V j)) →
      (∀ j, HasChaosSeriesSum P I (β j)
        (fun k q => rhoK k (s j) (y j + ν * (s j - r))
          (t j) (x j + ν * (t j - r)) q /
          heat (t j - s j) ((x j + ν * (t j - r)) - (y j + ν * (s j - r))))
        (V' j)) →
      IdentDistrib (fun ω j => 1 + (V' j : Ω → ℝ) ω)
        (fun ω j => 1 + (V j : Ω → ℝ) ω) P P ∧
      IdentDistrib
        (fun ω j => Real.exp (ν * (x j - y j) + ν ^ 2 * (t j - s j) / 2) *
          (heat (t j - s j) ((x j + ν * (t j - r)) - (y j + ν * (s j - r))) *
            (1 + (V' j : Ω → ℝ) ω)))
        (fun ω j => heat (t j - s j) (x j - y j) * (1 + (V j : Ω → ℝ) ω)) P P := by
  intro P W I n s y t x β r ν V V' hW hI _ hV hV'
  obtain ⟨F, hFq, hFm⟩ := plane_shear_map_volume r ν
  have hF : (volume : Measure (ℝ × ℝ)).map F = ENNReal.ofReal ((1 : ℝ)⁻¹) • volume := by
    rw [inv_one, ENNReal.ofReal_one, one_smul]
    exact hFm
  have e : ∀ j, Real.exp (ν * (x j - y j) + ν ^ 2 * (t j - s j) / 2) *
      heat (t j - s j) ((x j + ν * (t j - r)) - (y j + ν * (s j - r))) =
      heat (t j - s j) (x j - y j) := fun j => by
    rw [show (x j + ν * (t j - r)) - (y j + ν * (s j - r)) = (x j - y j) + ν * (t j - s j) by
      ring, heat_shear, ← mul_assoc, ← Real.exp_add,
      show ν * (x j - y j) + ν ^ 2 * (t j - s j) / 2 +
        (-ν * (x j - y j) - ν ^ 2 * (t j - s j) / 2) = 0 by ring, Real.exp_zero, one_mul]
  have h1 := identDistrib_of_plane_map P W I n β β
    (fun j k q => rhoK k (s j) (y j) (t j) (x j) q / heat (t j - s j) (x j - y j))
    (fun j k q => rhoK k (s j) (y j + ν * (s j - r)) (t j) (x j + ν * (t j - r)) q /
      heat (t j - s j) ((x j + ν * (t j - r)) - (y j + ν * (s j - r))))
    V V' hW hI hV hV' F 1 one_pos hF (fun _ => 1) (by
      intro j k _ q
      simp only [hFq, Real.sqrt_one, one_pow, one_mul, Equiv.Perm.coe_one, Function.comp_id]
      rw [normalized_rhoK_shear])
  refine ⟨h1, ?_⟩
  simp only [← mul_assoc, e]
  exact h1.comp (measurable_pi_iff.2 fun j => (measurable_pi_apply j).const_mul _)

/-- CDRP chaos covariance under the indicated transformation (`lem:cov`). -/
theorem normalized_chaos_parabolic_joint_identDistrib
    {Ω : Type*} [MeasurableSpace Ω] :
    ∀ (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
      (I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P))
      (n : ℕ) (s y t x β : Fin n → ℝ) (l : ℝ) (V V' : Fin n → Lp ℝ 2 P),
      IsWhiteNoise P W →
      (∀ k, 1 ≤ k → IsMultipleWienerIntegral P W k (I k)) →
      (∀ j, s j < t j) → 0 < l →
      (∀ j, HasChaosSeriesSum P I (β j)
        (fun k q => rhoK k (s j) (y j) (t j) (x j) q /
          heat (t j - s j) (x j - y j)) (V j)) →
      (∀ j, HasChaosSeriesSum P I (β j / Real.sqrt l)
        (fun k q => rhoK k (l ^ 2 * s j) (l * y j) (l ^ 2 * t j) (l * x j) q /
          heat ((l ^ 2 * t j) - (l ^ 2 * s j)) ((l * x j) - (l * y j))) (V' j)) →
      IdentDistrib (fun ω j => 1 + (V' j : Ω → ℝ) ω)
        (fun ω j => 1 + (V j : Ω → ℝ) ω) P P ∧
      IdentDistrib
        (fun ω j => l * (heat ((l ^ 2 * t j) - (l ^ 2 * s j)) ((l * x j) - (l * y j)) *
          (1 + (V' j : Ω → ℝ) ω)))
        (fun ω j => heat (t j - s j) (x j - y j) * (1 + (V j : Ω → ℝ) ω)) P P := by
  intro P W I n s y t x β l V V' hW hI _ hl hV hV'
  obtain ⟨F, hFq, hFm⟩ := plane_dilation_map_volume l hl
  have hsl : Real.sqrt l ≠ 0 := (Real.sqrt_pos.2 hl).ne'
  have hs3 : Real.sqrt (l ^ 3) = l * Real.sqrt l := by
    rw [show l ^ 3 = l ^ 2 * l by ring, Real.sqrt_mul (sq_nonneg l), Real.sqrt_sq hl.le]
  have e : ∀ j, l * heat ((l ^ 2 * t j) - (l ^ 2 * s j)) ((l * x j) - (l * y j)) =
      heat (t j - s j) (x j - y j) := fun j => by
    rw [show (l ^ 2 * t j) - (l ^ 2 * s j) = l ^ 2 * (t j - s j) by ring,
      show (l * x j) - (l * y j) = l * (x j - y j) by ring]
    exact heat_parabolic_scaling l _ _ hl
  have h1 := identDistrib_of_plane_map P W I n β (fun j => β j / Real.sqrt l)
    (fun j k q => rhoK k (s j) (y j) (t j) (x j) q / heat (t j - s j) (x j - y j))
    (fun j k q => rhoK k (l ^ 2 * s j) (l * y j) (l ^ 2 * t j) (l * x j) q /
      heat ((l ^ 2 * t j) - (l ^ 2 * s j)) ((l * x j) - (l * y j)))
    V V' hW hI hV hV' F (l ^ 3) (pow_pos hl 3) hFm (fun _ => 1) (by
      intro j k _ q
      simp only [hFq, Equiv.Perm.coe_one, Function.comp_id]
      rw [← normalized_rhoK_parabolic_scaling k (s j) (y j) (t j) (x j) l hl q, hs3,
        ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow,
        show β j / Real.sqrt l * (l * Real.sqrt l) = β j * l by field_simp])
  refine ⟨h1, ?_⟩
  simp only [← mul_assoc, e]
  exact h1.comp (measurable_pi_iff.2 fun j => (measurable_pi_apply j).const_mul _)

/-- CDRP chaos covariance under the indicated transformation (`lem:cov`). -/
theorem normalized_chaos_negation_joint_identDistrib
    {Ω : Type*} [MeasurableSpace Ω] :
    ∀ (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
      (I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P))
      (n : ℕ) (s y t x β : Fin n → ℝ) (V V' : Fin n → Lp ℝ 2 P),
      IsWhiteNoise P W →
      (∀ k, 1 ≤ k → IsMultipleWienerIntegral P W k (I k)) →
      (∀ j, s j < t j) →
      (∀ j, HasChaosSeriesSum P I (β j)
        (fun k q => rhoK k (s j) (y j) (t j) (x j) q /
          heat (t j - s j) (x j - y j)) (V j)) →
      (∀ j, HasChaosSeriesSum P I (-β j)
        (fun k q => rhoK k (s j) (y j) (t j) (x j) q /
          heat (t j - s j) (x j - y j)) (V' j)) →
      IdentDistrib (fun ω j => 1 + (V' j : Ω → ℝ) ω)
        (fun ω j => 1 + (V j : Ω → ℝ) ω) P P ∧
      IdentDistrib
        (fun ω j => heat (t j - s j) (x j - y j) * (1 + (V' j : Ω → ℝ) ω))
        (fun ω j => heat (t j - s j) (x j - y j) * (1 + (V j : Ω → ℝ) ω)) P P := by
  intro P W I n s y t x β V V' hW hI _ hV hV'
  have hW₂ : IsWhiteNoise P (fun f ω => -W f ω) :=
    GaussianAnalysis.isWhiteNoise_neg volume P W hW
  have hI₂ : ∀ k, 1 ≤ k →
      IsMultipleWienerIntegral P (fun f ω => -W f ω) k (((-1 : ℝ) ^ k) • I k) := fun k hk =>
    GaussianAnalysis.isOffDiagonalMultipleWienerIntegral_neg volume P W k (I k) (hI k hk)
  have hV₂ : ∀ j, HasChaosSeriesSum P (fun k => ((-1 : ℝ) ^ k) • I k) (-β j)
      (fun k q => rhoK k (s j) (y j) (t j) (x j) q / heat (t j - s j) (x j - y j)) (V j) := by
    intro j
    obtain ⟨g, hg, hlim⟩ := hV j
    refine ⟨g, hg, Tendsto.congr (fun N => Finset.sum_congr rfl fun k _ => ?_) hlim⟩
    simp only [smul_apply, smul_smul, ← mul_pow, neg_mul_neg, mul_one]
  have h1 := chaosSeriesSum_joint_identDistrib P P W (fun f ω => -W f ω) I
    (fun k => ((-1 : ℝ) ^ k) • I k) n (fun j => -β j)
    (fun j k q => rhoK k (s j) (y j) (t j) (x j) q / heat (t j - s j) (x j - y j))
    V' V hW hW₂ hI hI₂ hV' hV₂
  exact ⟨h1, h1.comp (measurable_pi_iff.2 fun j => (measurable_pi_apply j).const_mul _)⟩

end GreensCDRP

end
