module

public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Frozen.Assumptions.MultipleWienerIntegral
public import GreensCDRP.Frozen.Assumptions.ChaosSeriesSum
public import Mathlib.Probability.IdentDistrib
public import GreensCDRP.Frozen.Assumptions.RhoK
public import GreensCDRP.Frozen.Assumptions.S7Shift
public import GreensCDRP.Frozen.Assumptions.S7TimeReflection
public import GreensCDRP.Frozen.Assumptions.S7SpaceReflection
public import GreensCDRP.Frozen.Assumptions.S7Shear
public import GreensCDRP.Frozen.Assumptions.S7Dilation
public import GreensCDRP.Frozen.Assumptions.S7Negation

import GreensCDRP.Chaos.Transform.MultipleIntegral
import GaussianAnalysis.Transform.Pullback
import GaussianAnalysis.Transform.Permutation
import GaussianAnalysis.Transform.Negation
import GaussianAnalysis.MultipleIntegral.Uniqueness
import GreensCDRP.GaussianAdapters.PlaneSplitting
import GreensCDRP.WalshChaos.HeatKernelTransforms
import GreensCDRP.WalshChaos.RhoKReflection
import GreensCDRP.WalshChaos.RhoKShear
import GreensCDRP.WalshChaos.RhoKScaling
import GreensCDRP.WalshChaos.ChaosSumScaling
import Mathlib.Tactic

/-!
# Pathwise CDRP chaos symmetries for a supplied measure-preserving map (`lem:cov`).
The weighted multiple-integral comparison is shared with the joint-law proof.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

universe u

/-- Composition with a measure-preserving map is the multiple integral for the composed noise;
by uniqueness it is any other multiple integral for a noise that agrees with it. -/
private theorem comp_theta_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W W' : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (θ : Ω → Ω)
    (hθ : MeasurePreserving θ P P)
    (hWθ : ∀ f, (fun ω => W f (θ ω)) =ᵐ[P] W' f) (k : ℕ)
    (I J : Lp ℝ 2 (Measure.pi fun _ : Fin k => (volume : Measure (ℝ × ℝ))) →L[ℝ] Lp ℝ 2 P)
    (hI : GaussianAnalysis.IsOffDiagonalMultipleWienerIntegral volume P W k I)
    (hJ : GaussianAnalysis.IsOffDiagonalMultipleWienerIntegral volume P W' k J) :
    (Lp.compMeasurePreservingₗᵢ ℝ θ hθ).toContinuousLinearMap.comp I = J := by
  refine GaussianAnalysis.isOffDiagonalMultipleWienerIntegral_unique volume
    GaussianAdapters.volume_plane_splits P W' k _ J ?_ hJ
  intro A hA hAf hAp hd
  have h1 := hI A hA hAf hAp hd
  change (Lp.compMeasurePreserving θ hθ
    (I (indicatorConstLp 2 (MeasurableSet.univ_pi hA) hAp (1 : ℝ))) : Ω → ℝ) =ᵐ[P] _
  filter_upwards [Lp.coeFn_compMeasurePreserving
      (I (indicatorConstLp 2 (MeasurableSet.univ_pi hA) hAp (1 : ℝ))) hθ,
    hθ.quasiMeasurePreserving.ae_eq_comp h1,
    ae_all_iff.2 fun i => hWθ (indicatorConstLp 2 (hA i) (hAf i) (1 : ℝ))] with ω h2 h3 h4
  rw [h2]
  simp only [Function.comp_apply] at h3 ⊢
  rw [h3]
  exact Finset.prod_congr rfl fun i _ => h4 i

/-- Pathwise identity for chaos sums transported by a supplied map of `Ω`. -/
private theorem ae_eq_comp_of_family {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (I J : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P))
    (n : ℕ) (β β' : Fin n → ℝ) (h h' : Fin n → (k : ℕ) → (Fin k → ℝ × ℝ) → ℝ)
    (V V' : Fin n → Lp ℝ 2 P)
    (hV : ∀ j, HasChaosSeriesSum P I (β j) (h j) (V j))
    (hV' : ∀ j, HasChaosSeriesSum P I (β' j) (h' j) (V' j))
    (θ : Ω → Ω) (hθ : MeasurePreserving θ P P)
    (hcomp : ∀ k, 1 ≤ k → (Lp.compMeasurePreservingₗᵢ ℝ θ hθ).toContinuousLinearMap.comp (I k) =
      J k)
    (hJ : ∀ j k (g : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)))
      (g' : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ))), 1 ≤ k →
      (g : (Fin k → ℝ × ℝ) → ℝ) =ᵐ[volume] h j k →
      (g' : (Fin k → ℝ × ℝ) → ℝ) =ᵐ[volume] h' j k →
      β' j ^ k • J k g' = β j ^ k • I k g) :
    ∀ᵐ ω ∂P, ∀ j, (V' j : Ω → ℝ) (θ ω) = (V j : Ω → ℝ) ω := by
  have hj : ∀ j, Lp.compMeasurePreservingₗᵢ ℝ θ hθ (V' j) = V j := by
    intro j
    obtain ⟨g, hg, hlim⟩ := hV j
    obtain ⟨g', hg', hlim'⟩ := hV' j
    have h1 := ((Lp.compMeasurePreservingₗᵢ ℝ θ hθ).continuous.tendsto (V' j)).comp hlim'
    refine tendsto_nhds_unique (h1.congr fun N => ?_) hlim
    rw [Function.comp_apply, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 := (Finset.mem_Icc.1 hk).1
    rw [map_smul, ← hJ j k (g k) (g' k) hk1 (hg k hk1) (hg' k hk1), ← hcomp k hk1]
    rfl
  have hae : ∀ j, ∀ᵐ ω ∂P, (V' j : Ω → ℝ) (θ ω) = (V j : Ω → ℝ) ω := by
    intro j
    have h2 := Lp.coeFn_compMeasurePreserving (V' j) hθ
    change (Lp.compMeasurePreservingₗᵢ ℝ θ hθ (V' j) : Ω → ℝ) =ᵐ[P] _ at h2
    rw [hj j] at h2
    filter_upwards [h2] with ω hω
    exact hω.symm
  exact ae_all_iff.2 hae

/-- Pathwise identity for an affine plane map with a constant weight. -/
private theorem ae_eq_comp_of_plane_map {Ω : Type*} [MeasurableSpace Ω]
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
      β j ^ k * h j k (q ∘ σ k))
    (θ : Ω → Ω) (hθ : MeasurePreserving θ P P)
    (hWθ : ∀ f g : Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
      (g : ℝ × ℝ → ℝ) =ᵐ[volume] (fun q => Real.sqrt d * (f : ℝ × ℝ → ℝ) (F q)) →
      (fun ω => W f (θ ω)) =ᵐ[P] W g) :
    ∀ᵐ ω ∂P, ∀ j, (V' j : Ω → ℝ) (θ ω) = (V j : Ω → ℝ) ω := by
  obtain ⟨S, U, hS, hU, -, hIU⟩ :=
    GaussianAnalysis.exists_whiteNoise_offDiagonalMultipleWienerIntegral_pullback
      volume P W hW F d hd hF
  refine ae_eq_comp_of_family P I (fun k => (I k).comp (U k).toContinuousLinearMap) n β β' h h'
    V V' hV hV' θ hθ (fun k hk => comp_theta_eq P W (fun f => W (S f)) θ hθ
      (fun f => hWθ f (S f) (hS f)) k (I k) _ (hI k hk) (hIU k (I k) (hI k hk))) ?_
  intro j k g g' hk hg hg'
  exact transport_term P W k (I k) (hI k hk) F _ hF (Real.sqrt d) (β j) (β' j) (σ k)
    (U k) (hU k) (h j k) (h' j k) g g' hg hg' (hker j k hk)

/-- CDRP chaos covariance under the indicated transformation (`lem:cov`). -/
theorem normalized_chaos_shift_ae_eq_comp :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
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
      (∀ θ : Ω → Ω, MeasurePreserving θ P P →
        (∀ f g : Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
          (g : ℝ × ℝ → ℝ) =ᵐ[volume] shiftFun u z (f : ℝ × ℝ → ℝ) →
          (fun ω => W f (θ ω)) =ᵐ[P] W g) →
        ∀ᵐ ω ∂P,
          (∀ j, 1 + (V' j : Ω → ℝ) (θ ω) = 1 + (V j : Ω → ℝ) ω) ∧
          (∀ j, heat ((t j + u) - (s j + u)) ((x j + z) - (y j + z)) *
          (1 + (V' j : Ω → ℝ) (θ ω)) =
            heat (t j - s j) (x j - y j) * (1 + (V j : Ω → ℝ) ω))) := by
  intro Ω _ P W I n s y t x β u z V V' hW hI _ hV hV' θ hθ hWθ
  obtain ⟨F, hFq, hFm⟩ := plane_shift_map_volume u z
  have hF : (volume : Measure (ℝ × ℝ)).map F = ENNReal.ofReal ((1 : ℝ)⁻¹) • volume := by
    rw [inv_one, ENNReal.ofReal_one, one_smul]
    exact hFm
  have e : ∀ j, heat ((t j + u) - (s j + u)) ((x j + z) - (y j + z)) =
      heat (t j - s j) (x j - y j) := fun j => by
    congr 1 <;> ring
  have hmain := ae_eq_comp_of_plane_map P W I n β β
    (fun j k q => rhoK k (s j) (y j) (t j) (x j) q / heat (t j - s j) (x j - y j))
    (fun j k q => rhoK k (s j + u) (y j + z) (t j + u) (x j + z) q /
      heat ((t j + u) - (s j + u)) ((x j + z) - (y j + z)))
    V V' hW hI hV hV' F 1 one_pos hF (fun _ => 1) (by
      intro j k _ q
      simp only [hFq, Real.sqrt_one, one_pow, one_mul, Equiv.Perm.coe_one, Function.comp_id]
      rw [rhoK_shift, e j]) θ hθ (fun f g hg => hWθ f g (hg.trans
        (Eventually.of_forall fun q => by
          change Real.sqrt 1 * (f : ℝ × ℝ → ℝ) (F q) = (f : ℝ × ℝ → ℝ) (q.1 + u, q.2 + z)
          rw [hFq, Real.sqrt_one, one_mul])))
  filter_upwards [hmain] with ω hω
  exact ⟨fun j => by rw [hω j], fun j => by rw [hω j, e j]⟩

/-- CDRP chaos covariance under the indicated transformation (`lem:cov`). -/
theorem normalized_chaos_timeReflection_ae_eq_comp :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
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
      (∀ θ : Ω → Ω, MeasurePreserving θ P P →
        (∀ f g : Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
          (g : ℝ × ℝ → ℝ) =ᵐ[volume] timeReflectionFun (f : ℝ × ℝ → ℝ) →
          (fun ω => W f (θ ω)) =ᵐ[P] W g) →
        ∀ᵐ ω ∂P,
          (∀ j, 1 + (V' j : Ω → ℝ) (θ ω) = 1 + (V j : Ω → ℝ) ω) ∧
          (∀ j, heat ((-s j) - (-t j)) (y j - x j) *
          (1 + (V' j : Ω → ℝ) (θ ω)) =
            heat (t j - s j) (x j - y j) * (1 + (V j : Ω → ℝ) ω))) := by
  intro Ω _ P W I n s y t x β V V' hW hI _ hV hV' θ hθ hWθ
  obtain ⟨F, hFq, hFm⟩ := plane_timeReflection_map_volume
  have hF : (volume : Measure (ℝ × ℝ)).map F = ENNReal.ofReal ((1 : ℝ)⁻¹) • volume := by
    rw [inv_one, ENNReal.ofReal_one, one_smul]
    exact hFm
  have e : ∀ j, heat ((-s j) - (-t j)) (y j - x j) = heat (t j - s j) (x j - y j) := fun j => by
    rw [show (-s j) - (-t j) = t j - s j by ring, heat_sub_comm]
  have hmain := ae_eq_comp_of_plane_map P W I n β β
    (fun j k q => rhoK k (s j) (y j) (t j) (x j) q / heat (t j - s j) (x j - y j))
    (fun j k q => rhoK k (-t j) (x j) (-s j) (y j) q / heat ((-s j) - (-t j)) (y j - x j))
    V V' hW hI hV hV' F 1 one_pos hF (fun _ => Fin.revPerm) (by
      intro j k _ q
      have hr := rhoK_time_reflection_reverse k (s j) (y j) (t j) (x j) (q ∘ Fin.revPerm)
      simp only [Function.comp_apply, Fin.revPerm_apply, Fin.rev_rev] at hr
      simp only [hFq, Real.sqrt_one, one_pow, one_mul]
      rw [hr, e j]) θ hθ (fun f g hg => hWθ f g (hg.trans
        (Eventually.of_forall fun q => by
          change Real.sqrt 1 * (f : ℝ × ℝ → ℝ) (F q) = (f : ℝ × ℝ → ℝ) (-q.1, q.2)
          rw [hFq, Real.sqrt_one, one_mul])))
  filter_upwards [hmain] with ω hω
  exact ⟨fun j => by rw [hω j], fun j => by rw [hω j, e j]⟩

/-- CDRP chaos covariance under the indicated transformation (`lem:cov`). -/
theorem normalized_chaos_spaceReflection_ae_eq_comp :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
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
      (∀ θ : Ω → Ω, MeasurePreserving θ P P →
        (∀ f g : Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
          (g : ℝ × ℝ → ℝ) =ᵐ[volume] spaceReflectionFun (f : ℝ × ℝ → ℝ) →
          (fun ω => W f (θ ω)) =ᵐ[P] W g) →
        ∀ᵐ ω ∂P,
          (∀ j, 1 + (V' j : Ω → ℝ) (θ ω) = 1 + (V j : Ω → ℝ) ω) ∧
          (∀ j, heat (t j - s j) ((-x j) - (-y j)) *
          (1 + (V' j : Ω → ℝ) (θ ω)) =
            heat (t j - s j) (x j - y j) * (1 + (V j : Ω → ℝ) ω))) := by
  intro Ω _ P W I n s y t x β V V' hW hI _ hV hV' θ hθ hWθ
  obtain ⟨F, hFq, hFm⟩ := plane_spaceReflection_map_volume
  have hF : (volume : Measure (ℝ × ℝ)).map F = ENNReal.ofReal ((1 : ℝ)⁻¹) • volume := by
    rw [inv_one, ENNReal.ofReal_one, one_smul]
    exact hFm
  have e : ∀ j, heat (t j - s j) ((-x j) - (-y j)) = heat (t j - s j) (x j - y j) := fun j => by
    rw [show (-x j) - (-y j) = y j - x j by ring, heat_sub_comm]
  have hmain := ae_eq_comp_of_plane_map P W I n β β
    (fun j k q => rhoK k (s j) (y j) (t j) (x j) q / heat (t j - s j) (x j - y j))
    (fun j k q => rhoK k (s j) (-y j) (t j) (-x j) q / heat (t j - s j) ((-x j) - (-y j)))
    V V' hW hI hV hV' F 1 one_pos hF (fun _ => 1) (by
      intro j k _ q
      simp only [hFq, Real.sqrt_one, one_pow, one_mul, Equiv.Perm.coe_one, Function.comp_id]
      rw [rhoK_space_reflection, e j]) θ hθ (fun f g hg => hWθ f g (hg.trans
        (Eventually.of_forall fun q => by
          change Real.sqrt 1 * (f : ℝ × ℝ → ℝ) (F q) = (f : ℝ × ℝ → ℝ) (q.1, -q.2)
          rw [hFq, Real.sqrt_one, one_mul])))
  filter_upwards [hmain] with ω hω
  exact ⟨fun j => by rw [hω j], fun j => by rw [hω j, e j]⟩

/-- CDRP chaos covariance under the indicated transformation (`lem:cov`). -/
theorem normalized_chaos_shear_ae_eq_comp :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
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
      (∀ θ : Ω → Ω, MeasurePreserving θ P P →
        (∀ f g : Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
          (g : ℝ × ℝ → ℝ) =ᵐ[volume] shearFun r ν (f : ℝ × ℝ → ℝ) →
          (fun ω => W f (θ ω)) =ᵐ[P] W g) →
        ∀ᵐ ω ∂P,
          (∀ j, 1 + (V' j : Ω → ℝ) (θ ω) = 1 + (V j : Ω → ℝ) ω) ∧
          (∀ j, Real.exp (ν * (x j - y j) + ν ^ 2 * (t j - s j) / 2) *
          (heat (t j - s j) ((x j + ν * (t j - r)) - (y j + ν * (s j - r))) *
            (1 + (V' j : Ω → ℝ) (θ ω))) =
            heat (t j - s j) (x j - y j) * (1 + (V j : Ω → ℝ) ω))) := by
  intro Ω _ P W I n s y t x β r ν V V' hW hI _ hV hV' θ hθ hWθ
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
  have hmain := ae_eq_comp_of_plane_map P W I n β β
    (fun j k q => rhoK k (s j) (y j) (t j) (x j) q / heat (t j - s j) (x j - y j))
    (fun j k q => rhoK k (s j) (y j + ν * (s j - r)) (t j) (x j + ν * (t j - r)) q /
      heat (t j - s j) ((x j + ν * (t j - r)) - (y j + ν * (s j - r))))
    V V' hW hI hV hV' F 1 one_pos hF (fun _ => 1) (by
      intro j k _ q
      simp only [hFq, Real.sqrt_one, one_pow, one_mul, Equiv.Perm.coe_one, Function.comp_id]
      rw [normalized_rhoK_shear]) θ hθ (fun f g hg => hWθ f g (hg.trans
        (Eventually.of_forall fun q => by
          change Real.sqrt 1 * (f : ℝ × ℝ → ℝ) (F q) =
            (f : ℝ × ℝ → ℝ) (q.1, q.2 + ν * (q.1 - r))
          rw [hFq, Real.sqrt_one, one_mul])))
  filter_upwards [hmain] with ω hω
  exact ⟨fun j => by rw [hω j], fun j => by rw [hω j, ← mul_assoc, e j]⟩

/-- CDRP chaos covariance under the indicated transformation (`lem:cov`). -/
theorem normalized_chaos_parabolic_ae_eq_comp :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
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
      (∀ θ : Ω → Ω, MeasurePreserving θ P P →
        (∀ f g : Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
          (g : ℝ × ℝ → ℝ) =ᵐ[volume] dilationFun (l ^ 2) l (f : ℝ × ℝ → ℝ) →
          (fun ω => W f (θ ω)) =ᵐ[P] W g) →
        ∀ᵐ ω ∂P,
          (∀ j, 1 + (V' j : Ω → ℝ) (θ ω) = 1 + (V j : Ω → ℝ) ω) ∧
          (∀ j, l * (heat ((l ^ 2 * t j) - (l ^ 2 * s j)) ((l * x j) - (l * y j)) *
          (1 + (V' j : Ω → ℝ) (θ ω))) =
            heat (t j - s j) (x j - y j) * (1 + (V j : Ω → ℝ) ω))) := by
  intro Ω _ P W I n s y t x β l V V' hW hI _ hl hV hV' θ hθ hWθ
  obtain ⟨F, hFq, hFm⟩ := plane_dilation_map_volume l hl
  have hs3 : Real.sqrt (l ^ 3) = l * Real.sqrt l := by
    rw [show l ^ 3 = l ^ 2 * l by ring, Real.sqrt_mul (sq_nonneg l), Real.sqrt_sq hl.le]
  have e : ∀ j, l * heat ((l ^ 2 * t j) - (l ^ 2 * s j)) ((l * x j) - (l * y j)) =
      heat (t j - s j) (x j - y j) := fun j => by
    rw [show (l ^ 2 * t j) - (l ^ 2 * s j) = l ^ 2 * (t j - s j) by ring,
      show (l * x j) - (l * y j) = l * (x j - y j) by ring]
    exact heat_parabolic_scaling l _ _ hl
  have hmain := ae_eq_comp_of_plane_map P W I n β (fun j => β j / Real.sqrt l)
    (fun j k q => rhoK k (s j) (y j) (t j) (x j) q / heat (t j - s j) (x j - y j))
    (fun j k q => rhoK k (l ^ 2 * s j) (l * y j) (l ^ 2 * t j) (l * x j) q /
      heat ((l ^ 2 * t j) - (l ^ 2 * s j)) ((l * x j) - (l * y j)))
    V V' hW hI hV hV' F (l ^ 3) (pow_pos hl 3) hFm (fun _ => 1) (by
      intro j k _ q
      simp only [hFq, Equiv.Perm.coe_one, Function.comp_id]
      rw [← normalized_rhoK_parabolic_scaling k (s j) (y j) (t j) (x j) l hl q, hs3,
        ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow,
        show β j / Real.sqrt l * (l * Real.sqrt l) = β j * l by
          field_simp [(Real.sqrt_pos.2 hl).ne']]) θ hθ (fun f g hg => hWθ f g (hg.trans
        (Eventually.of_forall fun q => by
          change Real.sqrt (l ^ 3) * (f : ℝ × ℝ → ℝ) (F q) =
            Real.sqrt (l ^ 2 * l) * (f : ℝ × ℝ → ℝ) (l ^ 2 * q.1, l * q.2)
          rw [hFq, show l ^ 2 * l = l ^ 3 by ring])))
  filter_upwards [hmain] with ω hω
  exact ⟨fun j => by rw [hω j], fun j => by rw [hω j, ← mul_assoc, e j]⟩

/-- CDRP chaos covariance under the indicated transformation (`lem:cov`). -/
theorem normalized_chaos_negation_ae_eq_comp :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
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
      (∀ θ : Ω → Ω, MeasurePreserving θ P P →
        (∀ f g : Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
          (g : ℝ × ℝ → ℝ) =ᵐ[volume] negationFun (f : ℝ × ℝ → ℝ) →
          (fun ω => W f (θ ω)) =ᵐ[P] W g) →
        ∀ᵐ ω ∂P,
          (∀ j, 1 + (V' j : Ω → ℝ) (θ ω) = 1 + (V j : Ω → ℝ) ω) ∧
          (∀ j, heat (t j - s j) (x j - y j) * (1 + (V' j : Ω → ℝ) (θ ω)) =
            heat (t j - s j) (x j - y j) * (1 + (V j : Ω → ℝ) ω))) := by
  intro Ω _ P W I n s y t x β V V' hW hI _ hV hV' θ hθ hWθ
  have hlin : ∀ f : Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
      (fun ω => W f (θ ω)) =ᵐ[P] fun ω => -W f ω := by
    intro f
    filter_upwards [hWθ f (-f) (Lp.coeFn_neg f), hW.2.2.2.1 (-1) 0 f f] with ω h1 h2
    rw [h1, show (-1 : ℝ) • f + (0 : ℝ) • f = -f by rw [neg_one_smul, zero_smul, add_zero]] at *
    rw [h2]
    ring
  have hmain := ae_eq_comp_of_family P I (fun k => ((-1 : ℝ) ^ k) • I k) n β (fun j => -β j)
    (fun j k q => rhoK k (s j) (y j) (t j) (x j) q / heat (t j - s j) (x j - y j))
    (fun j k q => rhoK k (s j) (y j) (t j) (x j) q / heat (t j - s j) (x j - y j))
    V V' hV hV' θ hθ (fun k hk => comp_theta_eq P W (fun f ω => -W f ω) θ hθ hlin k (I k) _
      (hI k hk) (GaussianAnalysis.isOffDiagonalMultipleWienerIntegral_neg volume P W k (I k)
        (hI k hk))) (by
      intro j k g g' _ hg hg'
      have hgg : g' = g := Lp.ext (hg'.trans hg.symm)
      rw [hgg, smul_apply, smul_smul, ← mul_pow, neg_mul_neg, mul_one])
  filter_upwards [hmain] with ω hω
  exact ⟨fun j => by rw [hω j], fun j => by rw [hω j]⟩

end GreensCDRP

end
