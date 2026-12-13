module

public import KPZHorizon.CanonicalNoise.Inputs
public import KPZInvariance.CanonicalNoise.Setting
public import KPZErgodicity.CanonicalNoise.Model
public import KPZErgodicity.CanonicalNoise.ProductModel
public import KPZErgodicity.CanonicalNoise.LatticeAction
public import GreensCDRP.MildSolutions.Provider.NoiseFiltrationCompatible

/-! # Common completed canonical models

The five papers share one canonical noise and auxiliary Brownian law, retaining
F's Green field in the product SHE model (sec:prob-space, sec:WNsetting).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory HermiteSobolev PathLaws PathLaws.Queues
open scoped NNReal
attribute [local instance_reducible] NullMeasurableSpace

namespace KPZHorizon

/-- One set of canonical witnesses supplies all five papers' standing noise
inputs. Noise-only bases use the canonical completion, lattice cocycles use
the Borel view, and Brownian data use the completed whole product
(sec:prob-space, S7, S9, sec:WNsetting; CDRP S7; Appendices B, C and E).
The optional ambient ergodicity is asserted on the canonical factor only. -/
theorem exists_common_completed_models_aux :
    ∃ (ι : Inclusion) (U : L2Actions) (R : TestActions ι U)
      (μ : CanonicalMeasure ι) (W : L2 → HDual → ℝ)
      (G : Symmetry → HDual ≃L[ℝ] HDual) (Q : Measure (ℕ → C(ℝ, ℝ))),
      HermiteSobolev.IsWhiteNoise μ.val W ∧
      (∀ (f : H) (φ : HDual), W (ι.val f) φ = evaluation f φ) ∧
      (∀ q, (G q).toContinuousLinearMap = dualSymmetry R q) ∧
      IsProbabilityMeasure Q ∧
      iIndepFun (fun n (b : ℕ → C(ℝ, ℝ)) => b n) Q ∧
      (∀ n : ℕ, IsTwoSidedBrownianReal (fun b : ℕ → C(ℝ, ℝ) => b n) Q) ∧
      (∀ (d : ℕ) (v : Fin d → Plane),
        ∃ T : KPZErgodicity.AppendixB.LatticeAction d (HDual × (ℕ → C(ℝ, ℝ))),
          (∀ (k : KPZErgodicity.AppendixB.Lattice d) (ω : HDual × (ℕ → C(ℝ, ℝ))),
            T.shift k ω =
              (G (.shift (∑ i : Fin d, (k i : ℝ) * (v i).1)
                (∑ i : Fin d, (k i : ℝ) * (v i).2)) ω.1, ω.2)) ∧
          KPZErgodicity.AppendixB.generators_preserve (μ.val.prod Q) T) ∧
      (letI : MeasurableSpace HDual := completedSigma μ.val
       let P := completedMeasure μ.val
       ∃ (M : KPZErgodicity.AppendixCExtension.SHEModel HDual)
         (B : KPZErgodicity.AppendixE.WhiteNoiseBase P),
         M.topology = (inferInstance : TopologicalSpace HDual) ∧
         M.probability = P ∧ M.noise = W ∧
         (∀ (u : ℝ) (ω : HDual), M.noiseShift u ω = G (.shift u 0) ω) ∧
         (∀ (u : ℝ) (ω : HDual), B.theta u ω = G (.shift u 0) ω) ∧
         (∀ (a b : EReal) (hab : a < b),
           B.slab a b = GreensCDRP.noiseSigma P W a b hab) ∧
         (∀ a b : EReal, ¬ a < b → B.slab a b = GreensCDRP.nullSigmaAlgebra P) ∧
         B.noiseField = completedSigma μ.val ∧
         B.is_mixing_on ⟨B.noiseField, B.slab_le ⊥ ⊤⟩ ∧
         (∀ t : ℝ≥0, 0 < t → Ergodic (B.theta (t : ℝ)) P)) ∧
      (let P₀ := μ.val.prod Q
       letI : MeasurableSpace (HDual × (ℕ → C(ℝ, ℝ))) :=
         inferInstanceAs (MeasurableSpace
           (NullMeasurableSpace (HDual × (ℕ → C(ℝ, ℝ))) P₀))
       let P : Measure (HDual × (ℕ → C(ℝ, ℝ))) := P₀.completion
       let Wp : GreensCDRP.SpaceTimeNoise (HDual × (ℕ → C(ℝ, ℝ))) := fun f ω => W f ω.1
       IsProbabilityMeasure P ∧ P.IsComplete ∧
       SatisfiesProbabilitySpaceHypotheses (Ω := HDual × (ℕ → C(ℝ, ℝ))) P Wp U
         (fun q => (G q).toHomeomorph.prodCongr (Homeomorph.refl (ℕ → C(ℝ, ℝ)))) ∧
       GreensCDRP.IsWhiteNoise P Wp ∧
       (∀ s : ℝ, GreensCDRP.IsNoiseCompatible P Wp s (GreensCDRP.noiseFiltration P Wp s)) ∧
       ∃ (Z : GreensCDRP.NormalizedGreenField (HDual × (ℕ → C(ℝ, ℝ))))
         (M : KPZErgodicity.AppendixCExtension.SHEModel (HDual × (ℕ → C(ℝ, ℝ))))
         (B : KPZErgodicity.AppendixE.WhiteNoiseBase P) (S : KPZInvariance.Setting P),
         GreensCDRP.IsNormalizedGreenField P Wp Z ∧
         M.topology = (inferInstance : TopologicalSpace (HDual × (ℕ → C(ℝ, ℝ)))) ∧
         M.probability = P ∧ M.noise = Wp ∧ M.green = Z ∧
         (∀ (u : ℝ) (ω : HDual × (ℕ → C(ℝ, ℝ))),
           M.noiseShift u ω = (G (.shift u 0) ω.1, ω.2)) ∧
         (∀ (u : ℝ) (ω : HDual × (ℕ → C(ℝ, ℝ))),
           B.theta u ω = (G (.shift u 0) ω.1, ω.2)) ∧
         (∀ (a b : EReal) (hab : a < b),
           B.slab a b = GreensCDRP.noiseSigma P Wp a b hab) ∧
         (∀ a b : EReal, ¬ a < b → B.slab a b = GreensCDRP.nullSigmaAlgebra P) ∧
         B.noiseField = HermiteSobolev.noiseSigma P Wp ∧
         B.is_mixing_on ⟨B.noiseField, B.slab_le ⊥ ⊤⟩ ∧
         S.W = Wp ∧ S.B = (fun ω => ω.2 0) ∧
         ∀ (n : ℕ) (lam : OrderedDrifts n) (a : ℝ),
           ∃ (B : HDual × (ℕ → C(ℝ, ℝ)) → PinnedPath)
             (Y : HDual × (ℕ → C(ℝ, ℝ)) → Fin n → PinnedPath)
             (D : HDual × (ℕ → C(ℝ, ℝ)) → ZeroSlopeDriver),
             Measurable B ∧ Measurable Y ∧ Measurable D ∧
             is_two_sided_brownian_with_drift (fun ω => (B ω).1) P 1 a ∧
             is_nu lam (Measure.map Y P) ∧ HasLaw Y (Measure.map Y P) P ∧
             IndepFun B Y P ∧ IsTwoSidedBrownianReal (fun ω => (D ω).1.1) P ∧
             IndepFun D Y P ∧ is_standard_driver_law (Measure.map D P) ∧
             (∀ i : Fin n,
               is_two_sided_brownian_with_drift (fun ω => (Y ω i).1) P 1 (lam.1 i) ∧
               IndepFun B (fun ω => Y ω i) P) ∧
             IndepFun (fun ω => (B ω, Y ω, D ω))
               (fun ω : HDual × (ℕ → C(ℝ, ℝ)) => ω.1) P) := by
  -- Choose both laws once, and apply the accepted model interfaces.
  obtain ⟨ι, U, R, μ, W, G, hW, hrecall, hG, _⟩ := exists_probability_space_model_provider
  obtain ⟨Q, hQ, hInd, hBrownian⟩ := PathLaws.exists_independent_two_sided_brownian_coordinates_aux
  let : IsProbabilityMeasure Q := hQ
  have hcanonical := KPZErgodicity.exists_canonical_ergodicity_models_aux ι U R μ W G hW hrecall hG
  have hlattice := KPZErgodicity.exists_canonical_product_lattice_action_aux ι U R μ G hG Q
  have hproduct := KPZErgodicity.exists_canonical_product_ergodicity_models_aux ι U R μ W G hW hrecall hG Q
  have hsetting := KPZInvariance.exists_canonical_product_invariance_setting_aux ι μ W hW Q hBrownian
  have hhorizon := exists_canonical_product_horizon_inputs_aux ι μ Q hInd hBrownian
  refine ⟨ι, U, R, μ, W, G, Q, hW, hrecall, hG, hQ, hInd, hBrownian, hlattice, ?_, ?_⟩
  · -- Keep canonical ambient ergodicity.
    obtain ⟨_, _, _, M, B, ht, hp, hw, hm, hb, hs, ho, _, hmix, hf, he⟩ := hcanonical
    exact ⟨M, B, ht, hp, hw, hm, hb, hs, ho, hf, hmix, he⟩
  · -- Install the completed product action.
    let : IsProbabilityMeasure μ.val := μ.property.1
    let : PolishSpace HDual := polishSpace_HDual
    let P₀ := μ.val.prod Q
    have hle : (inferInstance : MeasurableSpace (HDual × (ℕ → C(ℝ, ℝ)))) ≤
        (inferInstance : MeasurableSpace (NullMeasurableSpace (HDual × (ℕ → C(ℝ, ℝ))) P₀)) :=
      fun _ hs => hs.nullMeasurableSet
    have hborel := (OpensMeasurableSpace.borel_le (α := HDual × (ℕ → C(ℝ, ℝ)))).trans hle
    have hinv (u : ℝ) := HermiteSobolev.MeasurePreserving.completion'
      ((generated_dual_group_measurePreserving ι U R μ G hG
        ((G (.shift u 0)).toHomeomorph⁻¹)
        (Subgroup.inv_mem _ (Subgroup.subset_closure ⟨.shift u 0, rfl⟩))).prod
        (MeasurePreserving.id Q))
    have hcovs := GreensCDRP.canonical_product_cdrp_covariances_aux
      ι U R μ W G hW hrecall hG Q
    let : MeasurableSpace (HDual × (ℕ → C(ℝ, ℝ))) :=
      inferInstanceAs (MeasurableSpace (NullMeasurableSpace (HDual × (ℕ → C(ℝ, ℝ))) P₀))
    let P : Measure (HDual × (ℕ → C(ℝ, ℝ))) := P₀.completion
    let Wp : GreensCDRP.SpaceTimeNoise (HDual × (ℕ → C(ℝ, ℝ))) := fun f ω => W f ω.1
    obtain ⟨hP, hc, hw, hp, hs, _⟩ := hcovs
    let : IsProbabilityMeasure P := hP
    -- The temporal maps and their inverses preserve the completed law.
    let e (u : ℝ) := (G (.shift u 0)).toHomeomorph.prodCongr (Homeomorph.refl (ℕ → C(ℝ, ℝ)))
    have he (u : ℝ) : MeasurePreserving (e u) P P := hp (.shift u 0)
    have hei (u : ℝ) : MeasurePreserving (e u).symm P P :=
      hinv u
    let θ (u : ℝ) : (HDual × (ℕ → C(ℝ, ℝ))) ≃ᵐ (HDual × (ℕ → C(ℝ, ℝ))) :=
      { (e u).toEquiv with
        measurable_toFun := (he u).measurable
        measurable_invFun := (hei u).measurable }
    -- H2 gives pointwise action laws on both coordinates.
    have hlaws := dual_shift_zero_add ι U R G hG
    have hz (ω : HDual × (ℕ → C(ℝ, ℝ))) : θ 0 ω = ω := Prod.ext (hlaws.1 ω.1) rfl
    have ha (u v : ℝ) (ω : HDual × (ℕ → C(ℝ, ℝ))) : θ (u + v) ω = θ u (θ v ω) := by
      change (G (.shift (u + v) 0) ω.1, ω.2) =
        (G (.shift u 0) (G (.shift v 0) ω.1), ω.2)
      exact Prod.ext (by simpa only [zero_add] using hlaws.2 u 0 v 0 ω.1) rfl
    have hcov (u : ℝ) (f g : L2)
        (hg : (g : Plane → ℝ) =ᵐ[volume] GreensCDRP.shiftFun (-u) 0 f) :
        (fun ω => Wp f (θ u ω)) =ᵐ[P] Wp g := by
      change (fun ω : HDual × (ℕ → C(ℝ, ℝ)) => W f (G (.shift u 0) ω.1)) =ᵐ[P] (fun ω => W g ω.1)
      simpa only [neg_neg, neg_zero] using hs (-u) 0 f g hg
    -- Retain F's Green field and C's noise base on the same product.
    obtain ⟨_, _, S, hSW, hSB, Z, hZ⟩ := hsetting
    have hZW : GreensCDRP.IsNormalizedGreenField P Wp Z := by
      rw [hSW] at hZ
      exact hZ
    obtain ⟨_, _, hprobability, _, B, _, _, _, _, hBθ, hproper, hother, hfield, hmix⟩ := hproduct
    obtain ⟨_, _, hinputs⟩ := hhorizon
    -- H11 uses exactly F's supplied Green field.
    obtain ⟨M, htop, hMP, hMW, hMZ, hMθ⟩ := KPZErgodicity.exists_sheModel_with_green
      P hc hborel Wp hw Z hZW θ hz ha (fun u => (e u).continuous) he hcov
    have hcompatible (s : ℝ) := GreensCDRP.Provider.isNoiseCompatible_noiseFiltration _ P Wp hw s
    exact ⟨hP, hc, hprobability, hw, hcompatible, Z, M, B, S, hZW,
      htop, hMP, hMW, hMZ, hMθ, hBθ, hproper, hother, hfield, hmix, hSW, hSB, hinputs⟩

end KPZHorizon
