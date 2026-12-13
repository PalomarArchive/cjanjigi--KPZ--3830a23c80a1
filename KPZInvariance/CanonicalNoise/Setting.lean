module

public import HermiteSobolev.Frozen.ProbabilitySpace.ExistsProbabilitySpaceModel
public import GreensCDRP.Frozen.Setting.ExistsRegularNormalizedGreenField
public import KPZInvariance.Frozen.BI.K1Setting.Setting
public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.CanonicalNoise.Identification
public import GaussianAnalysis.Isonormal.Completion
public import GaussianAnalysis.Isonormal.MeasurePreserving
public import PathLaws.Brownian.MeasureTransport
public import PathLaws.Brownian.IndependentCoordinates

/-! # Canonical product setting for Brownian invariance

The Borel product separates the prescribed white noise from the Brownian path.
Completion preserves their laws and independence (sec:WNsetting).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory HermiteSobolev

namespace KPZInvariance

/-- Independent Brownian initial data and the canonical white noise inhabit the
actual invariance setting on the completed whole product (`sec:WNsetting`). -/
theorem exists_canonical_product_invariance_setting_aux
    (ι : Inclusion) (μ : CanonicalMeasure ι)
    (W : L2 → HDual → ℝ) (hW : HermiteSobolev.IsWhiteNoise μ.val W)
    (Q : Measure (ℕ → C(ℝ, ℝ))) [IsProbabilityMeasure Q]
    (hBrownian : ∀ n : ℕ, PathLaws.IsTwoSidedBrownianReal
      (fun b : ℕ → C(ℝ, ℝ) => b n) Q) :
    let P₀ := μ.val.prod Q
    letI : MeasurableSpace (HDual × (ℕ → C(ℝ, ℝ))) :=
      inferInstanceAs (MeasurableSpace
        (NullMeasurableSpace (HDual × (ℕ → C(ℝ, ℝ))) P₀))
    let P : Measure (HDual × (ℕ → C(ℝ, ℝ))) := P₀.completion
    IsProbabilityMeasure P ∧ P.IsComplete ∧
    ∃ S : Setting P,
      S.W = (fun f ω => W f ω.1) ∧ S.B = (fun ω => ω.2 0) ∧
      ∃ Z : GreensCDRP.NormalizedGreenField (HDual × (ℕ → C(ℝ, ℝ))),
        GreensCDRP.IsNormalizedGreenField P S.W Z := by
  let : IsProbabilityMeasure μ.val := μ.property.1
  let P₀ := μ.val.prod Q
  -- Pull the fixed noise and Brownian coordinate to the Borel product.
  have hNoise₀ := GaussianAnalysis.isIsonormalProcess_comp_measurePreserving
    (measurePreserving_fst (μ := μ.val) (ν := Q))
    ((GreensCDRP.hermiteSobolev_isIsonormalProcess_iff μ.val W).mp hW)
  have hBrownian₀ := (hBrownian 0).comp_measurePreserving
    (measurePreserving_snd (μ := μ.val) (ν := Q))
  -- Independence concerns the entire measurable noise-coordinate map.
  have hCoordinates : Measurable (fun φ : HDual => fun f => W f φ) :=
    Measurable.of_eval (fun f => hW.1 f)
  have hIndependent₀ : IndepFun (fun ω : HDual × (ℕ → C(ℝ, ℝ)) => ω.2 0)
      (fun ω => fun f => W f ω.1) P₀ :=
    (indepFun_prod hCoordinates (measurable_pi_apply 0)).symm
  -- Complete the whole product while retaining the literal coordinates.
  have hNoise := GaussianAnalysis.isIsonormalProcess_completion P₀
    (fun f ω => W f ω.1) hNoise₀
  have hBrownian' := hBrownian₀.completion
  have hIndependent := (PathLaws.indepFun_completion_iff P₀
    (fun ω : HDual × (ℕ → C(ℝ, ℝ)) => ω.2 0)
    (fun ω => fun f => W f ω.1)).mpr hIndependent₀
  let : MeasurableSpace (HDual × (ℕ → C(ℝ, ℝ))) :=
    inferInstanceAs (MeasurableSpace
      (NullMeasurableSpace (HDual × (ℕ → C(ℝ, ℝ))) P₀))
  let P : Measure (HDual × (ℕ → C(ℝ, ℝ))) := P₀.completion
  have hP : IsProbabilityMeasure P :=
    ⟨(Measure.completion_apply P₀ Set.univ).trans (measure_univ : P₀ Set.univ = 1)⟩
  let : IsProbabilityMeasure P := hP
  have hWhite : GreensCDRP.IsWhiteNoise P (fun f ω => W f ω.1) :=
    (GreensCDRP.hermiteSobolev_isWhiteNoise_iff_aux P _).mp
      ((GreensCDRP.hermiteSobolev_isIsonormalProcess_iff P _).mpr hNoise)
  let S : Setting P :=
    { W := fun f ω => W f ω.1
      B := fun ω => ω.2 0
      white_noise := hWhite
      brownian := hBrownian'
      independent := hIndependent }
  -- Apply Green-field existence to this same white noise.
  obtain ⟨Z, hZ, _⟩ := GreensCDRP.exists_regular_normalizedGreenField _ P S.W S.white_noise
  exact ⟨hP, Measure.completion.isComplete P₀, S, rfl, rfl, Z, hZ⟩

/-- The invariance paper's standing setting is inhabited without assumptions
(`sec:prob-space`, `sec:WNsetting`). The Brownian coordinates form a Borel law. -/
theorem exists_completed_invariance_model_aux :
    ∃ (ι : Inclusion) (μ : CanonicalMeasure ι) (W : L2 → HDual → ℝ)
      (Q : Measure (ℕ → C(ℝ, ℝ))),
      HermiteSobolev.IsWhiteNoise μ.val W ∧ IsProbabilityMeasure Q ∧
      iIndepFun (fun n (b : ℕ → C(ℝ, ℝ)) => b n) Q ∧
      (∀ n : ℕ, PathLaws.IsTwoSidedBrownianReal
        (fun b : ℕ → C(ℝ, ℝ) => b n) Q) ∧
      (let P₀ := μ.val.prod Q
       letI : MeasurableSpace (HDual × (ℕ → C(ℝ, ℝ))) :=
         inferInstanceAs (MeasurableSpace
           (NullMeasurableSpace (HDual × (ℕ → C(ℝ, ℝ))) P₀))
       let P : Measure (HDual × (ℕ → C(ℝ, ℝ))) := P₀.completion
       IsProbabilityMeasure P ∧ P.IsComplete ∧
       ∃ S : Setting P,
         S.W = (fun f ω => W f ω.1) ∧ S.B = (fun ω => ω.2 0) ∧
         ∃ Z : GreensCDRP.NormalizedGreenField (HDual × (ℕ → C(ℝ, ℝ))),
           GreensCDRP.IsNormalizedGreenField P S.W Z) := by
  -- Choose the canonical model and independent Brownian Borel law once.
  obtain ⟨ι, _, _, μ, W, _, hW, _⟩ := exists_probability_space_model
  obtain ⟨Q, hQ, hInd, hBrownian⟩ :=
    PathLaws.exists_independent_two_sided_brownian_coordinates_aux
  let : IsProbabilityMeasure Q := hQ
  -- Assemble the setting on the prescribed completed whole product.
  exact ⟨ι, μ, W, Q, hW, hQ, hInd, hBrownian,
    exists_canonical_product_invariance_setting_aux ι μ W hW Q hBrownian⟩

end KPZInvariance

end

end
