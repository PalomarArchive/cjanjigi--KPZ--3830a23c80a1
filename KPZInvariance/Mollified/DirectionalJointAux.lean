module

public import KPZInvariance.Mollified.DirectionalScalarProvider
public import KPZInvariance.Mollified.PolymerLawIntegrals
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace KPZInvariance

/-- Positive continuous profile versions agreeing at each fixed spatial test
agree almost surely as profiles; this reconciles the versions in [BI-5.2]. -/
theorem positive_profile_versions_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [SFinite P] (Z Z' : Ω → PositiveProfile)
    (mZ : Measurable Z) (mZ' : Measurable Z')
    (h : ∀ x, (fun ω => (Z ω).1 x) =ᵐ[P] fun ω => (Z' ω).1 x) : Z =ᵐ[P] Z' := by
  have m₁ : Measurable (fun q : ℝ × Ω => (Z q.2).1 q.1) := continuous_eval.measurable.comp
    (((measurable_subtype_coe.comp mZ).comp measurable_snd).prodMk measurable_fst)
  have m₂ : Measurable (fun q : ℝ × Ω => (Z' q.2).1 q.1) := continuous_eval.measurable.comp
    (((measurable_subtype_coe.comp mZ').comp measurable_snd).prodMk measurable_fst)
  have hs := measurableSet_eq_fun m₁ m₂
  have hall := (Measure.ae_ae_comm (μ := (volume : Measure ℝ)) (ν := P) hs).mp
    (Filter.Eventually.of_forall h)
  filter_upwards [hall] with ω hω
  apply Subtype.ext
  have hf : ((Z ω).1 : ℝ → ℝ) = (Z' ω).1 :=
    MeasureTheory.Measure.eq_of_ae_eq hω (Z ω).1.continuous (Z' ω).1.continuous
  exact DFunLike.ext _ _ fun x => congrFun hf x

/-- Each actual insertion is the corresponding forcing or initial-slope
Gaussian coordinate at every fixed path; [BI-5.2] uses only this a.e. identity. -/
theorem polymer_insertion_process_agreement {Ω ι κ : Type*}
    [MeasurableSpace Ω] [Encodable ι] [Encodable κ]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (bW : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (b : HilbertBasis κ ℝ PolymerGaussianSpace)
    (ζ : Lp ℝ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] Lp ℝ 2 P)
    (hζ : ∀ y, (ζ (GaussianAnalysis.orientedIntervalTest y) : Ω → ℝ) =ᵐ[P] fun ω => S.B ω y)
    (hζiso : GaussianAnalysis.IsIsonormalProcess P (fun h => (ζ h : Ω → ℝ)))
    (hindep : IndepFun (fun ω h => (ζ h : Ω → ℝ) ω) (fun ω h => S.W h ω) P)
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0)
    (noise : PolymerNoise) (X : C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    let V := polymerGaussianProcess S ζ
    GaussianAnalysis.basisSeriesRepresentative b V (polymerInsertionDirection φ ε s T noise X) =ᵐ[P]
      match noise with
      | .forcing => GaussianAnalysis.basisSeriesRepresentative bW S.W (pathKernelDerivative φ ε s T X)
      | .initialSlope => fun ω => mollifiedSlope φ ε (S.B ω) (X ⟨T, T.2, le_rfl⟩) := by
  intro V
  have hV : GaussianAnalysis.IsIsonormalProcess P V :=
    polymer_gaussian_process_isonormal_provider P S ζ hζiso hindep
  have hr := (GaussianAnalysis.basisSeriesRepresentative_spec_provider P b V hV
    (polymerInsertionDirection φ ε s T noise X)).2.2
  have hw₀ : ∀ᵐ ω ∂P, S.W 0 ω = 0 :=
    (S.white_noise.2.2.2.1 0 0 0 0).mono fun ω hω => by
      simpa only [zero_smul, add_zero, zero_mul] using hω
  have hz₀ : ∀ᵐ ω ∂P, (ζ 0 : Ω → ℝ) ω = 0 :=
    (hζiso.2.2.2.1 0 0 0 0).mono fun ω hω => by
      simpa only [zero_smul, add_zero, zero_mul] using hω
  cases noise with
  | forcing =>
    filter_upwards [hr, hz₀, (path_pairing_eq_ae_provider P S bW φ ε s T X).2.1] with ω hr hz hw
    rw [hr]
    change S.W (pathKernelDerivative φ ε s T X) ω + (ζ 0 : Ω → ℝ) ω = _
    rw [hz, add_zero]
    exact hw.symm
  | initialSlope =>
    filter_upwards [hr, hw₀, (mollified_initial_realization_provider P S ζ hζ φ ε
      (X ⟨T, T.2, le_rfl⟩)).2] with ω hr hw hz
    rw [hr]
    change S.W 0 ω + (ζ (φ.slopeTest ε (X ⟨T, T.2, le_rfl⟩)) : Ω → ℝ) ω = _
    rw [hw, zero_add]
    exact hz.symm

/-- The basis representative evaluated along a continuous insertion map is
jointly measurable, the frozen-path Fubini input in [BI-5.2]. -/
theorem measurable_insertion_evaluation {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) (V : PolymerGaussianSpace → Ω → ℝ)
    (hV : GaussianAnalysis.IsIsonormalProcess P V) (b : HilbertBasis ι ℝ PolymerGaussianSpace)
    {T : ℝ≥0} (g : C(Icc (0 : ℝ) (T : ℝ), ℝ) → PolymerGaussianSpace) (hg : Continuous g) :
    Measurable (fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω =>
      GaussianAnalysis.basisSeriesRepresentative b V (g q.1) q.2) := by
  let : MeasurableSpace PolymerGaussianSpace := borel PolymerGaussianSpace
  let : BorelSpace PolymerGaussianSpace := ⟨rfl⟩
  have hs : Measurable (fun z : PolymerGaussianSpace × Ω =>
      GaussianAnalysis.basisSeriesRepresentative b V z.1 z.2) :=
    GaussianAnalysis.measurable_basisSeriesRepresentative_provider b V (fun i => hV.1 (b i))
  have mg : Measurable (fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω => (g q.1, q.2)) :=
    (hg.measurable.comp measurable_fst).prodMk measurable_snd
  exact hs.comp (f := fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω => (g q.1, q.2)) mg

end KPZInvariance
