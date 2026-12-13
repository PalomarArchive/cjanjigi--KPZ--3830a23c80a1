module

public import KPZErgodicity.Frozen.Main.BrownianRestart.FiniteStartLawMeasurable
public import KPZErgodicity.Main.Busemann.CesaroBaseMarginal

@[expose] public section

/-! Construction of the finite-start and normalized Cesàro laws in `lm:tight`. -/

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory

/-- The finite-start laws in `lm:tight` form measurable probability kernels on
every closed start interval, with the original noise marginal. The same physical
family is used at all cuts, including a start equal to the cut. -/
theorem finite_start_law_kernels
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (hdense : Dense D)
    (U : BrownianStartFamily Ω)
    (hU : ∀ S lam : ℝ, ∀ᵐ p ∂P.prod BM,
      is_brownian_start_solution (Z p.1) p.2 lam S (U (S, lam) p)) :
    ∃ (hreadout : ∀ (T : ℝ) (R : Set.Iic T),
        AEMeasurable (finiteStartLawReadout D T U R) (P.prod BM))
      (hkernel : ∀ T : ℝ,
        Measurable (fun R => finiteStartLaw P BM D T U R (hreadout T R))),
      ∀ (T : ℝ) (R : Set.Iic T),
        IsProbabilityMeasure (finiteStartLaw P BM D T U R (hreadout T R)) ∧
        (finiteStartLawKernel P BM D T U (hreadout T) (hkernel T) R).map
          (Prod.fst : FiniteStartLawSpace Ω D T → Ω) = P := by
  -- The accepted arbitrary-version law theorem applies on the closed interval.
  have hcut (T : ℝ) := KPZErgodicity.finite_start_law_measurable
    P W hW Z hZ BM hBM D (Set.to_countable D) hdense T U hU
  -- Select the readout proofs for all deterministic cuts without changing U.
  choose hreadout hkernel hprob using hcut
  refine ⟨hreadout, hkernel, ?_⟩
  intro T R
  -- The readout retains the noise coordinate, so its law has marginal P.
  exact ⟨hprob T R, finiteStartLaw_map_fst P BM D T U R (hreadout T R)⟩

/-- The construction preceding tightness in `lm:tight`: one jointly measurable
Brownian-start family supplies all finite-start kernels and normalized Cesàro
probability laws, each with the canonical noise marginal. -/
theorem exists_cesaro_start_law_kernel
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (hdense : Dense D) :
    ∃ (U : BrownianStartFamily HermiteSobolev.HDual)
      (hreadout : ∀ (T : ℝ) (R : Set.Iic T),
        AEMeasurable (finiteStartLawReadout D T U R) (P.1.prod BM))
      (hkernel : ∀ T : ℝ,
        Measurable (fun R => finiteStartLaw P.1 BM D T U R (hreadout T R))),
      (∀ S lam : ℝ, ∀ᵐ p ∂P.1.prod BM,
        is_brownian_start_solution (Z p.1) p.2 lam S (U (S, lam) p)) ∧
      Measurable (fun q : (ℝ × ℝ) × BrownianStartSample HermiteSobolev.HDual =>
        U q.1 q.2) ∧
      (∀ (T : ℝ) (R : Set.Iic T),
        IsProbabilityMeasure (finiteStartLaw P.1 BM D T U R (hreadout T R)) ∧
        (finiteStartLawKernel P.1 BM D T U (hreadout T) (hkernel T) R).map
          (Prod.fst : FiniteStartLawSpace HermiteSobolev.HDual D T →
            HermiteSobolev.HDual) = P.1) ∧
      (∀ (T : ℝ) (R : Set.Iio T),
        IsProbabilityMeasure (finiteStartCesaroLaw P.1 BM D T U
          (hreadout T) (hkernel T) R) ∧
        (finiteStartCesaroLaw P.1 BM D T U (hreadout T) (hkernel T) R).map
          (Prod.fst : FiniteStartLawSpace HermiteSobolev.HDual D T →
            HermiteSobolev.HDual) = P.1) := by
  -- The canonical-law characterization includes probability mass one.
  let : IsProbabilityMeasure P.1 := P.2.1
  -- Choose the sealed jointly measurable physical family once for all starts.
  obtain ⟨U, hUm, hU⟩ :=
    exists_measurable_brownian_start_family_provider P.1 W hW Z hZ BM hBM
  -- Assemble every closed-interval kernel from that same family.
  obtain ⟨hreadout, hkernel, hfinite⟩ :=
    finite_start_law_kernels P.1 W hW Z hZ BM hBM D hdense U hU
  refine ⟨U, hreadout, hkernel, hU, hUm, hfinite, ?_⟩
  intro T R
  -- The accepted normalization and marginal results apply for every R < T.
  have hprob := finiteStartCesaroLaw_isProbabilityMeasure
    P.1 BM D T U (hreadout T) (hkernel T) R
  have hmarginal := finiteStartCesaroLaw_map_fst
    P.1 BM D T U (hreadout T) (hkernel T) R
  exact ⟨hprob, hmarginal⟩

end KPZErgodicity

end
