module

public import ExtremeDecomposition.Frozen.Core.Barycentre.IsConvexMeasurableIsomorphism
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsSimplex
public import Mathlib.MeasureTheory.Measure.GiryMonad

@[expose] public section

open MeasureTheory Set

namespace ExtremeDecomposition

private theorem map_inverse {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (e : A ≃ᵐ B) (μ : ProbabilityMeasure B) : (μ.map e.symm).map e = μ := by
  apply Subtype.ext
  exact e.map_map_symm

private theorem extreme_transport {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (M : Set (ProbabilityMeasure Ω)) (N : Set (ProbabilityMeasure Ξ))
    (T : M ≃ N) (hT : IsConvexMeasurableIsomorphism M N T)
    (P : M) (hP : IsExtremePoint M P.val) : IsExtremePoint N (T P).val := by
  let e : M ≃ᵐ N := ⟨T, hT.1.1, hT.2.1⟩
  have he : (e : M → N) = T := rfl
  have hes : (e.symm : N → M) = T.symm := rfl
  refine ⟨(T P).property, ?_⟩
  intro ν hν
  -- Pull the representing law back and use extremality at P.
  have hback : IsBarycentre M (ν.map e.symm) P.val := by
    simpa only [hes, Equiv.symm_apply_apply] using hT.2.2 ν (T P) hν
  have hdirac : (ν.map e.symm : Measure M) = Measure.dirac P := hP.2 _ hback
  -- Push the Dirac identity forward again.
  have hforward := congrArg (Measure.map e) hdirac
  rw [ProbabilityMeasure.toMeasure_map, e.map_map_symm,
    Measure.map_dirac' e.measurable] at hforward
  simpa only [he] using hforward

private theorem simplex_transport {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (M : Set (ProbabilityMeasure Ω)) (N : Set (ProbabilityMeasure Ξ))
    (T : M ≃ N) (hT : IsConvexMeasurableIsomorphism M N T)
    (hext : ∀ P : M, IsExtremePoint M P.val ↔ IsExtremePoint N (T P).val)
    (hM : IsSimplex M) : IsSimplex N := by
  let e : M ≃ᵐ N := ⟨T, hT.1.1, hT.2.1⟩
  have he : (e : M → N) = T := rfl
  have hinv (R : N) : IsExtremePoint M (T.symm R).val ↔ IsExtremePoint N R.val := by
    simpa only [Equiv.apply_symm_apply] using hext (T.symm R)
  -- Pull back an arbitrary mixing law before transporting its barycentre.
  have hconvex : IsConvexClass N := by
    intro ν
    obtain ⟨P, hP⟩ := hM.1 (ν.map e.symm)
    refine ⟨T P, ?_⟩
    have h := hT.1.2 (ν.map e.symm) P hP
    have hinverse : (ν.map e.symm).map e = ν := map_inverse e ν
    simpa only [← he, hinverse] using h
  -- The extreme trace is the inverse map's preimage of the old trace.
  have htrace : MeasurableSet {R : N | R.val ∈ extremePoints N} := by
    have h := hM.2.1.preimage hT.2.1
    convert h using 1
    ext R
    exact (hinv R).symm
  refine ⟨hconvex, htrace, ?_⟩
  intro R
  obtain ⟨μ, hμ, hunique⟩ := hM.2.2 (T.symm R)
  -- Transport existence and concentration on extreme points.
  have hbary : IsBarycentre N (μ.map e) R.val := by
    simpa only [← he, show e (T.symm R) = R from T.apply_symm_apply R] using hT.1.2 μ (T.symm R) hμ.1
  have hconcentrated : IsConcentratedOn (μ.map e) {S : N | S.val ∈ extremePoints N} := by
    apply e.measurableEmbedding.ae_map_iff.mpr
    exact hμ.2.mono (fun P hP => (hext P).mp hP)
  refine ⟨μ.map e, ⟨hbary, hconcentrated⟩, ?_⟩
  intro ν hν
  -- Pull back a second representation and use uniqueness in M.
  have hbaryback : IsBarycentre M (ν.map e.symm) (T.symm R).val :=
    hT.2.2 ν R hν.1
  have hconcentratedback :
      IsConcentratedOn (ν.map e.symm) {P : M | P.val ∈ extremePoints M} := by
    apply e.symm.measurableEmbedding.ae_map_iff.mpr
    exact hν.2.mono (fun S hS => (hinv S).mpr hS)
  have heq : ν.map e.symm = μ := hunique _ ⟨hbaryback, hconcentratedback⟩
  have h := congrArg (fun ξ : ProbabilityMeasure M => ξ.map e) heq
  simpa only [map_inverse e ν] using h

/-- Dynkin §§2.1 and 12.2: an isomorphism transports extreme points and the simplex property. -/
theorem extreme_and_simplex_iff_of_convexMeasurableIsomorphism_provider
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (M : Set (ProbabilityMeasure Ω)) (N : Set (ProbabilityMeasure Ξ))
    (T : M ≃ N) (hT : IsConvexMeasurableIsomorphism M N T) :
    (∀ P : M, IsExtremePoint M P.val ↔ IsExtremePoint N (T P).val) ∧
      (IsSimplex M ↔ IsSimplex N) := by
  -- Apply the law and Dirac transport argument in both directions.
  have hext : ∀ P : M, IsExtremePoint M P.val ↔ IsExtremePoint N (T P).val := by
    intro P
    constructor
    · exact extreme_transport M N T hT P
    · intro hP
      simpa only [Equiv.symm_apply_apply] using
        extreme_transport N M T.symm ⟨hT.2, hT.1⟩ (T P) hP
  have hextinv : ∀ R : N, IsExtremePoint N R.val ↔ IsExtremePoint M (T.symm R).val := by
    intro R
    simpa only [Equiv.apply_symm_apply] using (hext (T.symm R)).symm
  -- Transport convexity, extreme traces, and unique representations in both directions.
  exact ⟨hext, simplex_transport M N T hT hext,
    simplex_transport N M T.symm ⟨hT.2, hT.1⟩ hextinv⟩

end ExtremeDecomposition

end
