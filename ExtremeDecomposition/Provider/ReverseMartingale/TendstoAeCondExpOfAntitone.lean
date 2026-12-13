module

public import ExtremeDecomposition.ReverseMartingaleAux

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal MeasureTheory Topology

namespace ExtremeDecomposition

/-- Conditional expectations of an integrable real function on decreasing σ-algebras
converge almost surely to the conditional expectation on their intersection.
This is the reverse martingale limit used in Dynkin's Corollary to Lemma 4.2,
(5.2), Theorem 7.1(c), and (9.6). The full event may depend on `P` and `f`. -/
theorem tendsto_ae_condExp_of_antitone_provider {Ω : Type*} [m0 : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : ℕ → MeasurableSpace Ω)
    (hℱ : Antitone ℱ) (hℱ_le : ∀ n, ℱ n ≤ m0) (f : Ω → ℝ) (hf : Integrable f P) :
    ∀ᵐ ω ∂P, Tendsto (fun n => P[f|ℱ n] ω) atTop (𝓝 (P[f|⨅ n, ℱ n] ω)) := by
  -- Doob's estimates for the finite reversed blocks bound all rational
  -- upcrossings simultaneously on one full event.
  have hup : ∀ᵐ ω ∂P, ∀ a b : ℚ, a < b →
      upcrossings a b (fun n => P[f|ℱ n]) ω < ∞ := by
    simp only [ae_all_iff, eventually_imp_distrib_left]
    intro a b hab
    exact ae_upcrossings_condExp_lt_top_of_antitone P ℱ hℱ hℱ_le f a b (Rat.cast_lt.mpr hab)
  -- The L¹ bound excludes infinite limits, so finite upcrossings imply
  -- existence of a finite almost-sure limit.
  obtain ⟨R, hR⟩ := (hf.uniformIntegrable_condExp hℱ_le).2
  have hex : ∀ᵐ ω ∂P, ∃ c, Tendsto (fun n => P[f|ℱ n] ω) atTop (𝓝 c) := by
    filter_upwards [hup, ae_bdd_liminf_atTop_of_eLpNorm_bdd one_ne_zero hR] with ω hω hnorm
    exact tendsto_of_uncrossing_lt_top hnorm hω
  -- A subsequence of the L¹-convergent sequence converges almost surely to
  -- the conditional expectation on the intersection, identifying the limit.
  have hmeasure := tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
    (tendsto_eLpNorm_condExp_of_antitone_integrable P ℱ hℱ hℱ_le f hf)
  obtain ⟨ns, hns, hsub⟩ := hmeasure.exists_seq_tendsto_ae
  filter_upwards [hex, hsub] with ω hω hsubω
  obtain ⟨c, hc⟩ := hω
  have heq := tendsto_nhds_unique (hc.comp hns.tendsto_atTop) hsubω
  exact heq ▸ hc

end ExtremeDecomposition
