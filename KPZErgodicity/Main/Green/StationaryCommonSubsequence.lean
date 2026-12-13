module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PathLaws.StochasticIntegral.ExplicitDensityProductAux

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace KPZErgodicity

-- L¹ convergence implies convergence in measure, by the standard eLp estimate.
private theorem tendstoInMeasure_of_integral_abs {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℕ → Ω → ℝ)
    (hf : ∀ n, Integrable (f n) μ)
    (h : Tendsto (fun n => ∫ ω, |f n ω| ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure μ f atTop (fun _ => 0) := by
  exact PathLaws.tendstoInMeasure_zero_of_integral_norm hf (by simpa only [Real.norm_eq_abs] using h)

-- At each stage, the finite set of codes has a common deterministic cutoff.
private theorem finite_stage {Ω I : Type*} [MeasurableSpace Ω] [Countable I]
    (μ : Measure Ω) (e : I → ℕ → Ω → ℝ)
    (h : ∀ i, TendstoInMeasure μ (e i) atTop (fun _ => 0)) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ k i,
      (Classical.choose (Countable.exists_injective_nat I)) i ≤ k →
      μ {ω | (2 : ℝ≥0∞)⁻¹ ^ k ≤ edist (e i (u k) ω) 0} ≤
        (2 : ℝ≥0∞)⁻¹ ^ k := by
  classical
  let c := Classical.choose (Countable.exists_injective_nat I)
  have hc : Function.Injective c := Classical.choose_spec (Countable.exists_injective_nat I)
  -- Convergence in measure supplies a common cutoff for the finitely many codes.
  have hstage (k : ℕ) : ∀ᶠ n in atTop, ∀ i, c i ≤ k →
      μ {ω | (2 : ℝ≥0∞)⁻¹ ^ k ≤ edist (e i n ω) 0} ≤
        (2 : ℝ≥0∞)⁻¹ ^ k := by
    have hfin : {i | c i ≤ k}.Finite := (Set.finite_le_nat k).preimage hc.injOn
    apply (eventually_all_finite hfin).2
    intro i hi
    obtain ⟨N, hN⟩ := ExistsSeqTendstoAe.exists_nat_measure_lt_two_inv (h i) k
    exact (eventually_ge_atTop N).mono hN
  choose N hN using fun k => eventually_atTop.1 (hstage k)
  -- Taking running maxima and adding the stage makes the choice strictly increasing.
  let u : ℕ → ℕ := fun k => (Finset.range (k + 1)).sup N + k
  have hu : StrictMono u := by
    apply strictMono_nat_of_lt_succ
    intro k
    dsimp [u]
    have hh : (Finset.range (k + 1)).sup N ≤ (Finset.range (k + 1 + 1)).sup N :=
      Finset.sup_mono (Finset.range_mono (by omega))
    omega
  refine ⟨u, hu, ?_⟩
  intro k i hi
  apply hN k (u k) ?_ i hi
  dsimp [u]
  exact le_trans (Finset.le_sup (f := N) (Finset.mem_range.mpr (by omega))) (Nat.le_add_right _ _)

/-- A common deterministic subsequence for countably many L¹-null sequences, using
`MeasureTheory.ExistsSeqTendstoAe.exists_nat_measure_lt_two_inv` and
`MeasureTheory.ae_eventually_notMem`. -/
theorem exists_common_subseq_of_integral_abs_tendsto_zero
    {Ω I : Type*} [MeasurableSpace Ω] [Countable I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (e : I → ℕ → Ω → ℝ)
    (he : ∀ i n, Integrable (e i n) μ)
    (h : ∀ i, Tendsto (fun n => ∫ ω, |e i n ω| ∂μ) atTop (𝓝 0)) :
    ∃ u : ℕ → ℕ, ∃ E : Set Ω, StrictMono u ∧ MeasurableSet E ∧ μ E = 1 ∧
      ∀ ω ∈ E, ∀ i, Tendsto (fun k => e i (u k) ω) atTop (𝓝 0) := by
  classical
  -- A finite-stage choice fixes one subsequence before any sample is chosen.
  obtain ⟨u, hu, hub⟩ := finite_stage μ e
    (fun i => tendstoInMeasure_of_integral_abs μ (e i) (he i) (h i))
  let c := Classical.choose (Countable.exists_injective_nat I)
  have hae (i : I) : ∀ᵐ ω ∂μ, Tendsto (fun k => e i (u k) ω) atTop (𝓝 0) := by
    let S : ℕ → Set Ω := fun k => if c i ≤ k then
      {ω | (2 : ℝ≥0∞)⁻¹ ^ k ≤ edist (e i (u k) ω) 0} else ∅
    have hS (k : ℕ) : μ (S k) ≤ (2 : ℝ≥0∞)⁻¹ ^ k := by
      by_cases hk : c i ≤ k
      · simpa only [S, ite_eq_left hk] using hub k i hk
      · simp [S, hk]
    have hsum : (∑' k, μ (S k)) ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hS)
      simpa only [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv] using
        ENNReal.ofNat_ne_top (n := 2)
    -- First Borel–Cantelli removes the finitely many large-error stages.
    filter_upwards [ae_eventually_notMem hsum] with ω hω
    apply EMetric.tendsto_atTop.mpr
    intro ε hε
    -- The geometric thresholds tend to zero, so the errors do too.
    have hp : Tendsto (fun k : ℕ => (2 : ℝ≥0∞)⁻¹ ^ k) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    have hpε : ∀ᶠ k in atTop, (2 : ℝ≥0∞)⁻¹ ^ k < ε :=
      hp.eventually (eventually_lt_nhds hε)
    have hc : ∀ᶠ k in atTop, c i ≤ k := eventually_ge_atTop (c i)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hω.and (hc.and hpε))
    refine ⟨N, fun k hk => ?_⟩
    obtain ⟨hs, hci, hsmall⟩ := hN k hk
    have hdist : edist (e i (u k) ω) 0 < (2 : ℝ≥0∞)⁻¹ ^ k := by
      simpa only [S, ite_eq_left hci, Set.mem_ofPred_eq, not_le] using hs
    exact hdist.trans hsmall
  -- A measurable null hull of the exceptional set supplies one full event.
  have hall : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun k => e i (u k) ω) atTop (𝓝 0) :=
    ae_all_iff.2 hae
  obtain ⟨N, hNsub, hNm, hNzero⟩ := exists_measurable_superset_of_null (ae_iff.1 hall)
  refine ⟨u, Nᶜ, hu, hNm.compl, ?_, ?_⟩
  · simp [measure_compl hNm (measure_ne_top μ N), hNzero]
  · intro ω hω i
    by_contra hbad
    exact hω (hNsub (by simpa using ⟨i, hbad⟩))

end KPZErgodicity
