module

public import GaussianAnalysis.MultipleIntegral.OrderedNorm
public import GaussianAnalysis.MultipleIntegral.Extension
public import GaussianAnalysis.MultipleIntegral.Zero
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

@[expose] public section

open MeasureTheory Set Filter

namespace GaussianAnalysis.MultipleIntegral

/-- The off-diagonal integral of a box of successive time cells factors into
the integral of its prefix and the last noise increment. Time separation is
sufficient, even when spatial coordinates coincide. This is the elementary
Wiener integral identity used in H, OCYchaos. -/
theorem integral_chronological_box_succ {E Ω : Type*}
    [MeasurableSpace E] [MeasurableSpace Ω]
    (μ : Measure E) [SigmaFinite μ] (P : Measure Ω)
    (W : Lp ℝ 2 μ → Ω → ℝ) (k : ℕ)
    (I : Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)) →L[ℝ] Lp ℝ 2 P)
    (J : Lp ℝ 2 (Measure.pi (fun _ : Fin (k + 1) => μ)) →L[ℝ] Lp ℝ 2 P)
    (hI : IsOffDiagonalMultipleWienerIntegral μ P W k I)
    (hJ : IsOffDiagonalMultipleWienerIntegral μ P W (k + 1) J)
    (τ : E → ℝ) (A : Fin (k + 1) → Set E)
    (hA : ∀ i, MeasurableSet (A i)) (hAf : ∀ i, μ (A i) ≠ ⊤)
    (hord : ∀ i j, i < j → ∀ z ∈ A i, ∀ w ∈ A j, τ z < τ w) :
    let A₀ : Fin k → Set E := fun i => A i.castSucc
    let hAp : (Measure.pi (fun _ : Fin (k + 1) => μ)) (univ.pi A) ≠ ⊤ := by
      rw [Measure.pi_pi]
      exact ENNReal.prod_ne_top fun i _ => hAf i
    let hA₀p : (Measure.pi (fun _ : Fin k => μ)) (univ.pi A₀) ≠ ⊤ := by
      rw [Measure.pi_pi]
      exact ENNReal.prod_ne_top fun i _ => hAf i.castSucc
    (J (indicatorConstLp 2 (MeasurableSet.univ_pi hA) hAp (1 : ℝ)) : Ω → ℝ) =ᵐ[P]
      fun ω => I (indicatorConstLp 2 (MeasurableSet.univ_pi (fun i => hA i.castSucc))
        hA₀p (1 : ℝ)) ω * W (indicatorConstLp 2 (hA (Fin.last k)) (hAf (Fin.last k)) 1) ω := by
  -- Distinct time cells are disjoint in the underlying noise space.
  have hd : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    apply disjoint_left.mpr
    intro z hzi hzj
    rcases lt_or_gt_of_ne hij with h | h
    · exact (lt_irrefl (τ z)) (hord i j h z hzi z hzj)
    · exact (lt_irrefl (τ z)) (hord j i h z hzj z hzi)
  have hd₀ : Pairwise (Function.onFun Disjoint (fun i : Fin k => A i.castSucc)) :=
    fun _ _ hij => hd (fun h => hij (Fin.ext (congrArg (fun i : Fin (k + 1) => i.val) h)))
  dsimp only
  filter_upwards [hJ A hA hAf (by rw [Measure.pi_pi]; exact ENNReal.prod_ne_top fun i _ => hAf i) hd,
    hI (fun i => A i.castSucc) (fun i => hA i.castSucc) (fun i => hAf i.castSucc)
      (by rw [Measure.pi_pi]; exact ENNReal.prod_ne_top fun i _ => hAf i.castSucc) hd₀] with ω hJω hIω
  rw [hJω, hIω, Fin.prod_univ_castSucc]

/-- On a sigma-finite atomless space a white noise admits all orders of
multiple Wiener integrals, including the empty order. This is the sequence
of Wiener integrals used in H, OCYchaos. -/
theorem exists_offDiagonal_integral_family {E Ω : Type*}
    [MeasurableSpace E] [MeasurableSpace Ω] (μ : Measure E) [SigmaFinite μ]
    (hμ : IsAtomlessMeasure μ) (P : Measure Ω) (W : Lp ℝ 2 μ → Ω → ℝ)
    (hW : IsWhiteNoise μ P W) :
    ∃ I : (k : ℕ) → Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)) →L[ℝ] Lp ℝ 2 P,
      ∀ k, IsOffDiagonalMultipleWienerIntegral μ P W k (I k) := by
  have h (k : ℕ) : ∃ I, IsOffDiagonalMultipleWienerIntegral μ P W k I := by
    let := hW.2.1.isProbabilityMeasure
    cases k with
    | zero => exact (exists_isOffDiagonalMultipleWienerIntegral_zero μ P W)
    | succ k =>
      obtain ⟨I, hI, _⟩ := exists_isOffDiagonalMultipleWienerIntegral_succ μ hμ P W hW k
      exact ⟨I, hI⟩
  exact Classical.axiomOfChoice h


/-- A function whose integrals vanish on a generating π-system and on the
whole space vanishes almost everywhere. This localizes the density
argument for chronological kernels in H, OCYchaos. -/
theorem ae_eq_zero_of_setIntegral_eq_zero_on_piSystem
    {E : Type*} [mE : MeasurableSpace E] (ν : Measure E) [IsFiniteMeasure ν]
    (C : Set (Set E)) (hC : MeasurableSpace.generateFrom C = mE) (hpi : IsPiSystem C)
    (f : E → ℝ) (hf : Integrable f ν) (hz : ∫ z, f z ∂ν = 0)
    (hzero : ∀ s ∈ C, ∫ z in s, f z ∂ν = 0) :
    f =ᵐ[ν] 0 := by
  apply hf.ae_eq_zero_of_forall_setIntegral_eq_zero
  suffices h : ∀ s : Set E, MeasurableSet s → ∫ z in s, f z ∂ν = 0 from
    fun s hs _ => h s hs
  intro s hs
  induction s, hs using MeasurableSpace.induction_on_inter hC.symm hpi with
  | empty => simp only [Measure.restrict_empty, integral_zero_measure]
  | basic s hs => exact hzero s hs
  | compl s hs ih => rw [setIntegral_compl hs hf, hz, ih, sub_zero]
  | iUnion s hd hm ih =>
    rw [integral_iUnion hm hd hf.integrableOn]
    simp only [ih, tsum_zero]

/-- Density on a countable union of finite-measure boxes can be checked
on the intersections with a generating π-system. This is the local
density criterion for the time-ordered boxes in H, OCYchaos. -/
theorem mem_topologicalClosure_of_piSystem_cover
    {E N : Type*} [mE : MeasurableSpace E] [Countable N]
    (ν : Measure E) (C : Set (Set E))
    (hC : MeasurableSpace.generateFrom C = mE) (hpi : IsPiSystem C)
    (V : Submodule ℝ (Lp ℝ 2 ν))
    (B : N → Set E) (hB : ∀ n, MeasurableSet (B n)) (hBf : ∀ n, ν (B n) ≠ ⊤)
    (hBmem : ∀ n, indicatorConstLp 2 (hB n) (hBf n) (1 : ℝ) ∈ V)
    (hCmem : ∀ n s (hs : MeasurableSet s), s ∈ C →
      indicatorConstLp 2 (hs.inter (hB n))
        (ne_top_of_le_ne_top (hBf n) (measure_mono inter_subset_right)) (1 : ℝ) ∈ V)
    (f : Lp ℝ 2 ν) (hf : ∀ᵐ z ∂ν, z ∉ ⋃ n, B n → f z = 0) :
    f ∈ V.topologicalClosure := by
  rw [← V.orthogonal_orthogonal_eq_closure]
  apply (Vᗮ.mem_orthogonal f).mpr
  intro g hg
  have horth (s : Set E) (hs : MeasurableSet s) (hfin : ν s ≠ ⊤)
      (hm : indicatorConstLp 2 hs hfin (1 : ℝ) ∈ V) :
      ∫ z in s, g z ∂ν = 0 := by
    rw [← L2.inner_indicatorConstLp_one hs hfin]
    exact (V.mem_orthogonal g).mp hg _ hm
  have hBzero (n : N) : (g : E → ℝ) =ᵐ[ν.restrict (B n)] 0 := by
    let : IsFiniteMeasure (ν.restrict (B n)) := isFiniteMeasure_restrict.mpr (hBf n)
    have hG : Integrable (g : E → ℝ) (ν.restrict (B n)) :=
      ((Lp.memLp g).mono_measure Measure.restrict_le_self).integrable (by norm_num)
    apply ae_eq_zero_of_setIntegral_eq_zero_on_piSystem _ C hC hpi _ hG
      (horth (B n) (hB n) (hBf n) (hBmem n))
    intro s hs
    have hsm : MeasurableSet s :=
      hC ▸ MeasurableSpace.measurableSet_generateFrom hs
    rw [Measure.restrict_restrict hsm]
    exact horth _ (hsm.inter (hB n)) _ (hCmem n s hsm hs)
  have hu : ∀ᵐ z ∂ν.restrict (⋃ n, B n), g z = 0 :=
    (ae_restrict_iUnion_iff B _).mpr hBzero
  have he : ∀ᵐ z ∂ν, z ∈ ⋃ n, B n → g z = 0 :=
    (ae_restrict_iff' (MeasurableSet.iUnion hB)).mp hu
  rw [L2.inner_def]
  calc
    _ = ∫ z, (0 : ℝ) ∂ν := by
      apply integral_congr_ae
      filter_upwards [he, hf] with z hg' hf'
      rw [Real.inner_apply]
      by_cases h : z ∈ ⋃ n, B n
      · rw [hg' h, zero_mul]
      · rw [hf' h, mul_zero]
    _ = 0 := integral_zero _ _

end GaussianAnalysis.MultipleIntegral

end
