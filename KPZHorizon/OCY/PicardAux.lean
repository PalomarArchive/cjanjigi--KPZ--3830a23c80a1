module

public import GaussianAnalysis.MultipleIntegral.IteratedIto
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import KPZHorizon.Frozen.OCY.Chaos.SdRowInterval
public import PathLaws.StochasticIntegral.L2

@[expose] public section

open MeasureTheory ProbabilityTheory PathLaws GaussianAnalysis Set Filter
open scoped NNReal ENNReal

namespace KPZHorizon.Picard

/-- The elementary step in the ordered Itô iteration, H, OCYchaos. The time
cells are successive, and their row indices may repeat. The product of the
prefix increments is the predictable coefficient on the last cell. -/
theorem chronological_box_ito_succ
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
    {U : Iic T → Ω → EuclideanSpace ℝ ι}
    (hU : IsBrownianVectorOn ℱ 1 T U P) (row : ι → ℤ) (x : ℝ)
    (W : Lp ℝ 2 sdNoiseMeasure → Ω → ℝ)
    (hrow : ∀ (j : ι) (s t : Iic T), s ≤ t →
      W (sdRowInterval (row j) (x + (s.1 : ℝ)) (x + (t.1 : ℝ))) =ᵐ[P]
        fun ω => U t ω j - U s ω j)
    (k : ℕ) (I : (j : ℕ) →
      Lp ℝ 2 (Measure.pi (fun _ : Fin j => sdNoiseMeasure)) →L[ℝ] Lp ℝ 2 P)
    (hI : ∀ j, IsOffDiagonalMultipleWienerIntegral sdNoiseMeasure P W j (I j))
    (r : Fin (k + 1) → ι) (a b : Fin (k + 1) → Iic T)
    (hab : ∀ i, a i ≤ b i) (hsep : ∀ i j, i < j → b i ≤ a j) :
    let A (i : Fin (k + 1)) : Set (ℤ × ℝ) :=
      {row (r i)} ×ˢ Ioc (x + ((a i).1 : ℝ)) (x + ((b i).1 : ℝ))
    let hA : ∀ i, MeasurableSet (A i) := fun i =>
      (measurableSet_singleton (row (r i))).prod measurableSet_Ioc
    let hAf : ∀ i, sdNoiseMeasure (A i) ≠ ∞ := fun i => by simp [A, sdNoiseMeasure, Measure.prod_prod]
    let hAp : (Measure.pi (fun _ : Fin (k + 1) => sdNoiseMeasure)) (univ.pi A) ≠ ∞ := by
      let : SigmaFinite sdNoiseMeasure := by unfold sdNoiseMeasure; infer_instance
      rw [Measure.pi_pi]
      exact ENNReal.prod_ne_top fun i _ => hAf i
    let C : Ω → ℝ := fun ω => ∏ i : Fin k,
      (U (b i.castSucc) ω (r i.castSucc) - U (a i.castSucc) ω (r i.castSucc))
    ∃ f : elementaryIntegralDomain ℱ T P,
      MemLp C 2 P ∧
      (∀ᵐ z ∂timeProbabilityMeasure T P,
        f.1 z = if (a (Fin.last k)).1 < z.1 ∧ z.1 ≤ (b (Fin.last k)).1 then C z.2 else 0) ∧
      brownianIntegralL2 hU (r (Fin.last k)) ⟨T, le_rfl⟩ f =
        I (k + 1) (indicatorConstLp 2 (MeasurableSet.univ_pi hA) hAp (1 : ℝ)) := by
  classical
  let := hU.probability
  let : SigmaFinite sdNoiseMeasure := by unfold sdNoiseMeasure; infer_instance
  let A (i : Fin (k + 1)) : Set (ℤ × ℝ) :=
      {row (r i)} ×ˢ Ioc (x + ((a i).1 : ℝ)) (x + ((b i).1 : ℝ))
  let hA (i : Fin (k + 1)) : MeasurableSet (A i) :=
    (measurableSet_singleton (row (r i))).prod measurableSet_Ioc
  have hAf (i : Fin (k + 1)) : sdNoiseMeasure (A i) ≠ ∞ := by
    simp [A, sdNoiseMeasure, Measure.prod_prod]
  have hAp : (Measure.pi (fun _ : Fin (k + 1) => sdNoiseMeasure)) (univ.pi A) ≠ ∞ := by
    rw [Measure.pi_pi]
    exact ENNReal.prod_ne_top fun i _ => hAf i
  let C : Ω → ℝ := fun ω => ∏ i : Fin k,
    (U (b i.castSucc) ω (r i.castSucc) - U (a i.castSucc) ω (r i.castSucc))
  have horder (i j : Fin (k + 1)) (hij : i < j) (z : ℤ × ℝ) (hz : z ∈ A i)
      (w : ℤ × ℝ) (hw : w ∈ A j) : z.2 < w.2 := by
    have h : x + ((b i).1 : ℝ) ≤ x + ((a j).1 : ℝ) := by
      have hs : ((b i).1 : ℝ) ≤ ((a j).1 : ℝ) := NNReal.coe_le_coe.mpr (hsep i j hij)
      linarith only [hs]
    exact (hz.2.2.trans h).trans_lt hw.2.1
  have hd : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact (lt_irrefl z.2) (horder i j h z hi z hj)
    · exact (lt_irrefl z.2) (horder j i h z hj z hi)
  have hprefix : Pairwise (Function.onFun Disjoint (fun i : Fin k => A i.castSucc)) :=
    fun _ _ hij => hd (fun h => hij (Fin.ext (congrArg (fun i : Fin (k + 1) => i.val) h)))
  have hrows : ∀ᵐ ω ∂P, ∀ i,
      W (indicatorConstLp 2 (hA i) (hAf i) (1 : ℝ)) ω =
        U (b i) ω (r i) - U (a i) ω (r i) :=
    ae_all_iff.mpr fun i => hrow (r i) (a i) (b i) (hab i)
  -- The prefix integral proves square integrability of the predictable coefficient.
  let A₀ : Fin k → Set (ℤ × ℝ) := fun i => A i.castSucc
  have hA₀p : (Measure.pi (fun _ : Fin k => sdNoiseMeasure)) (univ.pi A₀) ≠ ∞ := by
    rw [Measure.pi_pi]
    exact ENNReal.prod_ne_top fun i _ => hAf i.castSucc
  let g := I k (indicatorConstLp 2 (MeasurableSet.univ_pi (fun i => hA i.castSucc))
    hA₀p (1 : ℝ))
  have hg : (g : Ω → ℝ) =ᵐ[P] C := by
    filter_upwards [hI k A₀ (fun i => hA i.castSucc) (fun i => hAf i.castSucc) hA₀p hprefix,
      hrows] with ω hω hr
    change g ω = _ at hω
    rw [hω]
    exact Finset.prod_congr rfl fun i _ => hr i.castSucc
  have hC : MemLp C 2 P := (memLp_congr_ae hg).mp (Lp.memLp g)
  have hCmeas : Measurable[ℱ (a (Fin.last k)).1] C := by
    apply Finset.measurable_prod (f := fun (i : Fin k) ω =>
      U (b i.castSucc) ω (r i.castSucc) - U (a i.castSucc) ω (r i.castSucc))
    intro i _
    have hb := hsep i.castSucc (Fin.last k) (Fin.castSucc_lt_last i)
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (r i.castSucc)).measurable.comp
        ((hU.adapted (b i.castSucc)).mono (ℱ.mono hb) le_rfl)).sub
      ((EuclideanSpace.proj (𝕜 := ℝ) (r i.castSucc)).measurable.comp
        ((hU.adapted (a i.castSucc)).mono (ℱ.mono ((hab _).trans hb)) le_rfl))
  let H : PredictableElementary ℱ T P :=
    { count := 1
      left := fun _ => a (Fin.last k)
      right := fun _ => b (Fin.last k)
      left_le_right := fun _ => hab _
      coeff := fun _ => C
      measurable_coeff := fun _ => hCmeas
      memLp_coeff := fun _ => hC }
  let f : elementaryIntegralDomain ℱ T P :=
    elementaryDomainInclusion ⟨H.memLp_process_provider.toLp _, H,
      H.memLp_process_provider.coeFn_toLp⟩
  have hf : ∀ᵐ z ∂timeProbabilityMeasure T P, f.1 z = H.process z.1 z.2 :=
    H.memLp_process_provider.coeFn_toLp
  refine ⟨f, hC, hf.mono (fun z hz => ?_), ?_⟩
  · simpa only [PredictableElementary.process, Fin.sum_univ_one, H] using hz
  · -- At the right endpoint the Brownian sum is the last increment times the prefix.
    apply Lp.ext
    filter_upwards [brownianIntegralL2_elementary_provider hU (r (Fin.last k))
      ⟨T, le_rfl⟩ H f hf,
      GaussianAnalysis.MultipleIntegral.integral_chronological_box_succ
        sdNoiseMeasure P W k (I k) (I (k + 1)) (hI k) (hI (k + 1))
        Prod.snd A hA hAf horder, hg, hrows] with ω hω hprod hgw hr
    change _ = I (k + 1) (indicatorConstLp 2 (MeasurableSet.univ_pi hA) hAp 1) ω
    rw [hω, PredictableElementary.brownianSum]
    change (∑ j : Fin 1, H.coeff j ω * (U (min (H.right j) ⟨T, le_rfl⟩) ω _ -
      U (min (H.left j) ⟨T, le_rfl⟩) ω _)) = _
    simp only [Fin.sum_univ_one, H, min_eq_left (show a (Fin.last k) ≤ ⟨T, le_rfl⟩ from (a _).2),
      min_eq_left (show b (Fin.last k) ≤ ⟨T, le_rfl⟩ from (b _).2)]
    change I (k + 1) (indicatorConstLp 2 (MeasurableSet.univ_pi hA) hAp 1) ω =
      g ω * _ at hprod
    rw [hprod, hgw, hr]


/-- The forward time coordinate of a row window maps into the noise measure
used for H, OCYchaos. -/
theorem map_forward_time_coord_le (r : ℤ) (x : ℝ) (T : ℝ≥0) :
    Measure.map (fun u : ℝ≥0 => (r, x + (u : ℝ)))
      (Measure.map Real.toNNReal (volume.restrict (Icc (0 : ℝ) (T : ℝ)))) ≤ sdNoiseMeasure := by
  let S := (volume : Measure ℝ).restrict (Icc 0 (T : ℝ))
  let f := fun u : ℝ≥0 => (r, x + (u : ℝ))
  have hf : Measurable f := by dsimp only [f]; fun_prop
  have hg : Measurable (fun v : ℝ => (r, x + v)) := by fun_prop
  change Measure.map f (Measure.map Real.toNNReal S) ≤ sdNoiseMeasure
  rw [Measure.map_map hf measurable_real_toNNReal]
  have he : f ∘ Real.toNNReal =ᵐ[S] fun v : ℝ => (r, x + v) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc]
      with v hv
    change (r, x + (v.toNNReal : ℝ)) = _
    rw [Real.coe_toNNReal v hv.1]
  rw [Measure.map_congr he]
  refine (Measure.map_mono (Measure.restrict_le_self : S ≤ volume) hg).trans ?_
  have hcomp : (fun v : ℝ => (r, x + v)) = Prod.mk r ∘ (fun v : ℝ => x + v) := rfl
  rw [hcomp, ← Measure.map_map measurable_prodMk_left (by fun_prop),
    (measurePreserving_add_left (volume : Measure ℝ) x).map_eq, ← Measure.dirac_prod]
  unfold sdNoiseMeasure
  exact Measure.prod_mono (Measure.le_sum (fun j : ℤ => Measure.dirac j) r) le_rfl

/-- The time-probability measure for a forward row window maps into the
counting-by-Lebesgue noise measure times the given probability measure.
This is the coordinate transport from H, Yrep to OCYchaos. -/
theorem map_forward_time_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (r : ℤ) (x : ℝ) (T : ℝ≥0) :
    Measure.map (fun z : ℝ≥0 × Ω => ((r, x + (z.1 : ℝ)), z.2))
      (timeProbabilityMeasure T P) ≤ sdNoiseMeasure.prod P := by
  let S := (volume : Measure ℝ).restrict (Icc 0 (T : ℝ))
  let f := fun u : ℝ≥0 => (r, x + (u : ℝ))
  have hf : Measurable f := by dsimp only [f]; fun_prop
  change Measure.map (Prod.map f id) ((Measure.map Real.toNNReal S).prod P) ≤ _
  rw [← Measure.map_prod_map _ _ hf measurable_id, Measure.map_id]
  exact Measure.prod_mono (map_forward_time_coord_le r x T) le_rfl

/-- Pull a product-space L² section back to the time and sample coordinates
of one Brownian row. This is the last-coordinate substitution in H, OCYchaos. -/
noncomputable def pullForwardRow {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [SFinite P] (r : ℤ) (x : ℝ) (T : ℝ≥0) :
    Lp ℝ 2 (sdNoiseMeasure.prod P) →L[ℝ] Lp ℝ 2 (timeProbabilityMeasure T P) := by
  let f := fun z : ℝ≥0 × Ω => ((r, x + (z.1 : ℝ)), z.2)
  let h : MeasurePreserving f (timeProbabilityMeasure T P)
      (Measure.map f (timeProbabilityMeasure T P)) :=
    ⟨by dsimp only [f]; fun_prop, rfl⟩
  exact (Lp.compMeasurePreservingₗᵢ ℝ f h).toContinuousLinearMap ∘L
    Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top
      (by rw [one_smul]; exact map_forward_time_le P r x T)

/-- Pullback represents the same section at the shifted coordinate of the
specified row, as in the forward iteration in H, OCYchaos. -/
theorem pullForwardRow_ae {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (r : ℤ) (x : ℝ) (T : ℝ≥0) (g : Lp ℝ 2 (sdNoiseMeasure.prod P)) :
    (pullForwardRow P r x T g : ℝ≥0 × Ω → ℝ) =ᵐ[timeProbabilityMeasure T P]
      fun z => g ((r, x + (z.1 : ℝ)), z.2) := by
  let f := fun z : ℝ≥0 × Ω => ((r, x + (z.1 : ℝ)), z.2)
  let h : MeasurePreserving f (timeProbabilityMeasure T P)
      (Measure.map f (timeProbabilityMeasure T P)) :=
    ⟨by dsimp only [f]; fun_prop, rfl⟩
  let H : Measure.map f (timeProbabilityMeasure T P) ≤ (1 : ℝ≥0∞) • sdNoiseMeasure.prod P :=
    by rw [one_smul]; exact map_forward_time_le P r x T
  let v := Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top H g
  exact (Lp.coeFn_compMeasurePreserving v h).trans
    (h.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top H g))


/-- Apply the previous-order Wiener integral to sections with fixed last time
and row, then express the resulting input in forward Brownian coordinates.
This is the section map in the successor step of H, OCYchaos. -/
noncomputable def lastSectionOnRow {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (k : ℕ) (T : ℝ≥0) (x : ℝ) (r : ℤ)
    (I : Lp ℝ 2 (Measure.pi (fun _ : Fin k => sdNoiseMeasure)) →L[ℝ] Lp ℝ 2 P) :
    Lp ℝ 2 (Measure.pi (fun _ : Fin (k + 1) => sdNoiseMeasure)) →L[ℝ]
      Lp ℝ 2 (timeProbabilityMeasure T P) :=
  let : SigmaFinite sdNoiseMeasure := by unfold sdNoiseMeasure; infer_instance
  pullForwardRow P r x T ∘L
    MultipleIntegral.applyL2Sections sdNoiseMeasure _ P I ∘L
      (Lp.compMeasurePreservingₗᵢ ℝ _ (MultipleIntegral.measurePreserving_snoc
        sdNoiseMeasure k)).toContinuousLinearMap

/-- On a rectangle, the last section is the prefix integral multiplied by
the indicator of the last side. This gives the elementary section formula
before the L² extension of H, OCYchaos. -/
theorem lastSectionOnRow_box {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (k : ℕ) (T : ℝ≥0) (x : ℝ) (r : ℤ)
    (I : Lp ℝ 2 (Measure.pi (fun _ : Fin k => sdNoiseMeasure)) →L[ℝ] Lp ℝ 2 P)
    (A : Fin (k + 1) → Set (ℤ × ℝ)) (hA : ∀ i, MeasurableSet (A i))
    (hAf : ∀ i, sdNoiseMeasure (A i) ≠ ∞) :
    let A₀ : Fin k → Set (ℤ × ℝ) := fun i => A i.castSucc
    let hAf₀ : (Measure.pi (fun _ : Fin k => sdNoiseMeasure)) (univ.pi A₀) ≠ ∞ := by
      let : SigmaFinite sdNoiseMeasure := by unfold sdNoiseMeasure; infer_instance
      rw [Measure.pi_pi]
      exact ENNReal.prod_ne_top fun i _ => hAf i.castSucc
    let hAp : (Measure.pi (fun _ : Fin (k + 1) => sdNoiseMeasure)) (univ.pi A) ≠ ∞ := by
      let : SigmaFinite sdNoiseMeasure := by unfold sdNoiseMeasure; infer_instance
      rw [Measure.pi_pi]
      exact ENNReal.prod_ne_top fun i _ => hAf i
    (lastSectionOnRow P k T x r I
      (indicatorConstLp 2 (MeasurableSet.univ_pi hA) hAp (1 : ℝ)) : ℝ≥0 × Ω → ℝ) =ᵐ[
        timeProbabilityMeasure T P]
      {p | (r, x + (p.1 : ℝ)) ∈ A (Fin.last k)}.indicator
        (fun p => I (indicatorConstLp 2 (MeasurableSet.univ_pi (fun i => hA i.castSucc))
          hAf₀ (1 : ℝ)) p.2) := by
  classical
  let : SigmaFinite sdNoiseMeasure := by unfold sdNoiseMeasure; infer_instance
  let Q := Measure.pi (fun _ : Fin k => sdNoiseMeasure)
  let A₀ : Fin k → Set (ℤ × ℝ) := fun i => A i.castSucc
  have hm₀ : MeasurableSet (univ.pi A₀) := MeasurableSet.univ_pi fun i => hA i.castSucc
  have hf₀ : Q (univ.pi A₀) ≠ ∞ := by
    dsimp only [Q]
    rw [Measure.pi_pi]
    exact ENNReal.prod_ne_top fun i _ => hAf i.castSucc
  have hAp : (Measure.pi (fun _ : Fin (k + 1) => sdNoiseMeasure)) (univ.pi A) ≠ ∞ := by
    rw [Measure.pi_pi]
    exact ENNReal.prod_ne_top fun i _ => hAf i
  let J : Lp ℝ 2 (Measure.pi (fun _ : Fin (k + 1) => sdNoiseMeasure)) →ₗᵢ[ℝ]
      Lp ℝ 2 (sdNoiseMeasure.prod Q) := Lp.compMeasurePreservingₗᵢ ℝ _
    (MultipleIntegral.measurePreserving_snoc sdNoiseMeasure k)
  let f := indicatorConstLp 2 (MeasurableSet.univ_pi hA) hAp (1 : ℝ)
  have hpre : (fun z : (ℤ × ℝ) × (Fin k → ℤ × ℝ) => Fin.snoc z.2 z.1) ⁻¹'
      (univ.pi A) = A (Fin.last k) ×ˢ (univ.pi A₀) := by
    ext z
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    exact ⟨fun h => ⟨by simpa only [Fin.snoc_last] using h (Fin.last k),
      fun i => by simpa only [Fin.snoc_castSucc] using h i.castSucc⟩,
      fun h i => Fin.lastCases (by simpa only [Fin.snoc_last] using h.1)
        (fun a => by simpa only [A₀, Fin.snoc_castSucc] using h.2 a) i⟩
  have hprod : (sdNoiseMeasure.prod Q) (A (Fin.last k) ×ˢ univ.pi A₀) ≠ ∞ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (hAf _) hf₀
  have hJ : J f = indicatorConstLp 2 ((hA (Fin.last k)).prod hm₀) hprod (1 : ℝ) := by
    change Lp.compMeasurePreserving _ (MultipleIntegral.measurePreserving_snoc sdNoiseMeasure k) f = _
    rw [Lp.indicatorConstLp_compMeasurePreserving]
    exact indicatorConstLp_congr_set hpre _ _ _ _ _
  let g := MultipleIntegral.applyL2Sections sdNoiseMeasure Q P I (J f)
  have hg : (g : (ℤ × ℝ) × Ω → ℝ) =ᵐ[sdNoiseMeasure.prod P]
      (A (Fin.last k) ×ˢ (univ : Set Ω)).indicator
        (fun p => I (indicatorConstLp 2 hm₀ hf₀ (1 : ℝ)) p.2) := by
    dsimp only [g]
    rw [hJ]
    exact MultipleIntegral.applyL2Sections_indicator_prod sdNoiseMeasure Q P I
      (A (Fin.last k)) (univ.pi A₀) (hA (Fin.last k)) hm₀ hprod hf₀
  let φ := fun z : ℝ≥0 × Ω => ((r, x + (z.1 : ℝ)), z.2)
  have hφ : Measure.QuasiMeasurePreserving φ (timeProbabilityMeasure T P) (sdNoiseMeasure.prod P) :=
    ⟨by dsimp only [φ]; fun_prop, (map_forward_time_le P r x T).absolutelyContinuous⟩
  change (pullForwardRow P r x T g : ℝ≥0 × Ω → ℝ) =ᵐ[timeProbabilityMeasure T P] _
  filter_upwards [pullForwardRow_ae P r x T g, hφ.ae_eq_comp hg] with z hz hgz
  rw [hz]
  change g (φ z) = _ at hgz
  change g (φ z) = _
  rw [hgz]
  simp only [φ, Function.comp_apply, indicator_apply, mem_prod, mem_univ, and_true, mem_ofPred_eq]

/-- The squared L² norm of the sum of the row integrals is the sum of their
input energies. This is the isometry used on the Picard remainder after
each application of Yrep in H, OCYchaos with KH-E41. -/
theorem norm_sq_sum_row_integrals
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
    {U : Iic T → Ω → EuclideanSpace ℝ ι}
    (hU : IsBrownianVectorOn ℱ 1 T U P) (t : Iic T)
    (f : ι → elementaryIntegralDomain ℱ T P) :
    ‖∑ j, brownianIntegralL2 hU j t (f j)‖ ^ 2 =
      ∑ j, ∫ z, (f j).1 z ^ 2 ∂timeProbabilityMeasure t.1 P := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [real_inner_self_eq_norm_sq]
    have he := (brownianIntegralL2_isometry_provider hU i t (f i)).2.2
    rw [Matrix.one_apply, ite_eq_left rfl, one_mul] at he
    rw [← he, ← real_inner_self_eq_norm_sq]
    simpa only [sq] using (real_L2_inner_eq_integral_mul
      (brownianIntegralL2 hU i t (f i)) (brownianIntegralL2 hU i t (f i))).2
  · intro j _ hji
    rw [(real_L2_inner_eq_integral_mul _ _).2,
      (brownianIntegralL2_cross_provider hU i j t t (f i) (f j)).2.2,
      Matrix.one_apply, ite_eq_right hji.symm, zero_mul]
  · exact fun h => (h hi).elim


/-- Predictable membership and equality of the last Itô step pass from
generators to their closed linear span. This is the L² extension step in
H, OCYchaos. -/
theorem integral_eq_sum_on_closed_span
    {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
    {U : Iic T → Ω → EuclideanSpace ℝ ι}
    (hU : IsBrownianVectorOn ℱ 1 T U P)
    (J : E →L[ℝ] Lp ℝ 2 P)
    (L : ι → E →L[ℝ] Lp ℝ 2 (timeProbabilityMeasure T P))
    (S : Set E)
    (hS : ∀ F ∈ S, ∃ f : ι → elementaryIntegralDomain ℱ T P,
      (∀ j, (f j).1 = L j F) ∧
      J F = ∑ j, brownianIntegralL2 hU j ⟨T, le_rfl⟩ (f j))
    (F : E) (hF : F ∈ (Submodule.span ℝ S).topologicalClosure) :
    ∃ f : ι → elementaryIntegralDomain ℱ T P,
      (∀ j, (f j).1 = L j F) ∧
      J F = ∑ j, brownianIntegralL2 hU j ⟨T, le_rfl⟩ (f j) := by
  let D := elementaryIntegralDomain ℱ T P
  have hclosed : IsClosed (D : Set (Lp ℝ 2 (timeProbabilityMeasure T P))) :=
    isClosed_elementaryIntegralDomain_provider
  let : CompleteSpace D := hclosed.completeSpace_coe
  let U (j : ι) : E →L[ℝ] Lp ℝ 2 P :=
    brownianIntegralL2 hU j ⟨T, le_rfl⟩ ∘L D.orthogonalProjectionOnto ∘L L j
  let K (j : ι) : Submodule ℝ E := D.comap (L j).toLinearMap
  let Lsum := ∑ j, U j
  let A := (⨅ j, K j) ⊓ (J - Lsum).ker
  have hA : IsClosed (A : Set E) := by
    have hK : ∀ j, IsClosed (K j : Set E) :=
      fun j => hclosed.preimage (L j).continuous
    change IsClosed ((((⨅ j, K j) : Submodule ℝ E) : Set E) ∩
      (((J - Lsum).ker : Submodule ℝ E) : Set E))
    rw [Submodule.coe_iInf]
    exact (isClosed_iInter hK).inter (J - Lsum).isClosed_ker
  have hval (G : E) (f : ι → D) (hf : ∀ j, (f j).1 = L j G) :
      Lsum G = ∑ j, brownianIntegralL2 hU j ⟨T, le_rfl⟩ (f j) := by
    change (∑ j, U j) G = _
    rw [sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    change brownianIntegralL2 hU j _ (D.orthogonalProjectionOnto (L j G)) = _
    rw [← hf j, D.orthogonalProjectionOnto_mem_subspace_eq_self]
  have hspan : Submodule.span ℝ S ≤ A := by
    apply Submodule.span_le.mpr
    intro G hG
    obtain ⟨f, hf, hJ⟩ := hS G hG
    constructor
    · refine (Submodule.mem_iInf K).mpr fun j => ?_
      change L j G ∈ D
      rw [← hf j]
      exact (f j).property
    · change (J - Lsum) G = 0
      rw [sub_apply, sub_eq_zero,
        hval G f hf]
      exact hJ
  obtain ⟨hmem, he⟩ := (Submodule.span ℝ S).topologicalClosure_minimal hspan hA hF
  let f (j : ι) : D := ⟨L j F, (Submodule.mem_iInf K).mp hmem j⟩
  have hJ : J F = Lsum F := sub_eq_zero.mp (LinearMap.mem_ker.mp he)
  exact ⟨f, fun _ => rfl, hJ.trans (hval F f fun _ => rfl)⟩


/-- The successor Itô identity on an ordered box, with each section expressed
on its own forward row. Other rows have zero input. This is the box
calculation for the L² extension of H, OCYchaos. -/
theorem lastSectionOnRow_ito_box
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
    {U : Iic T → Ω → EuclideanSpace ℝ ι}
    (hU : IsBrownianVectorOn ℱ 1 T U P) (row : ι → ℤ)
    (hrowinj : Function.Injective row) (x : ℝ)
    (W : Lp ℝ 2 sdNoiseMeasure → Ω → ℝ)
    (hrow : ∀ (j : ι) (s t : Iic T), s ≤ t →
      W (sdRowInterval (row j) (x + (s.1 : ℝ)) (x + (t.1 : ℝ))) =ᵐ[P]
        fun ω => U t ω j - U s ω j)
    (k : ℕ) (I : (j : ℕ) →
      Lp ℝ 2 (Measure.pi (fun _ : Fin j => sdNoiseMeasure)) →L[ℝ] Lp ℝ 2 P)
    (hI : ∀ j, IsOffDiagonalMultipleWienerIntegral sdNoiseMeasure P W j (I j))
    (r : Fin (k + 1) → ι) (a b : Fin (k + 1) → Iic T)
    (hab : ∀ i, a i ≤ b i) (hsep : ∀ i j, i < j → b i ≤ a j) :
    let A (i : Fin (k + 1)) : Set (ℤ × ℝ) :=
      {row (r i)} ×ˢ Ioc (x + ((a i).1 : ℝ)) (x + ((b i).1 : ℝ))
    let hA : ∀ i, MeasurableSet (A i) := fun i =>
      (measurableSet_singleton (row (r i))).prod measurableSet_Ioc
    let hAp : (Measure.pi (fun _ : Fin (k + 1) => sdNoiseMeasure)) (univ.pi A) ≠ ∞ := by
      let : SigmaFinite sdNoiseMeasure := by unfold sdNoiseMeasure; infer_instance
      rw [Measure.pi_pi]
      exact ENNReal.prod_ne_top fun i _ => by simp [A, sdNoiseMeasure, Measure.prod_prod]
    let g := indicatorConstLp 2 (MeasurableSet.univ_pi hA) hAp (1 : ℝ)
    letI := hU.probability
    ∃ f : ι → elementaryIntegralDomain ℱ T P,
      (∀ j, (f j).1 = lastSectionOnRow P k T x (row j) (I k) g) ∧
      I (k + 1) g = ∑ j, brownianIntegralL2 hU j ⟨T, le_rfl⟩ (f j) := by
  classical
  let := hU.probability
  let : SigmaFinite sdNoiseMeasure := by unfold sdNoiseMeasure; infer_instance
  let A (i : Fin (k + 1)) : Set (ℤ × ℝ) :=
    {row (r i)} ×ˢ Ioc (x + ((a i).1 : ℝ)) (x + ((b i).1 : ℝ))
  let hA (i : Fin (k + 1)) : MeasurableSet (A i) :=
    (measurableSet_singleton (row (r i))).prod measurableSet_Ioc
  have hAf (i : Fin (k + 1)) : sdNoiseMeasure (A i) ≠ ∞ := by
    simp [A, sdNoiseMeasure, Measure.prod_prod]
  let A₀ (i : Fin k) := A i.castSucc
  have hAf₀ : (Measure.pi (fun _ : Fin k => sdNoiseMeasure)) (univ.pi A₀) ≠ ∞ := by
    rw [Measure.pi_pi]
    exact ENNReal.prod_ne_top fun i _ => hAf i.castSucc
  have hAp : (Measure.pi (fun _ : Fin (k + 1) => sdNoiseMeasure)) (univ.pi A) ≠ ∞ := by
    rw [Measure.pi_pi]
    exact ENNReal.prod_ne_top fun i _ => hAf i
  let g := indicatorConstLp 2 (MeasurableSet.univ_pi hA) hAp (1 : ℝ)
  let g₀ := indicatorConstLp 2 (MeasurableSet.univ_pi (fun i : Fin k => hA i.castSucc)) hAf₀ (1 : ℝ)
  let j₀ := r (Fin.last k)
  let C : Ω → ℝ := fun ω => ∏ i : Fin k,
    (U (b i.castSucc) ω (r i.castSucc) - U (a i.castSucc) ω (r i.castSucc))
  have hpre : Pairwise (Function.onFun Disjoint A₀) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · have hs := NNReal.coe_le_coe.mpr (hsep i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr h))
      exact (not_lt_of_ge hi.2.2) (lt_of_le_of_lt (by linarith only [hs]) hj.2.1)
    · have hs := NNReal.coe_le_coe.mpr (hsep j.castSucc i.castSucc (Fin.castSucc_lt_castSucc_iff.mpr h))
      exact (not_lt_of_ge hj.2.2) (lt_of_le_of_lt (by linarith only [hs]) hi.2.1)
  have hC : (I k g₀ : Ω → ℝ) =ᵐ[P] C := by
    filter_upwards [hI k A₀ (fun i => hA i.castSucc) (fun i => hAf i.castSucc) hAf₀ hpre,
      ae_all_iff.mpr (fun i : Fin k =>
        hrow (r i.castSucc) (a i.castSucc) (b i.castSucc) (hab i.castSucc))] with ω hω hr
    rw [hω]
    exact Finset.prod_congr rfl fun i _ => hr i
  obtain ⟨f₀, _, hf₀, he⟩ :=
    chronological_box_ito_succ hU row x W hrow k I hI r a b hab hsep
  let f (j : ι) := if j = j₀ then f₀ else 0
  have hf₀' : ∀ᵐ z ∂timeProbabilityMeasure T P,
      f₀.1 z = if (a (Fin.last k)).1 < z.1 ∧ z.1 ≤ (b (Fin.last k)).1 then C z.2 else 0 := hf₀
  refine ⟨f, fun j => ?_, ?_⟩
  · have hC' : ∀ᵐ z ∂timeProbabilityMeasure T P, I k g₀ z.2 = C z.2 :=
      Measure.quasiMeasurePreserving_snd.ae (show ∀ᵐ ω ∂P, I k g₀ ω = C ω from hC)
    have hs := lastSectionOnRow_box P k T x (row j) (I k) A hA hAf
    apply Lp.ext
    by_cases h : j = j₀
    · filter_upwards [hs, hf₀', hC'] with z hz hz₀ hzC
      change ((f j).1 : ℝ≥0 × Ω → ℝ) z = lastSectionOnRow P k T x (row j) (I k) g z
      rw [show f j = f₀ from ite_eq_left h, hz₀]
      change lastSectionOnRow P k T x (row j) (I k) g z =
        ({p | (row j, x + (p.1 : ℝ)) ∈ A (Fin.last k)} : Set (ℝ≥0 × Ω)).indicator
          (fun p => I k g₀ p.2) z at hz
      rw [hz]
      simp only [indicator_apply, mem_ofPred_eq, A, mem_prod, mem_singleton_iff,
        h, j₀, true_and, mem_Ioc, add_lt_add_iff_left,
        add_le_add_iff_left, NNReal.coe_lt_coe, NNReal.coe_le_coe, hzC]
    · filter_upwards [hs, Lp.coeFn_zero ℝ 2 (timeProbabilityMeasure T P)] with z hz hz₀
      change ((f j).1 : ℝ≥0 × Ω → ℝ) z = lastSectionOnRow P k T x (row j) (I k) g z
      rw [show f j = 0 from ite_eq_right h]
      change (0 : Lp ℝ 2 (timeProbabilityMeasure T P)) z = _
      rw [hz₀]
      change lastSectionOnRow P k T x (row j) (I k) g z =
        ({p | (row j, x + (p.1 : ℝ)) ∈ A (Fin.last k)} : Set (ℝ≥0 × Ω)).indicator
          (fun p => I k g₀ p.2) z at hz
      have hn : (row j, x + (z.1 : ℝ)) ∉ A (Fin.last k) := by
        intro hz'
        have hrow' : row j = row j₀ := mem_singleton_iff.mp hz'.1
        exact h (hrowinj hrow')
      rw [hz, indicator_of_notMem (show z ∉ {p : ℝ≥0 × Ω |
        (row j, x + (p.1 : ℝ)) ∈ A (Fin.last k)} from hn)]
      rfl
  · rw [Finset.sum_eq_single j₀]
    · rw [show f j₀ = f₀ from ite_eq_left rfl]
      exact he.symm
    · intro j _ hj
      rw [show f j = 0 from ite_eq_right hj, map_zero]
    · exact fun h => (h (Finset.mem_univ j₀)).elim


/-- Indicators of one row per coordinate on successive forward time cells,
the elementary kernels for the Itô step of H, OCYchaos. -/
def orderedRowBoxes {ι : Type*} (row : ι → ℤ) (x : ℝ) (T : ℝ≥0) (k : ℕ) :
    Set (Lp ℝ 2 (Measure.pi (fun _ : Fin (k + 1) => sdNoiseMeasure))) :=
  {g | ∃ (r : Fin (k + 1) → ι) (a b : Fin (k + 1) → Iic T),
    (∀ i, a i ≤ b i) ∧ (∀ i j, i < j → b i ≤ a j) ∧
    let A (i : Fin (k + 1)) : Set (ℤ × ℝ) :=
      {row (r i)} ×ˢ Ioc (x + ((a i).1 : ℝ)) (x + ((b i).1 : ℝ))
    g = indicatorConstLp 2 (MeasurableSet.univ_pi (fun i =>
      (measurableSet_singleton (row (r i))).prod
        (measurableSet_Ioc (a := x + ((a i).1 : ℝ)) (b := x + ((b i).1 : ℝ)))))
      (by
        let : SigmaFinite sdNoiseMeasure := by unfold sdNoiseMeasure; infer_instance
        change (Measure.pi (fun _ : Fin (k + 1) => sdNoiseMeasure)) (univ.pi A) ≠ ∞
        rw [Measure.pi_pi]
        exact ENNReal.prod_ne_top fun i _ => by simp [A, sdNoiseMeasure, Measure.prod_prod])
      (1 : ℝ)}

/-- The successor Itô step on the closed span of chronological row boxes
has predictable input in every row and equals the next Wiener integral,
as in H, OCYchaos. -/
theorem ito_step_of_mem_closed_box_span
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
    {U : Iic T → Ω → EuclideanSpace ℝ ι}
    (hU : IsBrownianVectorOn ℱ 1 T U P) (row : ι → ℤ)
    (hrowinj : Function.Injective row) (x : ℝ)
    (W : Lp ℝ 2 sdNoiseMeasure → Ω → ℝ)
    (hrow : ∀ (j : ι) (s t : Iic T), s ≤ t →
      W (sdRowInterval (row j) (x + (s.1 : ℝ)) (x + (t.1 : ℝ))) =ᵐ[P]
        fun ω => U t ω j - U s ω j)
    (k : ℕ) (I : (j : ℕ) →
      Lp ℝ 2 (Measure.pi (fun _ : Fin j => sdNoiseMeasure)) →L[ℝ] Lp ℝ 2 P)
    (hI : ∀ j, IsOffDiagonalMultipleWienerIntegral sdNoiseMeasure P W j (I j))
    (g : Lp ℝ 2 (Measure.pi (fun _ : Fin (k + 1) => sdNoiseMeasure)))
    (hg : g ∈ (Submodule.span ℝ (orderedRowBoxes row x T k)).topologicalClosure) :
    letI := hU.probability
    ∃ f : ι → elementaryIntegralDomain ℱ T P,
      (∀ j, (f j).1 = lastSectionOnRow P k T x (row j) (I k) g) ∧
      I (k + 1) g = ∑ j, brownianIntegralL2 hU j ⟨T, le_rfl⟩ (f j) := by
  let := hU.probability
  refine integral_eq_sum_on_closed_span hU (I (k + 1))
    (fun j => lastSectionOnRow P k T x (row j) (I k)) (orderedRowBoxes row x T k) ?_ g hg
  rintro F ⟨r, a, b, hab, hsep, rfl⟩
  exact lastSectionOnRow_ito_box hU row hrowinj x W hrow k I hI r a b hab hsep

end KPZHorizon.Picard

end
