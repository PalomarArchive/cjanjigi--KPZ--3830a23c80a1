module

import GreensCDRP.MeasureTheory.BoxApprox
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Tactic

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# X1b: density of box indicators in the `L²` functions vanishing off an open set

Interface of helper item X1b (Run 035 plan, revision 2.1, §4.3). For an open `O ⊆ (ℝ²)^k`, every
`F ∈ L²((ℝ²)^k)` vanishing almost everywhere off `O` lies in the closure of the span of the
indicators of half-open boxes `∏_i (a_i, b_i]` contained in `O`; likewise in `ℝ²` with half-open
rectangles. Shared with the Run 033 multiple-integral providers (`O` the off-diagonal set,
`{p | ∀ i ≠ j, p i ≠ p j}`, whose boxes are the products of pairwise disjoint rectangles) and
with the chronological set (`{p | s < (p 0).1 ∧ StrictMono fun i => (p i).1}`), both open.
-/

public section

namespace GreensCDRP

open MeasureTheory

/-- A finite union of sets of finite measure has finite measure. -/
private theorem union_finite {α ι : Type*} [MeasurableSpace α] [Finite ι]
    (μ : Measure α) (B : ι → Set α) (hf : ∀ i, μ (B i) ≠ ⊤) : μ (⋃ i, B i) ≠ ⊤ := by
  simpa only [Set.biUnion_univ] using measure_biUnion_ne_top Set.finite_univ (fun i _ => hf i)

/-- Inclusion–exclusion: for a family `C` of measurable sets of finite measure, closed under
intersection, the indicator of a finite union of members of `C` inside `O` lies in the span of
the indicators of members of `C` inside `O`. Induction on the number of sets, for all families
at once: `1_{B₀ ∪ T} = 1_T + 1_{B₀} − 1_{T ∩ B₀}`. -/
private theorem union_mem {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (C : Set (Set α)) (hCm : ∀ B ∈ C, MeasurableSet B)
    (hCf : ∀ B ∈ C, μ B ≠ ⊤)
    (hCi : ∀ B ∈ C, ∀ D ∈ C, B ∩ D ∈ C)
    (O : Set α) (n : ℕ) :
    ∀ (B : Fin n → Set α) (hB : ∀ j, B j ∈ C ∧ B j ⊆ O),
    indicatorConstLp 2 (MeasurableSet.iUnion fun j => hCm (B j) (hB j).1)
      (union_finite μ B (fun j => hCf _ (hB j).1)) (1 : ℝ) ∈
      Submodule.span ℝ {g : Lp ℝ 2 μ | ∃ D ∈ C, D ⊆ O ∧
        (g : α → ℝ) =ᵐ[μ] D.indicator (fun _ => (1 : ℝ))} := by
  classical
  induction n with
  | zero =>
    intro B hB
    simp
  | succ n ih =>
    intro B hB
    let T := ⋃ j : Fin n, B j.succ
    have hmT : MeasurableSet T := MeasurableSet.iUnion fun j => hCm _ (hB j.succ).1
    have hfT : μ T ≠ ⊤ := by
      have : ∀ j : Fin n, μ (B j.succ) ≠ ⊤ := fun j => hCf _ (hB j.succ).1
      exact union_finite μ (fun j : Fin n => B j.succ) this
    have hmB := hCm _ (hB 0).1
    have hfB := hCf _ (hB 0).1
    have hI : ∀ j : Fin n, B j.succ ∩ B 0 ∈ C ∧ B j.succ ∩ B 0 ⊆ O :=
      fun j => ⟨hCi _ (hB j.succ).1 _ (hB 0).1, fun _ hx => (hB 0).2 hx.2⟩
    have ht := ih (fun j => B j.succ) (fun j => hB j.succ)
    have hi := ih (fun j => B j.succ ∩ B 0) hI
    have hb : indicatorConstLp 2 hmB hfB (1 : ℝ) ∈ Submodule.span ℝ
        {g : Lp ℝ 2 μ | ∃ D ∈ C, D ⊆ O ∧ (g : α → ℝ) =ᵐ[μ]
          D.indicator (fun _ => (1 : ℝ))} :=
      Submodule.subset_span ⟨B 0, (hB 0).1, (hB 0).2, indicatorConstLp_coeFn⟩
    have heq : (⋃ j : Fin n, B j.succ ∩ B 0) = T ∩ B 0 := by simp [T, Set.iUnion_inter]
    simp only [heq] at hi
    have hsum := Submodule.sub_mem _ (Submodule.add_mem _ ht hb) hi
    convert hsum using 1
    apply Lp.ext
    filter_upwards [indicatorConstLp_coeFn (p := 2)
        (hs := MeasurableSet.iUnion fun j => hCm _ (hB j).1)
        (hμs := union_finite μ B (fun j => hCf _ (hB j).1)) (c := (1 : ℝ)),
      Lp.coeFn_sub (indicatorConstLp 2 hmT hfT (1 : ℝ) + indicatorConstLp 2 hmB hfB 1)
        (indicatorConstLp 2 (hmT.inter hmB) (by finiteness) 1),
      Lp.coeFn_add (indicatorConstLp 2 hmT hfT (1 : ℝ)) (indicatorConstLp 2 hmB hfB 1),
      indicatorConstLp_coeFn (p := 2) (hs := hmT) (hμs := hfT) (c := (1 : ℝ)),
      indicatorConstLp_coeFn (p := 2) (hs := hmB) (hμs := hfB) (c := (1 : ℝ)),
      indicatorConstLp_coeFn (p := 2) (hs := hmT.inter hmB) (hμs := by finiteness)
        (c := (1 : ℝ))]
      with x hx hu ha ht' hb' hi'
    rw [hx, hu]
    simp only [Pi.sub_apply]
    rw [ha]
    simp only [Pi.add_apply]
    rw [ht', hb', hi']
    rw [Set.iUnion_fin_add_one_eq_iUnion_succ]
    change (B 0 ∪ T).indicator (fun _ => (1 : ℝ)) x = _
    by_cases hxt : x ∈ T <;> by_cases hxb : x ∈ B 0 <;> simp [hxt, hxb]

/-- The generic density statement, for any σ-finite measure and any family `C` of measurable
sets of finite measure, closed under intersection, whose finite unions inside `O` approximate in
measure every finite-measure measurable set inside `O`. Step 1: every finite-measure indicator
inside `O` is in the closure (approximation plus `union_mem`). Step 2: if `g ⊥` the span, then
`∫_A g = 0` for every such `A`, so `g = 0` a.e. on `O`, and `⟪g, F⟫ = 0` since `F = 0` a.e.
off `O`; conclude with `S.orthogonal_orthogonal_eq_closure`. -/
private theorem generic_density {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [SigmaFinite μ] (C : Set (Set α)) (hCm : ∀ B ∈ C, MeasurableSet B)
    (hCf : ∀ B ∈ C, μ B ≠ ⊤)
    (hCi : ∀ B ∈ C, ∀ D ∈ C, B ∩ D ∈ C)
    (O : Set α) (hOm : MeasurableSet O)
    (happrox : ∀ A, MeasurableSet A → A ⊆ O → μ A ≠ ⊤ →
      ∀ ε : ENNReal, 0 < ε → ∃ (n : ℕ) (B : Fin n → Set α),
        (∀ j, B j ∈ C ∧ B j ⊆ O) ∧ μ (symmDiff A (⋃ j, B j)) < ε)
    (F : Lp ℝ 2 μ) (hF : ∀ᵐ x ∂μ, x ∉ O → F x = 0) :
    F ∈ (Submodule.span ℝ {g : Lp ℝ 2 μ | ∃ D ∈ C, D ⊆ O ∧
      (g : α → ℝ) =ᵐ[μ] D.indicator (fun _ => (1 : ℝ))}).topologicalClosure := by
  classical
  let S := Submodule.span ℝ {g : Lp ℝ 2 μ | ∃ D ∈ C, D ⊆ O ∧
      (g : α → ℝ) =ᵐ[μ] D.indicator (fun _ => (1 : ℝ))}
  have hset : ∀ A, ∀ hm : MeasurableSet A, A ⊆ O → ∀ hf : μ A ≠ ⊤,
      indicatorConstLp 2 hm hf (1 : ℝ) ∈ S.topologicalClosure := by
    intro A hm hAO hf
    change indicatorConstLp 2 hm hf (1 : ℝ) ∈ closure (S : Set (Lp ℝ 2 μ))
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨n, B, hB, hclose⟩ := happrox A hm hAO hf (ENNReal.ofReal (ε ^ 2))
      (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε))
    have hmU : MeasurableSet (⋃ j, B j) := MeasurableSet.iUnion fun j => hCm _ (hB j).1
    have hfU : μ (⋃ j, B j) ≠ ⊤ := by
      have : ∀ j, μ (B j) ≠ ⊤ := fun j => hCf _ (hB j).1
      exact union_finite μ B this
    refine ⟨indicatorConstLp 2 hmU hfU 1, union_mem μ C hCm hCf hCi O n B hB, ?_⟩
    rw [dist_indicatorConstLp_eq_norm, norm_indicatorConstLp (by norm_num) (by norm_num)]
    simp only [norm_one, one_mul, ENNReal.toReal_ofNat]
    rw [← Real.sqrt_eq_rpow]
    apply (Real.sqrt_lt' hε).2
    exact (ENNReal.toReal_lt_toReal (ne_top_of_lt hclose) ENNReal.ofReal_ne_top).mpr hclose
      |>.trans_eq (ENNReal.toReal_ofReal (sq_nonneg ε))
  rw [← S.orthogonal_orthogonal_eq_closure]
  apply (S.orthogonal.mem_orthogonal F).mpr
  intro g hg
  have hzero : ∀ A, ∀ hm : MeasurableSet A, A ⊆ O → ∀ hf : μ A ≠ ⊤,
      ∫ x in A, g x ∂μ = 0 := by
    intro A hm hAO hf
    rw [← L2.inner_indicatorConstLp_one hm hf g]
    exact (S.topologicalClosure.mem_orthogonal g).mp
      (by simpa only [Submodule.orthogonal_closure] using hg) _ (hset A hm hAO hf)
  have hgzero : O.indicator (fun x => g x) =ᵐ[μ] 0 := by
    apply ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite
    · intro A _ hAf
      exact (integrableOn_Lp_of_measure_ne_top g (by norm_num) hAf.ne).indicator hOm
    · intro A hAm hAf
      rw [integral_indicator hOm, Measure.restrict_restrict hOm]
      exact hzero (O ∩ A) (hOm.inter hAm) Set.inter_subset_left
        (ne_top_of_le_ne_top hAf.ne (measure_mono Set.inter_subset_right))
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [hgzero, hF] with x hx hFx
  by_cases hxo : x ∈ O
  · have : g x = 0 := by simpa [hxo] using hx
    simp [this]
  · simp [hFx hxo]

/-- X1b in `(ℝ²)^k`. The `L²` functions vanishing off an open `O` lie in the closure of the span
of the indicators of half-open boxes inside `O`. -/
theorem mem_topologicalClosure_span_box_indicator (k : ℕ) (O : Set (Fin k → ℝ × ℝ))
    (hO : IsOpen O) (F : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)))
    (hF : ∀ᵐ q ∂(volume : Measure (Fin k → ℝ × ℝ)), q ∉ O → F q = 0) :
    F ∈ (Submodule.span ℝ {g : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) |
      ∃ a b : Fin k → ℝ × ℝ,
        (Set.univ.pi fun i => Set.Ioc (a i).1 (b i).1 ×ˢ Set.Ioc (a i).2 (b i).2) ⊆ O ∧
        (g : (Fin k → ℝ × ℝ) → ℝ) =ᵐ[volume]
          (Set.univ.pi fun i => Set.Ioc (a i).1 (b i).1 ×ˢ Set.Ioc (a i).2 (b i).2).indicator
            (fun _ => (1 : ℝ))}).topologicalClosure := by
  classical
  let C : Set (Set (Fin k → ℝ × ℝ)) := {B | ∃ a b : Fin k → ℝ × ℝ,
    B = Set.univ.pi (fun i => Set.Ioc (a i).1 (b i).1 ×ˢ Set.Ioc (a i).2 (b i).2)}
  have hm : ∀ B ∈ C, MeasurableSet B := by
    rintro B ⟨a, b, rfl⟩
    exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc.prod measurableSet_Ioc
  have hf : ∀ B ∈ C, volume B ≠ ⊤ := by
    rintro B ⟨a, b, rfl⟩
    rw [MeasureTheory.volume_pi_pi]
    simp only [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
      Real.volume_Ioc]
    exact ENNReal.prod_ne_top
      (fun _ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have hi : ∀ B ∈ C, ∀ D ∈ C, B ∩ D ∈ C := by
    rintro B ⟨a, b, rfl⟩ D ⟨c, d, rfl⟩
    refine ⟨(fun i => (max (a i).1 (c i).1, max (a i).2 (c i).2)),
      (fun i => (min (b i).1 (d i).1, min (b i).2 (d i).2)), ?_⟩
    simp only [← Set.pi_inter_distrib, Set.prod_inter_prod, Set.Ioc_inter_Ioc]
  have ha : ∀ A, MeasurableSet A → A ⊆ O → volume A ≠ ⊤ →
      ∀ ε : ENNReal, 0 < ε → ∃ (n : ℕ) (B : Fin n → Set (Fin k → ℝ × ℝ)),
        (∀ j, B j ∈ C ∧ B j ⊆ O) ∧ volume (symmDiff A (⋃ j, B j)) < ε := by
    intro A hA hAO hAf ε hε
    obtain ⟨n, a, b, hsub, happ⟩ :=
      exists_iUnion_box_subset_measure_symmDiff_lt k O hO A hA hAO hAf ε hε
    exact ⟨n, (fun j => Set.univ.pi fun i => Set.Ioc (a j i).1 (b j i).1 ×ˢ
      Set.Ioc (a j i).2 (b j i).2), fun j => ⟨⟨a j, b j, rfl⟩, hsub j⟩, happ⟩
  have hS : {g : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) | ∃ D ∈ C, D ⊆ O ∧
      (g : (Fin k → ℝ × ℝ) → ℝ) =ᵐ[volume] D.indicator (fun _ => (1 : ℝ))} =
      {g : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) | ∃ a b : Fin k → ℝ × ℝ,
        (Set.univ.pi fun i => Set.Ioc (a i).1 (b i).1 ×ˢ Set.Ioc (a i).2 (b i).2) ⊆ O ∧
        (g : (Fin k → ℝ × ℝ) → ℝ) =ᵐ[volume]
          (Set.univ.pi fun i => Set.Ioc (a i).1 (b i).1 ×ˢ Set.Ioc (a i).2 (b i).2).indicator
            (fun _ => (1 : ℝ))} := by
    ext g
    constructor
    · rintro ⟨D, ⟨a, b, rfl⟩, hsub, heq⟩; exact ⟨a, b, hsub, heq⟩
    · rintro ⟨a, b, hsub, heq⟩; exact ⟨_, ⟨a, b, rfl⟩, hsub, heq⟩
  rw [← hS]
  exact generic_density volume C hm hf hi O hO.measurableSet ha F hF

/-- X1b in `ℝ²`. The `L²` functions vanishing off an open `O ⊆ ℝ²` lie in the closure of the span
of the indicators of half-open rectangles inside `O`. -/
theorem mem_topologicalClosure_span_rect_indicator (O : Set (ℝ × ℝ)) (hO : IsOpen O)
    (F : Lp ℝ 2 (volume : Measure (ℝ × ℝ)))
    (hF : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)), q ∉ O → F q = 0) :
    F ∈ (Submodule.span ℝ {g : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) |
      ∃ a b : ℝ × ℝ, Set.Ioc a.1 b.1 ×ˢ Set.Ioc a.2 b.2 ⊆ O ∧
        (g : ℝ × ℝ → ℝ) =ᵐ[volume]
          (Set.Ioc a.1 b.1 ×ˢ Set.Ioc a.2 b.2).indicator (fun _ => (1 : ℝ))}).topologicalClosure :=
  by
  classical
  let C : Set (Set (ℝ × ℝ)) := {B | ∃ a b : ℝ × ℝ,
    B = Set.Ioc a.1 b.1 ×ˢ Set.Ioc a.2 b.2}
  have hm : ∀ B ∈ C, MeasurableSet B := by
    rintro B ⟨a, b, rfl⟩
    exact measurableSet_Ioc.prod measurableSet_Ioc
  have hf : ∀ B ∈ C, volume B ≠ ⊤ := by
    rintro B ⟨a, b, rfl⟩
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
    simp only [Real.volume_Ioc]
    finiteness
  have hi : ∀ B ∈ C, ∀ D ∈ C, B ∩ D ∈ C := by
    rintro B ⟨a, b, rfl⟩ D ⟨c, d, rfl⟩
    exact ⟨(max a.1 c.1, max a.2 c.2), (min b.1 d.1, min b.2 d.2),
      by simp only [Set.prod_inter_prod, Set.Ioc_inter_Ioc]⟩
  have hmp : MeasurePreserving (fun q : Fin 1 → ℝ × ℝ => q 0) volume volume :=
    volume_preserving_funUnique (Fin 1) (ℝ × ℝ)
  have ha : ∀ A, MeasurableSet A → A ⊆ O → volume A ≠ ⊤ →
      ∀ ε : ENNReal, 0 < ε → ∃ (n : ℕ) (B : Fin n → Set (ℝ × ℝ)),
        (∀ j, B j ∈ C ∧ B j ⊆ O) ∧ volume (symmDiff A (⋃ j, B j)) < ε := by
    intro A hA hAO hAf ε hε
    let O' := (fun q : Fin 1 → ℝ × ℝ => q 0) ⁻¹' O
    let A' := (fun q : Fin 1 → ℝ × ℝ => q 0) ⁻¹' A
    have hA'm : MeasurableSet A' := hmp.measurable hA
    have hA'f : volume A' ≠ ⊤ := by
      rw [hmp.measure_preimage hA.nullMeasurableSet]
      exact hAf
    obtain ⟨n, a, b, hsub, happ⟩ := exists_iUnion_box_subset_measure_symmDiff_lt 1 O'
      (hO.preimage (continuous_apply 0)) A' hA'm (fun _ hx => hAO hx) hA'f ε hε
    let B : Fin n → Set (ℝ × ℝ) := fun j =>
      Set.Ioc (a j 0).1 (b j 0).1 ×ˢ Set.Ioc (a j 0).2 (b j 0).2
    have hpre : (fun q : Fin 1 → ℝ × ℝ => q 0) ⁻¹' (⋃ j, B j) =
        ⋃ j, Set.univ.pi
          (fun i => Set.Ioc (a j i).1 (b j i).1 ×ˢ Set.Ioc (a j i).2 (b j i).2) := by
      ext q
      simp [B, Fin.forall_fin_one]
    refine ⟨n, B, ?_, ?_⟩
    · intro j
      refine ⟨⟨a j 0, b j 0, rfl⟩, ?_⟩
      intro x hx
      apply hsub j (show (fun _ : Fin 1 => x) ∈ _ from ?_)
      simpa [Set.mem_univ_pi, Fin.forall_fin_one, B] using hx
    · have hmeas : MeasurableSet (symmDiff A (⋃ j, B j)) :=
        hA.symmDiff (MeasurableSet.iUnion fun j => hm _ ⟨a j 0, b j 0, rfl⟩)
      rw [← hmp.measure_preimage hmeas.nullMeasurableSet, Set.preimage_symmDiff, hpre]
      exact happ
  have hS : {g : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) | ∃ D ∈ C, D ⊆ O ∧
      (g : ℝ × ℝ → ℝ) =ᵐ[volume] D.indicator (fun _ => (1 : ℝ))} =
      {g : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) | ∃ a b : ℝ × ℝ,
        Set.Ioc a.1 b.1 ×ˢ Set.Ioc a.2 b.2 ⊆ O ∧
        (g : ℝ × ℝ → ℝ) =ᵐ[volume]
          (Set.Ioc a.1 b.1 ×ˢ Set.Ioc a.2 b.2).indicator (fun _ => (1 : ℝ))} := by
    ext g
    constructor
    · rintro ⟨D, ⟨a, b, rfl⟩, hsub, heq⟩; exact ⟨a, b, hsub, heq⟩
    · rintro ⟨a, b, hsub, heq⟩; exact ⟨_, ⟨a, b, rfl⟩, hsub, heq⟩
  rw [← hS]
  exact generic_density volume C hm hf hi O hO.measurableSet ha F hF

end GreensCDRP

end
