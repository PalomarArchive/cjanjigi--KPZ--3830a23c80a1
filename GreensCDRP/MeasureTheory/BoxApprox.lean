module

public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Tactic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# X1a: approximation by boxes inside an open set

Interface of helper item X1a (Run 035 plan, revision 2.1, §4.3). In `(ℝ²)^k`, a measurable set
`A` of finite measure inside an open set `O` is approximated in measure by finite unions of
half-open boxes `∏_i (a_i, b_i]` (each `(a_i, b_i]` a half-open rectangle of `ℝ²`) contained
in `O`.
-/

public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

/-- X1a. For `A ⊆ O` measurable of finite measure, `O` open in `(ℝ²)^k`, and `ε > 0`, there are
finitely many half-open boxes inside `O` whose union `U` has `|A ∆ U| < ε`. -/
private theorem box_at (k : ℕ) (W : Set (Fin k → ℝ × ℝ)) (hW : IsOpen W)
    (x : Fin k → ℝ × ℝ) (hx : x ∈ W) :
    ∃ a b : Fin k → ℝ × ℝ,
      x ∈ Set.univ.pi (fun i => Set.Ioo (a i).1 (b i).1 ×ˢ Set.Ioo (a i).2 (b i).2) ∧
      (Set.univ.pi fun i => Set.Ioc (a i).1 (b i).1 ×ˢ Set.Ioc (a i).2 (b i).2) ⊆ W := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW x hx
  refine ⟨(fun i => ((x i).1 - r / 2, (x i).2 - r / 2)),
    (fun i => ((x i).1 + r / 2, (x i).2 + r / 2)), ?_, ?_⟩
  · simp only [Set.mem_univ_pi, Set.mem_prod, Set.mem_Ioo]
    intro i
    constructor <;> constructor <;> linarith
  · intro y hy
    apply hball
    apply (dist_pi_lt_iff hr).mpr
    intro i
    have hi := (Set.mem_univ_pi.mp hy) i
    rcases hi with ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    constructor <;> rw [abs_lt] <;> constructor <;> dsimp at * <;> linarith

theorem exists_iUnion_box_subset_measure_symmDiff_lt (k : ℕ) (O : Set (Fin k → ℝ × ℝ))
    (hO : IsOpen O) (A : Set (Fin k → ℝ × ℝ)) (hA : MeasurableSet A) (hAO : A ⊆ O)
    (hAf : volume A ≠ ∞) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ (n : ℕ) (a b : Fin n → Fin k → ℝ × ℝ),
      (∀ j, (Set.univ.pi fun i => Set.Ioc (a j i).1 (b j i).1 ×ˢ Set.Ioc (a j i).2 (b j i).2)
        ⊆ O) ∧
      volume (symmDiff A (⋃ j, Set.univ.pi fun i =>
        Set.Ioc (a j i).1 (b j i).1 ×ˢ Set.Ioc (a j i).2 (b j i).2)) < ε := 
by
  classical
  have hhalf : ε / 2 ≠ 0 := (ENNReal.div_pos hε.ne' (by norm_num)).ne'
  obtain ⟨V, hAV, hV, _, hVA⟩ := hA.exists_isOpen_sdiff_lt (μ := (volume : Measure (Fin k → ℝ × ℝ))) hAf hhalf
  obtain ⟨K, hKA, hK, hAK⟩ := hA.exists_isCompact_sdiff_lt (μ := (volume : Measure (Fin k → ℝ × ℝ))) hAf hhalf
  let W := V ∩ O
  have hW : IsOpen W := hV.inter hO
  have hKW : K ⊆ W := fun x hx => ⟨hAV (hKA hx), hAO (hKA hx)⟩
  choose a b hab hbox using fun x : K => box_at k W hW x.1 (hKW x.2)
  let P : K → Set (Fin k → ℝ × ℝ) := fun x => Set.univ.pi fun i =>
    Set.Ioo (a x i).1 (b x i).1 ×ˢ Set.Ioo (a x i).2 (b x i).2
  have hPo : ∀ x, IsOpen (P x) := fun x =>
    isOpen_set_pi Set.finite_univ fun i _ => isOpen_Ioo.prod isOpen_Ioo
  have hcover : K ⊆ ⋃ x, P x := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hab ⟨x, hx⟩⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover P hPo hcover
  let e := t.equivFin.symm
  let a' : Fin t.card → Fin k → ℝ × ℝ := fun j => a (e j).1
  let b' : Fin t.card → Fin k → ℝ × ℝ := fun j => b (e j).1
  let U := ⋃ j, Set.univ.pi fun i =>
    Set.Ioc (a' j i).1 (b' j i).1 ×ˢ Set.Ioc (a' j i).2 (b' j i).2
  have hUV : U ⊆ V := by
    intro x hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
    exact (hbox (e j).1 hj).1
  have hKU : K ⊆ U := by
    intro x hx
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp (ht hx)
    obtain ⟨hqt, hxq⟩ := Set.mem_iUnion.mp hq
    refine Set.mem_iUnion.mpr ⟨t.equivFin ⟨q, hqt⟩, ?_⟩
    change x ∈ Set.univ.pi (fun i =>
      Set.Ioc (a (e (t.equivFin ⟨q, hqt⟩)).1 i).1
        (b (e (t.equivFin ⟨q, hqt⟩)).1 i).1 ×ˢ
      Set.Ioc (a (e (t.equivFin ⟨q, hqt⟩)).1 i).2
        (b (e (t.equivFin ⟨q, hqt⟩)).1 i).2)
    simp only [e, Equiv.symm_apply_apply]
    intro i hi
    have hxi := (Set.mem_univ_pi.mp hxq) i
    exact ⟨⟨hxi.1.1, hxi.1.2.le⟩, ⟨hxi.2.1, hxi.2.2.le⟩⟩
  refine ⟨t.card, a', b', ?_, ?_⟩
  · intro j x hx
    exact (hbox (e j).1 hx).2
  · change volume (symmDiff A U) < ε
    have hdiff : symmDiff A U ⊆ (A \ K) ∪ (V \ A) := by
      intro x hx
      rcases hx with hx | hx
      · exact Or.inl ⟨hx.1, fun h => hx.2 (hKU h)⟩
      · exact Or.inr ⟨hUV hx.1, hx.2⟩
    calc
      volume (symmDiff A U) ≤ volume ((A \ K) ∪ (V \ A)) := measure_mono hdiff
      _ ≤ volume (A \ K) + volume (V \ A) := measure_union_le _ _
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hAK hVA
      _ = ε := ENNReal.add_halves ε

end GreensCDRP

end
