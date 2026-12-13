module

public import Mathlib.Order.SuccPred.LinearLocallyFinite
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! Increasing enumerations of divergent nonnegative times and their index maps. -/

@[expose] public section

open Set Filter
open scoped Topology NNReal

namespace PathLaws

private theorem finite_times_below (τ : ℕ → ℝ≥0)
    (hτ : Tendsto τ atTop atTop) (R : ℝ≥0) :
    (range τ ∩ Iic R).Finite := by
  obtain ⟨N, hN⟩ := (eventually_atTop.1 (hτ.eventually (eventually_gt_atTop R)))
  apply ((finite_Iio N).image τ).subset
  rintro t ⟨⟨n, rfl⟩, hn⟩
  exact ⟨n, lt_of_not_ge (fun h => (hN n h).not_ge hn), rfl⟩

/-- The deterministic time merge in `def-mu`: a divergent sequence and the integers
have an increasing enumeration after repetitions are removed. -/
theorem exists_increasing_time_merge (τ : ℕ → ℝ≥0)
    (hτ : Tendsto τ atTop atTop) :
    ∃ σ : ℕ → ℝ≥0, StrictMono σ ∧
      range σ = range τ ∪ range (fun n : ℕ => (n : ℝ≥0)) := by
  classical
  let S := range τ ∪ range (fun n : ℕ => (n : ℝ≥0))
  -- Divergence leaves only finitely many times below each bound.
  have hfinite (R : ℝ≥0) : (S ∩ Iic R).Finite := by
    rw [union_inter_distrib_right]
    exact (finite_times_below τ hτ R).union
      (finite_times_below (fun n : ℕ => (n : ℝ≥0))
        tendsto_natCast_atTop_atTop R)
  let : OrderBot S :=
    { bot := ⟨0, Or.inr ⟨0, by simp⟩⟩
      bot_le := fun x => (show (0 : ℝ≥0) ≤ x.val from zero_le) }
  let : NoMaxOrder S := ⟨fun x => by
    obtain ⟨n, hn⟩ := exists_nat_gt x.val
    exact ⟨⟨n, Or.inr ⟨n, rfl⟩⟩, hn⟩⟩
  let : LocallyFiniteOrder S := LocallyFiniteOrder.ofFiniteIcc fun a b => by
    exact Set.Finite.of_injOn (s := Icc a b) (t := S ∩ Iic b.val) (f := fun x : S => x.val)
      (fun x hx => ⟨x.property, hx.2⟩)
      (fun _ _ _ _ h => Subtype.ext h) (hfinite b.val)
  let : SuccOrder S := LinearLocallyFiniteOrder.succOrder S
  let : PredOrder S := LinearLocallyFiniteOrder.predOrder S
  -- Enumerate the locally finite ordered union without repetitions.
  let e : ℕ ≃o S := (orderIsoNatOfLinearSuccPredArch (ι := S)).symm
  refine ⟨fun n => (e n).val, ?_, ?_⟩
  · exact fun _ _ h => e.strictMono h
  · ext t
    constructor
    · rintro ⟨n, rfl⟩
      exact (e n).property
    · intro ht
      exact ⟨e.symm ⟨t, ht⟩, congrArg Subtype.val (e.apply_symm_apply ⟨t, ht⟩)⟩

/-- Reindexing a divergent sequence through an increasing time enumeration preserves
divergence of the indices, as needed in `def-mu`. -/
theorem tendsto_time_indices {σ ρ : ℕ → ℝ≥0} (hσ : StrictMono σ)
    (hρ : Tendsto ρ atTop atTop) (k : ℕ → ℕ) (hk : ∀ n, σ (k n) = ρ n) :
    Tendsto k atTop atTop := by
  apply tendsto_atTop.2
  intro N
  filter_upwards [hρ.eventually (eventually_ge_atTop (σ N))] with n hn
  exact hσ.le_iff_le.mp ((hk n).symm ▸ hn)

end PathLaws
