module

public import GreensCDRP.Frozen.Assumptions.ICMTestFamily
import Mathlib

/-! Run 028 r2 calibration of provider item Q08: the reviewer's warning-free fprobe6 text,
unchanged except for this docstring. It is the hint text for Q08. -/

public section

namespace GreensCDRP.Provider

open Filter Topology TopologicalSpace Set

theorem exists_icm_test_family :
    ∃ φ : ℕ → ℝ → ℝ, IsICMTestFamily φ := by
  let S : ℕ → Set C(ℝ, ℝ) := fun k =>
    {F | (∀ x, 0 ≤ F x) ∧ tsupport F ⊆ Set.Icc (-(k : ℝ)) k}
  have hne : ∀ k, Nonempty ↥(S k) := fun k => ⟨⟨0, fun _ => le_rfl, by simp⟩⟩
  have hex : ∀ k, ∃ u : ℕ → ↥(S k), DenseRange u := fun k =>
    @TopologicalSpace.exists_dense_seq _ _ _ (hne k)
  choose u hu using hex
  have hφ : ∀ k n, ⇑((u (Nat.unpair (Nat.pair k n)).1 (Nat.unpair (Nat.pair k n)).2).1) =
      ⇑(u k n).1 := fun k n => by rw [Nat.unpair_pair]
  refine ⟨fun j => ⇑((u (Nat.unpair j).1 (Nat.unpair j).2).1), fun j => ?_, ?_⟩
  · obtain ⟨hnn, hsupp⟩ := (u (Nat.unpair j).1 (Nat.unpair j).2).2
    exact ⟨ContinuousMap.continuous _, hnn,
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hsupp⟩
  · intro k _ f hf hf0 hfs ε hε
    let F : C(ℝ, ℝ) := ⟨f, hf⟩
    have hFS : F ∈ S k := ⟨hf0, hfs⟩
    have hev : ∀ᶠ G in 𝓝 F, ∀ x ∈ Set.Icc (-(k : ℝ)) k, dist (F x) (G x) < ε :=
      Metric.tendstoUniformlyOn_iff.1
        (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 tendsto_id _
          isCompact_Icc) ε hε
    obtain ⟨V, hVsub, hVo, hFV⟩ := eventually_nhds_iff.1 hev
    obtain ⟨n, hn⟩ := (hu k).exists_mem_open (hVo.preimage continuous_subtype_val)
      ⟨⟨F, hFS⟩, hFV⟩
    refine ⟨Nat.pair k n, ?_, fun x => ?_⟩
    · show tsupport ⇑((u (Nat.unpair (Nat.pair k n)).1 (Nat.unpair (Nat.pair k n)).2).1) ⊆ _
      rw [hφ]
      exact (u k n).2.2
    · show |⇑((u (Nat.unpair (Nat.pair k n)).1 (Nat.unpair (Nat.pair k n)).2).1) x - f x| < ε
      rw [hφ]
      by_cases hx : x ∈ Set.Icc (-(k : ℝ)) k
      · have h := hVsub (u k n).1 hn x hx
        rw [Real.dist_eq, abs_sub_comm] at h
        exact h
      · have h1 : (u k n).1 x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx ((u k n).2.2 h)
        have h2 : f x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hfs h)
        rw [h1, h2, sub_zero, abs_zero]
        exact hε

end GreensCDRP.Provider

end
