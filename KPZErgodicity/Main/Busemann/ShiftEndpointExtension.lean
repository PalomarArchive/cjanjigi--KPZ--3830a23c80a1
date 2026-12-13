module

public import KPZErgodicity.Main.GreenReconstruction.ReconstructionAdditivity
public import KPZErgodicity.Frozen.Main.BusemannCovariance.SignedCocycleShift

@[expose] public section

namespace KPZErgodicity

open Set Filter
open scoped Topology

/-- Rational short-gap equality extends to real short gaps by continuity. This is the
continuity step in source-time plan step 4, `busemann-shift-endpoint-extension`;
`original_noise_busemann_additivity` supplies additivity in the application. -/
theorem cocycle_eq_of_rational_short_gap_on_short_gap
    (b₀ b₁ : ContinuousCocycle)
    (h : ∀ s x t y : ℚ, 0 < (t : ℝ) - s → (t : ℝ) - s < 1 →
      b₁ (((s : ℝ), (x : ℝ)), ((t : ℝ), (y : ℝ))) =
        b₀ (((s : ℝ), (x : ℝ)), ((t : ℝ), (y : ℝ)))) :
    ∀ s x t y : ℝ, 0 < t - s → t - s < 1 →
      b₁ ((s, x), (t, y)) = b₀ ((s, x), (t, y)) := by
  let f : (ℚ × ℚ) × (ℚ × ℚ) → (ℝ × ℝ) × (ℝ × ℝ) :=
    fun q => (((q.1.1 : ℝ), (q.1.2 : ℝ)), ((q.2.1 : ℝ), (q.2.2 : ℝ)))
  have hd : DenseRange f :=
    (Rat.denseRange_cast.prodMap Rat.denseRange_cast).prodMap
      (Rat.denseRange_cast.prodMap Rat.denseRange_cast)
  let U : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {q | 0 < q.2.1 - q.1.1 ∧ q.2.1 - q.1.1 < 1}
  have hg : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.2.1 - q.1.1) := by fun_prop
  have ho : IsOpen U := by
    apply IsOpen.inter
    · exact isOpen_lt continuous_const hg
    · exact isOpen_lt hg continuous_const
  have hc : IsClosed {q | b₁ q = b₀ q} := isClosed_eq b₁.continuous b₀.continuous
  have hs : f '' (f ⁻¹' U) ⊆ {q | b₁ q = b₀ q} := by
    rintro _ ⟨q, hq, rfl⟩
    exact h q.1.1 q.1.2 q.2.1 q.2.2 hq.1 hq.2
  intro s x t y hst hlt
  exact closure_minimal hs hc (hd.subset_closure_image_preimage_of_isOpen ho ⟨hst, hlt⟩)

/-- Continuity extends short-gap equality to endpoints at the same time, as in
source-time plan step 4, `busemann-shift-endpoint-extension` and the application of
`original_noise_busemann_additivity`. -/
theorem cocycle_eq_at_equal_times
    (b₀ b₁ : ContinuousCocycle)
    (h : ∀ s x t y : ℝ, 0 < t - s → t - s < 1 →
      b₁ ((s, x), (t, y)) = b₀ ((s, x), (t, y)))
    (s x y : ℝ) : b₁ ((s, x), (s, y)) = b₀ ((s, x), (s, y)) := by
  have hd : Filter.Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) / 2)
      Filter.atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.div_const (2 : ℝ)
  have ht : Filter.Tendsto (fun n : ℕ => ((s, x), (s + (1 / ((n : ℝ) + 1)) / 2, y)))
      Filter.atTop (𝓝 ((s, x), (s, y))) := by
    have hs : Filter.Tendsto (fun n : ℕ => s + (1 / ((n : ℝ) + 1)) / 2) Filter.atTop (𝓝 (s + 0)) := Filter.Tendsto.add tendsto_const_nhds hd
    simpa using (tendsto_const_nhds (x := (s, x))).prodMk_nhds (hs.prodMk_nhds (tendsto_const_nhds (x := y)))
  apply tendsto_nhds_unique (b₁.continuous.continuousAt.tendsto.comp ht)
  apply (b₀.continuous.continuousAt.tendsto.comp ht).congr'
  filter_upwards with n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hp : 0 < (1 / ((n : ℝ) + 1)) / 2 := by positivity
  have hl : (1 / ((n : ℝ) + 1)) / 2 < 1 := by
    have : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith
  exact (h s x (s + (1 / ((n : ℝ) + 1)) / 2) y (by linarith) (by linarith)).symm

/-- Additivity extends short-gap equality to all forward times. This is the
subdivision step of source-time plan step 4, `busemann-shift-endpoint-extension`;
`original_noise_busemann_additivity` supplies the two additivity hypotheses. -/
theorem cocycle_eq_of_short_gap_forward
    (b₀ b₁ : ContinuousCocycle)
    (h₀ : ∀ a c d : ℝ × ℝ, b₀ (a,c) + b₀ (c,d) = b₀ (a,d))
    (h₁ : ∀ a c d : ℝ × ℝ, b₁ (a,c) + b₁ (c,d) = b₁ (a,d))
    (h : ∀ s x t y : ℝ, 0 < t - s → t - s < 1 →
      b₁ ((s,x),(t,y)) = b₀ ((s,x),(t,y)))
    (s x t y : ℝ) (hst : s < t) : b₁ ((s,x),(t,y)) = b₀ ((s,x),(t,y)) := by
  -- Induct over a bound on the number of half-unit time steps.
  have hsub : ∀ n : ℕ, ∀ s x t y : ℝ, s < t → t - s < (n : ℝ) / 2 →
      b₁ ((s,x),(t,y)) = b₀ ((s,x),(t,y)) := by
    intro n
    induction n with
    | zero =>
      intro s x t y hst hn
      simp only [Nat.cast_zero, zero_div] at hn
      linarith
    | succ n ih =>
      intro s x t y hst hn
      by_cases hshort : t - s < 1
      · exact h s x t y (by linarith) hshort
      · have hm : s + 1 / 2 < t := by linarith
        have hrest : t - (s + 1 / 2) < (n : ℝ) / 2 := by
          push_cast at hn
          linarith
        have ha := h s x (s + 1 / 2) x (by norm_num) (by norm_num)
        have hb := ih (s + 1 / 2) x t y hm hrest
        have hc₀ := h₀ (s,x) (s + 1 / 2,x) (t,y)
        have hc₁ := h₁ (s,x) (s + 1 / 2,x) (t,y)
        linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * (t - s))
  apply hsub n s x t y hst
  linarith

/-- Additive continuous cocycles equal on rational short gaps agree at every
endpoint pair. This is source-time plan step 4,
`busemann-shift-endpoint-extension`, using the additivity provided in the
application by `original_noise_busemann_additivity`. -/
theorem cocycle_eq_of_rational_short_gap
    (b₀ b₁ : ContinuousCocycle)
    (h₀ : ∀ a c d : ℝ × ℝ, b₀ (a,c) + b₀ (c,d) = b₀ (a,d))
    (h₁ : ∀ a c d : ℝ × ℝ, b₁ (a,c) + b₁ (c,d) = b₁ (a,d))
    (h : ∀ s x t y : ℚ, 0 < (t : ℝ) - s → (t : ℝ) - s < 1 →
      b₁ (((s : ℝ), (x : ℝ)), ((t : ℝ), (y : ℝ))) =
        b₀ (((s : ℝ), (x : ℝ)), ((t : ℝ), (y : ℝ)))) :
    ∀ a d : ℝ × ℝ, b₁ (a,d) = b₀ (a,d) := by
  have hs := cocycle_eq_of_rational_short_gap_on_short_gap b₀ b₁ h
  have hf := cocycle_eq_of_short_gap_forward b₀ b₁ h₀ h₁ hs
  -- Additivity gives zero on the diagonal and antisymmetry.
  have hz₀ (a : ℝ × ℝ) : b₀ (a,a) = 0 := by
    have := h₀ a a a
    linarith
  have hz₁ (a : ℝ × ℝ) : b₁ (a,a) = 0 := by
    have := h₁ a a a
    linarith
  have ha₀ (a d : ℝ × ℝ) : b₀ (a,d) = - b₀ (d,a) := by
    have := h₀ a d a
    rw [hz₀] at this
    linarith
  have ha₁ (a d : ℝ × ℝ) : b₁ (a,d) = - b₁ (d,a) := by
    have := h₁ a d a
    rw [hz₁] at this
    linarith
  rintro ⟨s,x⟩ ⟨t,y⟩
  rcases lt_trichotomy s t with hst | hst | hst
  · exact hf s x t y hst
  · subst t
    exact cocycle_eq_at_equal_times b₀ b₁ hs s x y
  · rw [ha₁, ha₀, hf t y s x hst]

/-- The shifted signed cocycle agrees at every endpoint once it agrees on the
rational short-gap grid. This is source-time plan step 4,
`busemann-shift-endpoint-extension`; `original_noise_busemann_additivity`
provides both pointwise additivity hypotheses in the intended application. -/
theorem signed_cocycle_shift_eq_of_rational_short_gap
    (b₀ b₁ : SignedCocycle) (r z : ℝ)
    (h₀ : ∀ (lam : ℝ) (sig : BusemannSign) (a c d : ℝ × ℝ),
      b₀ lam sig (a,c) + b₀ lam sig (c,d) = b₀ lam sig (a,d))
    (h₁ : ∀ (lam : ℝ) (sig : BusemannSign) (a c d : ℝ × ℝ),
      b₁ lam sig (a,c) + b₁ lam sig (c,d) = b₁ lam sig (a,d))
    (h : ∀ (lam : ℝ) (sig : BusemannSign) (s x t y : ℚ),
      0 < (t : ℝ) - s → (t : ℝ) - s < 1 →
      signedCocycleShift r z b₁ lam sig (((s : ℝ), (x : ℝ)), ((t : ℝ), (y : ℝ))) =
        b₀ lam sig (((s : ℝ), (x : ℝ)), ((t : ℝ), (y : ℝ)))) :
    ∀ (lam : ℝ) (sig : BusemannSign) (a d : ℝ × ℝ),
      signedCocycleShift r z b₁ lam sig (a,d) = b₀ lam sig (a,d) := by
  intro lam sig
  -- Translation preserves additivity at the actual endpoint type.
  have hshift : ∀ a c d : ℝ × ℝ,
      signedCocycleShift r z b₁ lam sig (a,c) +
        signedCocycleShift r z b₁ lam sig (c,d) =
          signedCocycleShift r z b₁ lam sig (a,d) := by
    intro a c d
    exact h₁ lam sig (a.1 + r, a.2 + z) (c.1 + r, c.2 + z) (d.1 + r, d.2 + z)
  exact cocycle_eq_of_rational_short_gap (b₀ lam sig) (signedCocycleShift r z b₁ lam sig)
    (h₀ lam sig) hshift (h lam sig)

end KPZErgodicity
end
