module

public import PathLaws.LastPassage.FinitePathCrossings

@[expose] public section

namespace PathLaws.DL

/-- DOV, §2.1, E:jump: each finite path has a unique ordered tuple of jump times. -/
theorem existsUnique_jumpTimes_provider {k : ℕ} {ℓ : ℤ} {xy : TimeInterval}
    (π : Path k ℓ xy) :
    ∃! t : jumpSimplex k xy, HasJumpTimes π t := by
  obtain ⟨t, ht⟩ := path_has_jump_times π
  exact ⟨t, ht, fun u hu => jump_times_unique hu ht⟩

end PathLaws.DL

end
