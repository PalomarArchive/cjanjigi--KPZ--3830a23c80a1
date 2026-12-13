module

public import PathLaws.LastPassage.FinitePathCode

@[expose] public section

namespace PathLaws.DL

/-- DOV, §2.1, E:jump: each ordered jump tuple specifies a unique finite path. -/
theorem existsUnique_path_provider {k : ℕ} (ℓ : ℤ) {xy : TimeInterval}
    (t : jumpSimplex k xy) :
    ∃! π : Path k ℓ xy, HasJumpTimes π t := by
  obtain ⟨π, hπ⟩ := jump_tuple_has_path ℓ t
  exact ⟨π, hπ, fun ρ hρ => path_unique_of_jump_times hρ hπ⟩

end PathLaws.DL

end
