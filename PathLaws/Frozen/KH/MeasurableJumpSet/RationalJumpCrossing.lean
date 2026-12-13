module

public import PathLaws.Frozen.KH.Cadlag.CadlagPath

@[expose] public section

namespace PathLaws.Monotone

def rational_jump_crossing (F : PathLaws.Cadlag.CadlagPath ℝ)
    (q : ℚ) (t : ℝ) : Prop :=
  Function.leftLim F.1 t < (q : ℝ) ∧ (q : ℝ) < F.1 t

end PathLaws.Monotone

end
