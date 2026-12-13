module

public import PathLaws.Frozen.KH.Cadlag.CadlagPath

@[expose] public section

namespace PathLaws.Monotone

def jumpSet (F : PathLaws.Cadlag.CadlagPath ℝ) : Set ℝ :=
  {t | ¬ ContinuousAt F.1 t}

end PathLaws.Monotone

end
