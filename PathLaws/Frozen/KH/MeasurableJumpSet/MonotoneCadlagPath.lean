module

public import PathLaws.Frozen.KH.Cadlag.CadlagPath

@[expose] public section

namespace PathLaws.Monotone

abbrev MonotoneCadlagPath :=
  {F : PathLaws.Cadlag.CadlagPath ℝ // Monotone F.1}

end PathLaws.Monotone

end
