module

public import KPZHorizon.Frozen.NoncontinuousDrift.HorizonDriftProcess

@[expose] public section

namespace KPZHorizon

def horizonDriftContinuityEvent (y : ℝ) : Set HorizonPath :=
  {F | Continuous (fun lam : ℝ => horizonDriftProcess y lam F)}

end KPZHorizon

end
