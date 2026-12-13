module

public import GreensCDRP.Frozen.Assumptions.CICM

@[expose] public section

namespace KPZInvariance

def CicmSlice := {u : ↥GreensCDRP.cicm // u.1 0 = 1}

end KPZInvariance
