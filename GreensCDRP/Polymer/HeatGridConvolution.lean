module

public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.InitialConditions.HeatConvolution

/-! The deterministic heat specialization of Chapman–Kolmogorov. -/

public section

namespace GreensCDRP

open MeasureTheory

/-- For the constant normalized field, the Chapman–Kolmogorov identity of
`lem:ChaKol` is heat convolution, with an integrable product. -/
theorem heat_chapmanKolmogorov (s y r t x : ℝ) (hsr : s < r) (hrt : r < t) :
    let g := fun a => greenFunction (1 : NormalizedGreenFunction) 0 r a t x hrt *
      greenFunction (1 : NormalizedGreenFunction) 0 s y r a hsr
    Integrable g volume ∧
      greenFunction (1 : NormalizedGreenFunction) 0 s y t x (hsr.trans hrt) =
        ∫ a, g a := by
  -- Apply the accepted convolution formula to the two positive time gaps.
  have hconv := integral_heat_mul_heat (t - r) (r - s)
    (sub_pos.mpr hrt) (sub_pos.mpr hsr) x y
  have hgap : t - r + (r - s) = t - s := by ring
  -- The constant normalized field leaves precisely the heat factors.
  simpa only [greenFunction, normalizedGreen, ContinuousMap.one_apply, mul_one, hgap]
    using And.intro hconv.1 hconv.2.symm

end GreensCDRP

end
