module

public import GreensCDRP.Frozen.Assumptions.HeatKernel
public import GreensCDRP.Frozen.Assumptions.TimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.Superposition
public import GreensCDRP.Frozen.Assumptions.TerminalSuperposition
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Setting.GreenFunction
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.Readable.ChapmanKolmogorov
import GreensCDRP.Chaos.Positivity.Positive
import GreensCDRP.GaussianAdapters.HeatKernel
import GreensCDRP.Analysis.HeatMeasurable

/-! The forward and backward semigroup identities for superposition
(`prop:IC:semi-group`). -/

@[expose] public section
namespace GreensCDRP
open MeasureTheory
open scoped ENNReal
universe u

private theorem continuous_field_comp (zf : NormalizedGreenFunction) {α : Type*}
    [TopologicalSpace α] (g : α → ℝ × ℝ × ℝ × ℝ) (hg : Continuous g)
    (hmem : ∀ a, g a ∈ timeOrderedQuadruples) (β : ℝ) :
    Continuous (fun a => zf (⟨g a, hmem a⟩, β)) :=
  zf.continuous.comp ((hg.subtype_mk hmem).prodMk continuous_const)

private theorem measurable_heat_comp {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun a => heat (f a) (g a)) :=
  measurable_heat.comp (hf.prodMk hg)

/-- `prop:IC:semi-group`: forward and terminal superposition satisfy the semigroup identities. -/
theorem isRnField_superposition_semigroup :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : SpaceTimeNoise Ω), IsWhiteNoise P W →
    ∀ Z : NormalizedGreenField Ω, IsNormalizedGreenField P W Z →
      ∀ᵐ ω ∂P, ∀ (μ : Measure ℝ) [IsLocallyFiniteMeasure μ],
        ∀ (s y t x β r : ℝ) (hsr : s < r) (hrt : r < t),
          superposition (Z ω) β s t x (hsr.trans hrt) μ =
            (∫⁻ z : ℝ, ENNReal.ofReal (greenFunction (Z ω) β r z t x hrt) *
              superposition (Z ω) β s r z hsr μ) ∧
          terminalSuperposition (Z ω) β s t y (hsr.trans hrt) μ =
            (∫⁻ z : ℝ, terminalSuperposition (Z ω) β r t z hrt μ *
              ENNReal.ofReal (greenFunction (Z ω) β s y r z hsr)) :=
by
  intro Ω _ P _ W hW Z hZ
  -- Use simultaneous positivity of the supplied field on the CK event.
  filter_upwards [isRnField_ae_positive Ω P W hW Z hZ,
    Readable.chapman_kolmogorov Ω P W hW Z hZ] with ω hpos hCKω
  have hGreenNonneg (β a u b v : ℝ) (hab : a < b) :
      0 ≤ greenFunction (Z ω) β a u b v hab :=
    mul_nonneg (HeatKernel.heat_nonneg (b - a) (v - u)) (hpos a u b v β hab.le).le
  intro μ _ s y t x β r hsr hrt
  -- CK in lower-integral form, at every initial point `a` and terminal point `b`.
  have hCKLowerIntegral : ∀ a b : ℝ,
      ENNReal.ofReal (greenFunction (Z ω) β s a t b (hsr.trans hrt)) =
        ∫⁻ z, ENNReal.ofReal (greenFunction (Z ω) β r z t b hrt) *
          ENNReal.ofReal (greenFunction (Z ω) β s a r z hsr) := by
    intro a b
    obtain ⟨hint, heq⟩ := hCKω s a t b β r hsr hrt
    rw [heq, ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun z => mul_nonneg
        (hGreenNonneg β r z t b hrt) (hGreenNonneg β s a r z hsr))]
    refine lintegral_congr fun z => ?_
    exact ENNReal.ofReal_mul (hGreenNonneg β r z t b hrt)
  -- Measurability of the two kernels in the integrated variables.
  have hMeasLaterFixedEnd : ∀ b : ℝ, Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (greenFunction (Z ω) β r p.2 t b hrt)) := by
    intro b
    refine ENNReal.measurable_ofReal.comp ((measurable_heat_comp measurable_const
      (measurable_const.sub measurable_snd)).mul ?_)
    exact (continuous_field_comp (Z ω) (fun p : ℝ × ℝ => (r, p.2, t, b)) (by fun_prop)
      (fun _ => hrt.le) β).measurable
  have hMeasLater : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (greenFunction (Z ω) β r p.2 t p.1 hrt)) := by
    refine ENNReal.measurable_ofReal.comp ((measurable_heat_comp measurable_const
      (measurable_fst.sub measurable_snd)).mul ?_)
    exact (continuous_field_comp (Z ω) (fun p : ℝ × ℝ => (r, p.2, t, p.1)) (by fun_prop)
      (fun _ => hrt.le) β).measurable
  have hMeasEarlier : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (greenFunction (Z ω) β s p.1 r p.2 hsr)) := by
    refine ENNReal.measurable_ofReal.comp ((measurable_heat_comp measurable_const
      (measurable_snd.sub measurable_fst)).mul ?_)
    exact (continuous_field_comp (Z ω) (fun p : ℝ × ℝ => (s, p.1, r, p.2)) (by fun_prop)
      (fun _ => hsr.le) β).measurable
  have hMeasEarlierFixedStart : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (greenFunction (Z ω) β s y r p.2 hsr)) := by
    refine ENNReal.measurable_ofReal.comp ((measurable_heat_comp measurable_const
      (measurable_snd.sub measurable_const)).mul ?_)
    exact (continuous_field_comp (Z ω) (fun p : ℝ × ℝ => (s, y, r, p.2)) (by fun_prop)
      (fun _ => hsr.le) β).measurable
  constructor
  · -- forward orientation: initial measure μ, terminal point x
    unfold superposition
    calc _ = ∫⁻ a, (∫⁻ z, ENNReal.ofReal (greenFunction (Z ω) β r z t x hrt) *
            ENNReal.ofReal (greenFunction (Z ω) β s a r z hsr)) ∂μ :=
          lintegral_congr fun a => hCKLowerIntegral a x
      _ = ∫⁻ z, (∫⁻ a, ENNReal.ofReal (greenFunction (Z ω) β r z t x hrt) *
            ENNReal.ofReal (greenFunction (Z ω) β s a r z hsr) ∂μ) :=
          lintegral_lintegral_swap (((hMeasLaterFixedEnd x).mul hMeasEarlier).aemeasurable)
      _ = _ := lintegral_congr fun z =>
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  · -- backward orientation: terminal measure μ, initial point y
    unfold terminalSuperposition
    calc _ = ∫⁻ b, (∫⁻ z, ENNReal.ofReal (greenFunction (Z ω) β r z t b hrt) *
            ENNReal.ofReal (greenFunction (Z ω) β s y r z hsr)) ∂μ :=
          lintegral_congr fun b => hCKLowerIntegral y b
      _ = ∫⁻ z, (∫⁻ b, ENNReal.ofReal (greenFunction (Z ω) β r z t b hrt) *
            ENNReal.ofReal (greenFunction (Z ω) β s y r z hsr) ∂μ) :=
          lintegral_lintegral_swap ((hMeasLater.mul hMeasEarlierFixedStart).aemeasurable)
      _ = _ := lintegral_congr fun z =>
          lintegral_mul_const' _ _ ENNReal.ofReal_ne_top

end GreensCDRP
end
