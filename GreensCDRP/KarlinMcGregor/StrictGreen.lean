module

public import GreensCDRP.Frozen.KMG.HasStrictlyTotallyPositiveGreenFunction
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
import GreensCDRP.KarlinMcGregor.HalfDeterminants
import GreensCDRP.InitialConditions.Provider.ChapmanKolmogorov
import GreensCDRP.Polymer.SegmentCylinderFactorizationAux
import PathLaws.Measure.Andreief
import PathLaws.Measure.OrderedChamberIntegral
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic

/-! Strict positivity from the two half-time determinants in `prop:KMG`(iii). -/

@[expose] public section

namespace GreensCDRP

open MeasureTheory Set
open scoped ENNReal

universe u

private theorem isOpen_weylChamber (n : ℕ) : IsOpen (weylChamber n) := by
  simp only [weylChamber, StrictMono, ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply i) (continuous_apply j)

/-- Nonnegative half-time Green determinants with null zero sets imply strict
total positivity, by Chapman–Kolmogorov, Andréief, and chamber integration in
`prop:KMG`(iii). -/
theorem strict_total_positivity_of_kmg_halves_ae
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, HasStrictlyTotallyPositiveGreenFunction (Z ω) := by
  classical
  filter_upwards [greenDeterminant_halves_ae Ω P W hW Z hZ,
    Provider.greenFunction_chapman_kolmogorov Ω P W hW Z hZ] with ω hhalves hck
  intro n hn s t hst β x y hx hy
  -- Choose an interior time and the two Green kernels.
  obtain ⟨r, hsr, hrt⟩ := exists_between hst
  let f : Fin n → ℝ → ℝ := fun i a => greenFunction (Z ω) β s (y i) r a hsr
  let g : Fin n → ℝ → ℝ := fun j a => greenFunction (Z ω) β r a t (x j) hrt
  let d : (Fin n → ℝ) → ℝ := fun w =>
    greenDeterminant (Z ω) β s r hsr y w *
      greenDeterminant (Z ω) β r t hrt w x
  have hf (i : Fin n) : Measurable (f i) :=
    measurable_segment_green (Z ω) β s r hsr (fun _ => y i) id
      measurable_const measurable_id
  have hg (j : Fin n) : Measurable (g j) :=
    measurable_segment_green (Z ω) β r t hrt id (fun _ => x j)
      measurable_id measurable_const
  -- Chapman–Kolmogorov gives both cross integrability and the matrix entries.
  have hcross (i j : Fin n) :
      Integrable (fun a => f i a * g j a) volume ∧
        greenFunction (Z ω) β s (y i) t (x j) hst =
          ∫ a, f i a * g j a := by
    simpa only [f, g, greenFunction, normalizedGreen, mul_comm] using
      hck s (y i) t (x j) β r hsr hrt
  -- Andréief identifies the full determinant and proves product integrability.
  obtain ⟨hdint, handreief⟩ := PathLaws.det_integral_mul_eq_integral_det_mul
    volume f g hf hg (fun i j => (hcross i j).1)
  have hdint' : Integrable d volume := hdint
  have hdet : greenDeterminant (Z ω) β s t hst y x =
      (∫ w, d w) / (n.factorial : ℝ) := by
    rw [greenDeterminant]
    have hmatrix : (fun i j => greenFunction (Z ω) β s (y i) t (x j) hst) =
        (fun i j => ∫ a, f i a * g j a) := by
      funext i j
      exact (hcross i j).2
    rw [hmatrix]
    exact handreief
  -- A coordinate permutation multiplies both determinants by the same sign.
  have hperm (σ : Equiv.Perm (Fin n)) (w : Fin n → ℝ) :
      d (fun i => w (σ i)) = d w := by
    let M : Matrix (Fin n) (Fin n) ℝ := fun i j => f i (w j)
    let N : Matrix (Fin n) (Fin n) ℝ := fun i j => g j (w i)
    change (M.submatrix id σ).det * (N.submatrix σ id).det = M.det * N.det
    rw [Matrix.det_permute', Matrix.det_permute]
    have hsign : ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
        Int.cast_one]
    calc
      _ = (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ)) *
          (M.det * N.det) := by ring
      _ = M.det * N.det := by rw [hsign, one_mul]
  -- Chamber symmetry cancels the factorial.
  obtain ⟨hdchamber, hchamber⟩ :=
    PathLaws.integral_strictMono_eq_integral_div_factorial d hdint' hperm
  have hidentity : greenDeterminant (Z ω) β s t hst y x =
      ∫ w in weylChamber n, d w := hdet.trans hchamber.symm
  -- On the chamber both factors are nonnegative and almost everywhere nonzero.
  have hleft := hhalves n hn β s r hsr y hy
  have hright := hhalves n hn β r t hrt x hx
  have hnonneg : 0 ≤ᵐ[volume.restrict (weylChamber n)] d := by
    apply (ae_restrict_iff' (isOpen_weylChamber n).measurableSet).2
    exact Filter.Eventually.of_forall fun w hw =>
      mul_nonneg (hleft.1 w hw) (hright.2.1 w hw)
  have hne : ∀ᵐ w ∂(volume : Measure (Fin n → ℝ)), d w ≠ 0 := by
    filter_upwards [hleft.2.2.1, hright.2.2.2] with w hl hr
    exact mul_ne_zero hl hr
  -- The nonempty open chamber has positive volume, so its integral is positive.
  have hsupport : volume (Function.support d ∩ weylChamber n) =
      volume (weylChamber n) := by
    apply measure_congr
    filter_upwards [hne] with w hw
    exact propext ⟨fun h => h.2, fun h => ⟨hw, h⟩⟩
  rw [hidentity]
  apply (setIntegral_pos_iff_support_of_nonneg_ae hnonneg hdchamber).2
  rw [hsupport]
  exact (isOpen_weylChamber n).measure_pos volume ⟨x, hx⟩

end GreensCDRP
