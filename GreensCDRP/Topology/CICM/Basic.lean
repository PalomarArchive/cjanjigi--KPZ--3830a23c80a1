module

public import GreensCDRP.Frozen.Assumptions.CICM
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib
import GreensCDRP.MeasureTheory.GaussianWeight

/-!
# Basic facts about `cicm` and the window suprema

Helper item Q15a of the Run 028 ICM/CICM blueprint (revision 2, module H, first part).
Integrability of Gaussian-weighted densities, continuity of `1 / f`, suprema over windows, and the
properties of the window supremum
`ρ_m(f, g) = sSup ((fun x => |f x - g x| + |1 / f x - 1 / g x|) '' [-(m + 1), m + 1])`.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory

/-- `eq:CICM`, `eq:CICMm`: Gaussian-weighted densities in `cicm` are integrable. -/
theorem integrable_cicm (f : ↥cicm) {a : ℝ} (ha : 0 < a) :
    Integrable (fun y : ℝ => Real.exp (-(a * y ^ 2)) * f.1 y) := by
  apply integrable_of_lintegral_ofReal_lt_top
  · exact (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2)).neg).mul f.2.1
  · intro x
    exact mul_nonneg (Real.exp_pos _).le (f.2.2.1 x).le
  · exact f.2.2.2 a ha

/-- `eq:CICM`, `eq:CICMm`: `1 / f` is continuous for `f ∈ cicm`. -/
theorem continuous_cicm_one_div (f : ↥cicm) : Continuous fun x => 1 / f.1 x := by
  exact continuous_const.div f.2.1 fun x => (f.2.2.1 x).ne'

/-- `eq:CICM`, `eq:CICMm`: the supremum over a nonempty window is at most any pointwise bound. -/
theorem sSup_image_Icc_le {u : ℝ → ℝ} {l r c : ℝ} (hlr : l ≤ r)
    (h : ∀ x ∈ Set.Icc l r, u x ≤ c) : sSup (u '' Set.Icc l r) ≤ c := by
  exact csSup_le ((Set.nonempty_Icc.2 hlr).image u) (Set.forall_mem_image.2 h)

/-- `eq:CICM`, `eq:CICMm`: the window supremum is nonnegative. -/
theorem cicmSup_nonneg (f g : ↥cicm) (m : ℕ) :
    0 ≤ sSup ((fun x : ℝ => |f.1 x - g.1 x| + |1 / f.1 x - 1 / g.1 x|) ''
      Set.Icc (-(m + 1 : ℝ)) (m + 1 : ℝ)) := by
  apply Real.sSup_nonneg
  rintro _ ⟨x, _, rfl⟩
  exact add_nonneg (abs_nonneg _) (abs_nonneg _)

/-- `eq:CICM`, `eq:CICMm`: the window supremum vanishes on the diagonal. -/
theorem cicmSup_self (f : ↥cicm) (m : ℕ) :
    sSup ((fun x : ℝ => |f.1 x - f.1 x| + |1 / f.1 x - 1 / f.1 x|) ''
      Set.Icc (-(m + 1 : ℝ)) (m + 1 : ℝ)) = 0 := by
  simp only [sub_self, abs_zero, add_zero]
  rw [(Set.nonempty_Icc.2 (neg_le_self (by positivity) : -(m + 1 : ℝ) ≤ m + 1)).image_const,
    csSup_singleton]

/-- `eq:CICM`, `eq:CICMm`: the window supremum is symmetric. -/
theorem cicmSup_comm (f g : ↥cicm) (m : ℕ) :
    sSup ((fun x : ℝ => |f.1 x - g.1 x| + |1 / f.1 x - 1 / g.1 x|) ''
        Set.Icc (-(m + 1 : ℝ)) (m + 1 : ℝ)) =
      sSup ((fun x : ℝ => |g.1 x - f.1 x| + |1 / g.1 x - 1 / f.1 x|) ''
        Set.Icc (-(m + 1 : ℝ)) (m + 1 : ℝ)) := by
  simp only [abs_sub_comm]

/-- `eq:CICM`, `eq:CICMm`: the window supremum satisfies the triangle inequality. -/
theorem cicmSup_triangle (f g h : ↥cicm) (m : ℕ) :
    sSup ((fun x : ℝ => |f.1 x - h.1 x| + |1 / f.1 x - 1 / h.1 x|) ''
        Set.Icc (-(m + 1 : ℝ)) (m + 1 : ℝ)) ≤
      sSup ((fun x : ℝ => |f.1 x - g.1 x| + |1 / f.1 x - 1 / g.1 x|) ''
        Set.Icc (-(m + 1 : ℝ)) (m + 1 : ℝ)) +
      sSup ((fun x : ℝ => |g.1 x - h.1 x| + |1 / g.1 x - 1 / h.1 x|) ''
        Set.Icc (-(m + 1 : ℝ)) (m + 1 : ℝ)) := by
  apply sSup_image_Icc_le (neg_le_self (by positivity))
  intro x hx
  have hfg := ContinuousOn.le_sSup_image_Icc
    (((f.2.1.sub g.2.1).abs.add
      ((continuous_cicm_one_div f).sub (continuous_cicm_one_div g)).abs).continuousOn) hx
  have hgh := ContinuousOn.le_sSup_image_Icc
    (((g.2.1.sub h.2.1).abs.add
      ((continuous_cicm_one_div g).sub (continuous_cicm_one_div h)).abs).continuousOn) hx
  change |f.1 x - g.1 x| + |1 / f.1 x - 1 / g.1 x| ≤
    sSup ((fun y : ℝ => |f.1 y - g.1 y| + |1 / f.1 y - 1 / g.1 y|) ''
      Set.Icc (-(m + 1 : ℝ)) (m + 1 : ℝ)) at hfg
  change |g.1 x - h.1 x| + |1 / g.1 x - 1 / h.1 x| ≤
    sSup ((fun y : ℝ => |g.1 y - h.1 y| + |1 / g.1 y - 1 / h.1 y|) ''
      Set.Icc (-(m + 1 : ℝ)) (m + 1 : ℝ)) at hgh
  have h₁ := abs_sub_le (f.1 x) (g.1 x) (h.1 x)
  have h₂ := abs_sub_le (1 / f.1 x) (1 / g.1 x) (1 / h.1 x)
  linarith

/-- `eq:CICM`, `eq:CICMm`: the pointwise quantity is at most the window supremum. -/
theorem abs_sub_add_abs_one_div_sub_le_cicmSup (f g : ↥cicm) (m : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-(m + 1 : ℝ)) (m + 1 : ℝ)) :
    |f.1 x - g.1 x| + |1 / f.1 x - 1 / g.1 x| ≤
      sSup ((fun x : ℝ => |f.1 x - g.1 x| + |1 / f.1 x - 1 / g.1 x|) ''
        Set.Icc (-(m + 1 : ℝ)) (m + 1 : ℝ)) := by
  exact ContinuousOn.le_sSup_image_Icc
    (((f.2.1.sub g.2.1).abs.add
      ((continuous_cicm_one_div f).sub (continuous_cicm_one_div g)).abs).continuousOn) hx

end GreensCDRP

end
