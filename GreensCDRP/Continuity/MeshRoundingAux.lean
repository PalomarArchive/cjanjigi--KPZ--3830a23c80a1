module

public import GreensCDRP.Frozen.Assumptions.EndpointInverseTemperatureHolderSeminorm
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-!
# Scalar rounding for the D3 mesh

These are the coordinate rounding steps in the D3 repair of `cor:growth`.
-/

@[expose] public section

namespace GreensCDRP

/-- D3 (`cor:growth`): rounding down stays in an integer window and moves by at most
one mesh interval. -/
theorem field_mesh_floor (R m : ℕ) (hm : 0 < m) (x : ℝ)
    (hx : x ∈ Set.Icc (-(R : ℝ)) R) :
    ⌊x * m⌋ ∈ Finset.Icc (-(R * m : ℤ)) (R * m) ∧
      (⌊x * m⌋ : ℝ) / m ≤ x ∧
      |x - (⌊x * m⌋ : ℝ) / m| ≤ 1 / m := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  have hlo : (-(R * m : ℤ) : ℝ) ≤ x * m := by
    push_cast
    nlinarith [hx.1]
  have hhi : x * m ≤ (R * m : ℤ) := by
    push_cast
    nlinarith [hx.2]
  have hf := Int.floor_le (x * m)
  have he := Int.lt_floor_add_one (x * m)
  have hdown : (⌊x * m⌋ : ℝ) / m ≤ x := (div_le_iff₀ hp).2 hf
  refine ⟨Finset.mem_Icc.mpr ⟨Int.le_floor.mpr (by simpa only [Int.cast_neg] using hlo), ?_⟩, hdown, ?_⟩
  · exact_mod_cast hf.trans hhi
  · rw [abs_of_nonneg (sub_nonneg.mpr hdown)]
    apply (le_div_iff₀ hp).2
    have hcancel : (⌊x * m⌋ : ℝ) / m * m = (⌊x * m⌋ : ℝ) :=
      div_mul_cancel₀ _ hp.ne'
    nlinarith

/-- D3 (`cor:growth`): rounding up stays in an integer window and moves by at most
one mesh interval. -/
theorem field_mesh_ceil (R m : ℕ) (hm : 0 < m) (x : ℝ)
    (hx : x ∈ Set.Icc (-(R : ℝ)) R) :
    ⌈x * m⌉ ∈ Finset.Icc (-(R * m : ℤ)) (R * m) ∧
      x ≤ (⌈x * m⌉ : ℝ) / m ∧
      |x - (⌈x * m⌉ : ℝ) / m| ≤ 1 / m := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  have hlo : (-(R * m : ℤ) : ℝ) ≤ x * m := by
    push_cast
    nlinarith [hx.1]
  have hhi : x * m ≤ (R * m : ℤ) := by
    push_cast
    nlinarith [hx.2]
  have hc := Int.le_ceil (x * m)
  have he := Int.ceil_lt_add_one (x * m)
  have hup : x ≤ (⌈x * m⌉ : ℝ) / m := (le_div_iff₀ hp).2 hc
  refine ⟨Finset.mem_Icc.mpr ⟨?_, Int.ceil_le.mpr hhi⟩, hup, ?_⟩
  · exact_mod_cast hlo.trans hc
  · rw [abs_of_nonpos (sub_nonpos.mpr hup)]
    apply (le_div_iff₀ hp).2
    have hcancel : (⌈x * m⌉ : ℝ) / m * m = (⌈x * m⌉ : ℝ) :=
      div_mul_cancel₀ _ hp.ne'
    nlinarith

/-- D3 (`cor:growth`): a space or temperature coordinate can be rounded toward zero
inside its integer window with error at most one mesh interval. -/
theorem field_mesh_toward_zero (R m : ℕ) (hm : 0 < m) (x : ℝ)
    (hx : x ∈ Set.Icc (-(R : ℝ)) R) :
    ∃ j ∈ Finset.Icc (-(R * m : ℤ)) (R * m),
      (j : ℝ) / m ∈ Set.Icc (-(R : ℝ)) R ∧
      |(j : ℝ) / m| ≤ |x| ∧ |x - (j : ℝ) / m| ≤ 1 / m := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  by_cases hx0 : 0 ≤ x
  · obtain ⟨hj, hdown, herr⟩ := field_mesh_floor R m hm x hx
    have hz : (0 : ℝ) ≤ (⌊x * m⌋ : ℝ) / m := by
      apply div_nonneg _ hp.le
      exact_mod_cast (Int.floor_nonneg.mpr (mul_nonneg hx0 hp.le))
    exact ⟨_, hj, ⟨(neg_nonpos.mpr (Nat.cast_nonneg R)).trans hz, hdown.trans hx.2⟩,
      by simpa only [abs_of_nonneg hz, abs_of_nonneg hx0] using hdown, herr⟩
  · obtain ⟨hj, hup, herr⟩ := field_mesh_ceil R m hm x hx
    have hz : (⌈x * m⌉ : ℝ) / m ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ hp.le
      exact_mod_cast (Int.ceil_nonpos.mpr (mul_nonpos_of_nonpos_of_nonneg
        (le_of_not_ge hx0) hp.le))
    exact ⟨_, hj, ⟨hx.1.trans hup, hz.trans (Nat.cast_nonneg R)⟩,
      by simpa only [abs_of_nonpos hz, abs_of_nonpos (le_of_not_ge hx0)] using neg_le_neg hup,
      herr⟩

end GreensCDRP

namespace GreensCDRP

/-- D3 (`cor:growth`): the sum of the five coordinate powers controls an increment,
including an infinite Hölder seminorm. -/
theorem field_mesh_holder_readout
    {Γ : Set ((ℝ × ℝ × ℝ × ℝ) × ℝ)} (f : ↥Γ → ℝ) (p q : ↥Γ) :
    ENNReal.ofReal |f p - f q| ≤
      ENNReal.ofReal
        (|p.1.1.2.2.1 - q.1.1.2.2.1| ^ (1 / 30 : ℝ) +
         |p.1.1.1 - q.1.1.1| ^ (1 / 30 : ℝ) +
         |p.1.1.2.2.2 - q.1.1.2.2.2| ^ (1 / 30 : ℝ) +
         |p.1.1.2.1 - q.1.1.2.1| ^ (1 / 30 : ℝ) +
         |p.1.2 - q.1.2| ^ (1 / 30 : ℝ)) *
      endpointInverseTemperatureHolderSeminorm (1 / 30) (1 / 30) (1 / 30) Γ f := by
  by_cases hpq : p = q
  · subst q
    simp only [sub_self, abs_zero, ENNReal.ofReal_zero, zero_le]
  let D := |p.1.1.2.2.1 - q.1.1.2.2.1| ^ (1 / 30 : ℝ) +
    |p.1.1.1 - q.1.1.1| ^ (1 / 30 : ℝ) +
    |p.1.1.2.2.2 - q.1.1.2.2.2| ^ (1 / 30 : ℝ) +
    |p.1.1.2.1 - q.1.1.2.1| ^ (1 / 30 : ℝ) +
    |p.1.2 - q.1.2| ^ (1 / 30 : ℝ)
  have hD : 0 < D := by
    have ht := Real.rpow_nonneg (abs_nonneg (p.1.1.2.2.1 - q.1.1.2.2.1)) (1 / 30 : ℝ)
    have hs := Real.rpow_nonneg (abs_nonneg (p.1.1.1 - q.1.1.1)) (1 / 30 : ℝ)
    have hx := Real.rpow_nonneg (abs_nonneg (p.1.1.2.2.2 - q.1.1.2.2.2)) (1 / 30 : ℝ)
    have hy := Real.rpow_nonneg (abs_nonneg (p.1.1.2.1 - q.1.1.2.1)) (1 / 30 : ℝ)
    have hb := Real.rpow_nonneg (abs_nonneg (p.1.2 - q.1.2)) (1 / 30 : ℝ)
    by_contra h
    have hd : D ≤ 0 := le_of_not_gt h
    have eqcoord : ∀ a b : ℝ, |a - b| ^ (1 / 30 : ℝ) = 0 → a = b := by
      intro a b hab
      exact sub_eq_zero.mp (abs_eq_zero.mp
        (((Real.rpow_eq_zero_iff_of_nonneg (abs_nonneg _)).mp hab).1))
    apply hpq
    apply Subtype.ext
    dsimp only [D] at hd
    exact Prod.ext (Prod.ext (eqcoord _ _ (by linarith))
      (Prod.ext (eqcoord _ _ (by linarith))
        (Prod.ext (eqcoord _ _ (by linarith)) (eqcoord _ _ (by linarith)))))
      (eqcoord _ _ (by linarith))
  have hratio : ENNReal.ofReal (|f p - f q| / D) ≤
      endpointInverseTemperatureHolderSeminorm (1 / 30) (1 / 30) (1 / 30) Γ f :=
    le_iSup_of_le p (le_iSup_of_le q (le_iSup_of_le hpq le_rfl))
  calc
    ENNReal.ofReal |f p - f q| =
        ENNReal.ofReal D * ENNReal.ofReal (|f p - f q| / D) := by
      rw [← ENNReal.ofReal_mul hD.le, ← mul_div_assoc,
        mul_div_cancel_left₀ _ hD.ne']
    _ ≤ _ := mul_le_mul_right hratio _

/-- D3 (`cor:growth`): a coordinate error at mesh size `k⁻¹²⁰` contributes at most
`k⁻⁴` to the common-exponent seminorm. -/
theorem field_mesh_coordinate_power (k a : ℝ) (hk : 0 < k) (ha : 0 ≤ a)
    (h : a ≤ 1 / k ^ (120 : ℕ)) :
    a ^ (1 / 30 : ℝ) ≤ k ^ (-4 : ℝ) := by
  have he : (1 / k ^ (120 : ℕ)) ^ (1 / 30 : ℝ) = k ^ (-4 : ℝ) := by
    have hbase : 1 / k ^ (120 : ℕ) = k ^ (-120 : ℝ) := by
      rw [Real.rpow_neg hk.le]
      simp only [Real.rpow_ofNat, one_div]
    rw [hbase, ← Real.rpow_mul hk.le]
    norm_num
  rw [← he]
  exact Real.rpow_le_rpow ha h (by norm_num)

end GreensCDRP
