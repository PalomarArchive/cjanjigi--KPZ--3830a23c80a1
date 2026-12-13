module

public import GreensCDRP.Frozen.KMG.StrictTotalPositivity
public import KPZErgodicity.Frozen.AppendixC.Green
public import Mathlib.Order.Fin.Tuple

/-! Deterministic CDRP Green ratio interpolation for `cor:what->w` and `bus-shear`. -/

@[expose] public section

namespace KPZErgodicity

private theorem green_pos (g : GreensCDRP.NormalizedGreenFunction)
    (hg : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction g)
    (s t : ℝ) (hst : s < t) (u x : ℝ) :
    0 < AppendixC.green g s u t x hst := by
  have h := hg 1 (by decide) s t hst 1 (fun _ => x) (fun _ => u)
    (by intro i j hij; have he : i = j := Subsingleton.elim _ _
        exact (ne_of_lt hij he).elim)
    (by intro i j hij; have he : i = j := Subsingleton.elim _ _
        exact (ne_of_lt hij he).elim)
  change 0 < Matrix.det (Matrix.of (fun (_ : Fin 1) (_ : Fin 1) =>
    AppendixC.green g s u t x hst)) at h
  rw [Matrix.det_fin_one] at h
  exact h

private theorem ratio_minor (g : GreensCDRP.NormalizedGreenFunction)
    (hg : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction g)
    (s t : ℝ) (hst : s < t) (n : ℕ) (hn : 0 < n)
    (x v : Fin n → ℝ) (hx : StrictMono x) (hv : StrictMono v) :
    0 < Matrix.det (Matrix.of (fun i j =>
      AppendixC.green g s (v i) t (x j) hst / AppendixC.green g s 0 t (x j) hst)) := by
  -- Scale each column of the strictly positive minor by its positive base entry.
  have h := hg n hn s t hst 1 x v hx hv
  change 0 < Matrix.det (Matrix.of (fun i j =>
    AppendixC.green g s (v i) t (x j) hst)) at h
  simp_rw [div_eq_inv_mul]
  have he := Matrix.det_mul_row (fun j => (AppendixC.green g s 0 t (x j) hst)⁻¹)
    (Matrix.of (fun i j => AppendixC.green g s (v i) t (x j) hst))
  simp only [Matrix.of_apply] at he
  rw [he]
  exact mul_pos (Finset.prod_pos (fun j _ => inv_pos.mpr (green_pos g hg s t hst 0 (x j)))) h

/-- CDRP Green ratios interpolate on the right of a terminal grid interval
(cor:what->w, bus-shear). -/
theorem green_ratio_interpolation_right (g : GreensCDRP.NormalizedGreenFunction)
    (hg : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction g)
    (s t : ℝ) (hst : s < t) (u y z b : ℝ)
    (hu : 0 ≤ u) (hyz : y < z) (hzb : z < b) :
    let F := fun u x => AppendixC.green g s u t x hst / AppendixC.green g s 0 t x hst
    0 ≤ F u z - F u y ∧
      (F u z - F u y) * (F (-1) z - F (-1) b) ≤
        (F (-1) y - F (-1) z) * (F u b - F u z) := by
  let F := fun u x => AppendixC.green g s u t x hst / AppendixC.green g s 0 t x hst
  have hbase (x : ℝ) : F 0 x = 1 := div_self (ne_of_gt (green_pos g hg s t hst 0 x))
  change 0 ≤ F u z - F u y ∧
    (F u z - F u y) * (F (-1) z - F (-1) b) ≤
      (F (-1) y - F (-1) z) * (F u b - F u z)
  rcases eq_or_lt_of_le hu with he | hu
  · subst u
    simp only [hbase, sub_self, mul_zero, zero_mul, le_refl, and_self]
  -- Rank two gives the monotonicity of the positive-source ratio.
  have htwo := ratio_minor g hg s t hst 2 (by decide) ![y,z] ![0,u]
    (strictMono_vecEmpty.vecCons hyz) (strictMono_vecEmpty.vecCons hu)
  change 0 < Matrix.det (Matrix.of (fun (i j : Fin 2) => F (![0,u] i) (![y,z] j))) at htwo
  rw [Matrix.det_fin_two] at htwo
  change 0 < F 0 y * F u z - F 0 z * F u y at htwo
  rw [hbase, hbase, one_mul, one_mul] at htwo
  -- Rank three, with source rows (-1,0,u), gives the product comparison.
  have hthree := ratio_minor g hg s t hst 3 (by decide) ![y,z,b] ![-1,0,u]
    ((strictMono_vecEmpty.vecCons hzb).vecCons hyz)
    ((strictMono_vecEmpty.vecCons hu).vecCons (by norm_num))
  change 0 < Matrix.det (Matrix.of (fun (i j : Fin 3) => F (![-1,0,u] i) (![y,z,b] j))) at hthree
  rw [Matrix.det_fin_three] at hthree
  change 0 < F (-1) y * F 0 z * F u b - F (-1) y * F 0 b * F u z -
    F (-1) z * F 0 y * F u b + F (-1) z * F 0 b * F u y +
    F (-1) b * F 0 y * F u z - F (-1) b * F 0 z * F u y at hthree
  simp only [hbase, mul_one] at hthree
  exact ⟨le_of_lt htwo, by nlinarith only [hthree]⟩

/-- CDRP Green ratios interpolate on the left of a terminal grid interval
(cor:what->w, bus-shear). -/
theorem green_ratio_interpolation_left (g : GreensCDRP.NormalizedGreenFunction)
    (hg : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction g)
    (s t : ℝ) (hst : s < t) (u a y z : ℝ)
    (hu : u ≤ 0) (hay : a < y) (hyz : y < z) :
    let F := fun u x => AppendixC.green g s u t x hst / AppendixC.green g s 0 t x hst
    0 ≤ F u y - F u z ∧
      (F u y - F u z) * (F 1 y - F 1 a) ≤
        (F 1 z - F 1 y) * (F u a - F u y) := by
  let F := fun u x => AppendixC.green g s u t x hst / AppendixC.green g s 0 t x hst
  have hbase (x : ℝ) : F 0 x = 1 := div_self (ne_of_gt (green_pos g hg s t hst 0 x))
  change 0 ≤ F u y - F u z ∧
    (F u y - F u z) * (F 1 y - F 1 a) ≤
      (F 1 z - F 1 y) * (F u a - F u y)
  rcases lt_or_eq_of_le hu with hu | he
  · -- Rank two gives the monotonicity of the negative-source ratio.
    have htwo := ratio_minor g hg s t hst 2 (by decide) ![y,z] ![u,0]
      (strictMono_vecEmpty.vecCons hyz) (strictMono_vecEmpty.vecCons hu)
    change 0 < Matrix.det (Matrix.of (fun (i j : Fin 2) => F (![u,0] i) (![y,z] j))) at htwo
    rw [Matrix.det_fin_two] at htwo
    change 0 < F u y * F 0 z - F u z * F 0 y at htwo
    rw [hbase, hbase, mul_one, mul_one] at htwo
    -- Rank three, with source rows (u,0,1), gives the product comparison.
    have hthree := ratio_minor g hg s t hst 3 (by decide) ![a,y,z] ![u,0,1]
      ((strictMono_vecEmpty.vecCons hyz).vecCons hay)
      ((strictMono_vecEmpty.vecCons (by norm_num)).vecCons hu)
    change 0 < Matrix.det (Matrix.of (fun (i j : Fin 3) => F (![u,0,1] i) (![a,y,z] j))) at hthree
    rw [Matrix.det_fin_three] at hthree
    change 0 < F u a * F 0 y * F 1 z - F u a * F 0 z * F 1 y -
      F u y * F 0 a * F 1 z + F u y * F 0 z * F 1 a +
      F u z * F 0 a * F 1 y - F u z * F 0 y * F 1 a at hthree
    simp only [hbase, mul_one] at hthree
    exact ⟨le_of_lt htwo, by nlinarith only [hthree]⟩
  · subst u
    simp only [hbase, sub_self, mul_zero, zero_mul, le_refl, and_self]

end KPZErgodicity

end
