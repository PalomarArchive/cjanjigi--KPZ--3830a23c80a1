module

public import GreensCDRP.Continuity.MeshRoundingAux
public import GreensCDRP.Frozen.Assumptions.TimeSpaceBox
public import GreensCDRP.Setting.GreenFunction
import Mathlib.Tactic

/-!
# D3 finite field mesh

The lattice construction and count used in the D3 repair of `cor:growth`.
-/

@[expose] public section

namespace GreensCDRP

open scoped ENNReal

private noncomputable def meshGrid (R m : ℕ) : Finset ℝ :=
  (Finset.Icc (-(R * m : ℤ)) (R * m)).image (fun j : ℤ => (j : ℝ) / m)

private theorem meshGrid_mem_window (R m : ℕ) (hm : 0 < m) {x : ℝ}
    (hx : x ∈ meshGrid R m) : x ∈ Set.Icc (-(R : ℝ)) R := by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hjlo, hjhi⟩ := Finset.mem_Icc.mp hj
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  constructor
  · apply (le_div_iff₀ hp).2
    have h : -((R : ℝ) * m) ≤ (j : ℝ) := by exact_mod_cast hjlo
    simpa only [neg_mul] using h
  · apply (div_le_iff₀ hp).2
    exact_mod_cast hjhi

private theorem meshGrid_card (R m : ℕ) :
    ((meshGrid R m).card : ℝ) ≤ 2 * R * m + 1 := by
  have hc : ((Finset.Icc (-(R * m : ℤ)) (R * m)).card : ℝ) =
      2 * R * m + 1 := by
    have hnonneg : (0 : ℤ) ≤ (R : ℤ) * m := mul_nonneg (by positivity) (by positivity)
    have h := Int.card_Icc_of_le (a := -(R * m : ℤ)) (b := R * m) (by omega)
    have hreal := congrArg (fun j : ℤ => (j : ℝ)) h
    push_cast at hreal
    linarith only [hreal]
  exact (Nat.cast_le.mpr (Finset.card_image_le)).trans hc.le

private noncomputable def meshProduct (T B K m : ℕ) :
    Finset ((ℝ × ℝ × ℝ × ℝ) × ℝ) :=
  ((meshGrid T m).product ((meshGrid K m).product
    ((meshGrid T m).product (meshGrid K m)))).product (meshGrid B m)

private theorem meshProduct_mem_box (T B K m : ℕ) (hm : 0 < m)
    {p : (ℝ × ℝ × ℝ × ℝ) × ℝ} (hp : p ∈ meshProduct T B K m)
    (horder : p.1.1 ≤ p.1.2.2.1) :
    p ∈ timeSpaceBox T K ×ˢ Set.Icc (-(B : ℝ)) B := by
  rcases Finset.mem_product.mp hp with ⟨hquad, hb⟩
  rcases Finset.mem_product.mp hquad with ⟨hs, hrest⟩
  rcases Finset.mem_product.mp hrest with ⟨hy, hrest⟩
  rcases Finset.mem_product.mp hrest with ⟨ht, hx⟩
  exact ⟨⟨horder, meshGrid_mem_window T m hm hs,
    meshGrid_mem_window T m hm ht, meshGrid_mem_window K m hm hy,
    meshGrid_mem_window K m hm hx⟩, meshGrid_mem_window B m hm hb⟩

/-- D3 (`cor:growth`): before imposing the time order, the five lattice coordinates
have the product count of their integer windows. -/
private theorem field_mesh_product_count (T B K m : ℕ) :
    ((meshProduct T B K m).card : ℝ) ≤
      (2 * T * m + 1) * ((2 * K * m + 1) *
        ((2 * T * m + 1) * (2 * K * m + 1))) * (2 * B * m + 1) := by
  simp only [meshProduct, Finset.product_eq_sprod, Finset.card_product, Nat.cast_mul]
  gcongr <;> apply meshGrid_card

end GreensCDRP

namespace GreensCDRP

/-- D3 (`cor:growth`): an ordered finite mesh with a constant chosen before the dyadic
scale controls every field by its closed-box Hölder seminorm. -/
theorem exists_field_box_mesh (T B : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
      ∃ F : Finset ↥(timeSpaceBox T ((2 : ℝ) ^ n) ×ˢ Set.Icc (-(B : ℝ)) B),
        (F.card : ℝ) ≤ c * ((2 : ℝ) ^ n) ^ (602 : ℕ) ∧
        ∀ z : NormalizedGreenFunction,
          ∀ p : ↥(timeSpaceBox T ((2 : ℝ) ^ n) ×ˢ Set.Icc (-(B : ℝ)) B),
            ∃ q ∈ F,
              ENNReal.ofReal (abs
                (z (⟨p.1.1, p.2.1.1⟩, p.1.2) - z (⟨q.1.1, q.2.1.1⟩, q.1.2))) ≤
                ENNReal.ofReal (5 * ((2 : ℝ) ^ n) ^ (-4 : ℝ)) *
                  endpointInverseTemperatureHolderSeminorm (1 / 30) (1 / 30) (1 / 30)
                    (timeSpaceBox T ((2 : ℝ) ^ n) ×ˢ Set.Icc (-(B : ℝ)) B)
                    (fun r => z (⟨r.1.1, r.2.1.1⟩, r.1.2)) := by
  classical
  refine ⟨(2 * T + 1 : ℝ) ^ 2 * 9 * (2 * B + 1), by positivity, ?_⟩
  intro n
  let K : ℕ := 2 ^ n
  let m : ℕ := K ^ 120
  have hK : (K : ℝ) = (2 : ℝ) ^ n := by simp only [K, Nat.cast_pow, Nat.cast_ofNat]
  have hKnat : 1 ≤ K := one_le_pow₀ (by decide)
  have hmnat : 0 < m := pow_pos (lt_of_lt_of_le (by decide) hKnat) _
  have hk : (1 : ℝ) ≤ K := by exact_mod_cast hKnat
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast (one_le_pow₀ hKnat)
  let Γ := timeSpaceBox T ((2 : ℝ) ^ n) ×ˢ Set.Icc (-(B : ℝ)) B
  let A := (meshProduct T B K m).filter (fun p => p ∈ Γ)
  let F : Finset ↥Γ := A.attach.image (fun p => ⟨p.1, (Finset.mem_filter.mp p.2).2⟩)
  refine ⟨F, ?_, ?_⟩
  · -- Count the full lattice before filtering by the time order.
    have hc : F.card ≤ (meshProduct T B K m).card := by
      calc
        F.card ≤ A.attach.card := Finset.card_image_le
        _ = A.card := Finset.card_attach
        _ ≤ (meshProduct T B K m).card := Finset.card_filter_le _ _
    have hT : 2 * (T : ℝ) * m + 1 ≤ (2 * T + 1) * (K : ℝ) ^ 120 := by
      have hmcast : (m : ℝ) = (K : ℝ) ^ 120 := by simp only [m, Nat.cast_pow]
      rw [← hmcast]
      nlinarith only [hm]
    have hB : 2 * (B : ℝ) * m + 1 ≤ (2 * B + 1) * (K : ℝ) ^ 120 := by
      have hmcast : (m : ℝ) = (K : ℝ) ^ 120 := by simp only [m, Nat.cast_pow]
      rw [← hmcast]
      nlinarith only [hm]
    have hspace : 2 * (K : ℝ) * m + 1 ≤ 3 * (K : ℝ) ^ 121 := by
      have hkm : (K : ℝ) * m = (K : ℝ) ^ 121 := by
        rw [show (m : ℝ) = (K : ℝ) ^ 120 by simp only [m, Nat.cast_pow]]
        exact (pow_succ' (K : ℝ) 120).symm
      rw [← hkm]
      linarith only [one_le_mul_of_one_le_of_one_le hk hm]
    calc
      (F.card : ℝ) ≤ ((meshProduct T B K m).card : ℝ) := by exact_mod_cast hc
      _ ≤ _ := field_mesh_product_count T B K m
      _ ≤ ((2 * T + 1) * (K : ℝ) ^ 120) * ((3 * (K : ℝ) ^ 121) *
          (((2 * T + 1) * (K : ℝ) ^ 120) * (3 * (K : ℝ) ^ 121))) *
          ((2 * B + 1) * (K : ℝ) ^ 120) := by
        gcongr
      _ = (2 * T + 1 : ℝ) ^ 2 * 9 * (2 * B + 1) * ((2 : ℝ) ^ n) ^ 602 := by
        rw [← hK]
        ring
  · intro z p
    -- Round the two times outward and the other three coordinates toward zero.
    have hs := field_mesh_floor T m hmnat p.1.1.1 p.2.1.2.1
    have ht := field_mesh_ceil T m hmnat p.1.1.2.2.1 p.2.1.2.2.1
    have hyp : p.1.1.2.1 ∈ Set.Icc (-(K : ℝ)) K := by
      rw [hK]
      exact p.2.1.2.2.2.1
    have hxp : p.1.1.2.2.2 ∈ Set.Icc (-(K : ℝ)) K := by
      rw [hK]
      exact p.2.1.2.2.2.2
    obtain ⟨jy, hjy, _, _, hey⟩ := field_mesh_toward_zero K m hmnat p.1.1.2.1 hyp
    obtain ⟨jx, hjx, _, _, hex⟩ := field_mesh_toward_zero K m hmnat p.1.1.2.2.2 hxp
    obtain ⟨jb, hjb, _, _, heb⟩ := field_mesh_toward_zero B m hmnat p.1.2 p.2.2
    let q₀ : (ℝ × ℝ × ℝ × ℝ) × ℝ :=
      (( (⌊p.1.1.1 * m⌋ : ℝ) / m, (jy : ℝ) / m,
          (⌈p.1.1.2.2.1 * m⌉ : ℝ) / m, (jx : ℝ) / m), (jb : ℝ) / m)
    have hprod : q₀ ∈ meshProduct T B K m := by
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_image.mpr ⟨_, hs.1, rfl⟩, Finset.mem_product.mpr
          ⟨Finset.mem_image.mpr ⟨_, hjy, rfl⟩, Finset.mem_product.mpr
            ⟨Finset.mem_image.mpr ⟨_, ht.1, rfl⟩,
              Finset.mem_image.mpr ⟨_, hjx, rfl⟩⟩⟩⟩,
        Finset.mem_image.mpr ⟨_, hjb, rfl⟩⟩
    have hqΓ : q₀ ∈ Γ := by
      have h := meshProduct_mem_box T B K m hmnat hprod
        (hs.2.1.trans (p.2.1.1.trans ht.2.1))
      simpa only [hK] using h
    let q : ↥Γ := ⟨q₀, hqΓ⟩
    refine ⟨q, ?_, ?_⟩
    · exact Finset.mem_image.mpr
        ⟨⟨q₀, Finset.mem_filter.mpr ⟨hprod, hqΓ⟩⟩, Finset.mem_attach _ _, rfl⟩
    -- Raise each of the five coordinate errors to the common exponent.
    have hscale : (1 : ℝ) / m = 1 / ((2 : ℝ) ^ n) ^ (120 : ℕ) := by
      simp only [m, Nat.cast_pow, hK]
    have hcoord (a : ℝ) (ha : 0 ≤ a) (he : a ≤ 1 / m) :
        a ^ (1 / 30 : ℝ) ≤ ((2 : ℝ) ^ n) ^ (-4 : ℝ) :=
      field_mesh_coordinate_power _ a (by positivity) ha (he.trans_eq hscale)
    have hsum :
        |p.1.1.2.2.1 - q.1.1.2.2.1| ^ (1 / 30 : ℝ) +
        |p.1.1.1 - q.1.1.1| ^ (1 / 30 : ℝ) +
        |p.1.1.2.2.2 - q.1.1.2.2.2| ^ (1 / 30 : ℝ) +
        |p.1.1.2.1 - q.1.1.2.1| ^ (1 / 30 : ℝ) +
        |p.1.2 - q.1.2| ^ (1 / 30 : ℝ) ≤ 5 * ((2 : ℝ) ^ n) ^ (-4 : ℝ) := by
      have h₁ := hcoord _ (abs_nonneg _) ht.2.2
      have h₂ := hcoord _ (abs_nonneg _) hs.2.2
      have h₃ := hcoord _ (abs_nonneg _) hex
      have h₄ := hcoord _ (abs_nonneg _) hey
      have h₅ := hcoord _ (abs_nonneg _) heb
      change _ ≤ _
      dsimp only [q, q₀]
      linarith only [h₁, h₂, h₃, h₄, h₅]
    exact (field_mesh_holder_readout
      (fun r : ↥Γ => z (⟨r.1.1, r.2.1.1⟩, r.1.2)) p q).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal hsum) _)

end GreensCDRP
