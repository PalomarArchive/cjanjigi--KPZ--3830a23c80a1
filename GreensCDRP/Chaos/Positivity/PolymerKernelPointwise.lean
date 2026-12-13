module

public import GreensCDRP.Chaos.Positivity.PolymerKernelDomination
import GreensCDRP.Chaos.Positivity.PolymerBridges
import GreensCDRP.GaussianAdapters.HeatKernel
import RandomWalk.LocalLimit
import RandomWalk.Counting
import Mathlib.Tactic

/-! # Pointwise convergence from the random-walk local limit

Discrete approximation used for the moment input in `lem:mombd`; the limiting kernel is
the kernel of `eq:SHEchaos`.
-/

@[expose] public section

open MeasureTheory Filter Topology RandomWalk Classical
open scoped BigOperators ENNReal

namespace GreensCDRP.PolymerKernelLimit

private theorem tendsto_wp (ε : ℕ → ℝ) (m : ℕ → ℕ) (z : ℕ → ℤ) (r x : ℝ)
    (hε0 : Tendsto ε atTop (𝓝 0)) (hpar : ∀ᶠ j in atTop, Even ((m j : ℤ) + z j)) (hr : 0 < r)
    (hmε : Tendsto (fun j => (m j : ℝ) * ε j) atTop (𝓝 r))
    (hzε : Tendsto (fun j => (z j : ℝ) * Real.sqrt (ε j)) atTop (𝓝 x)) :
    Tendsto (fun j => walkProbability (m j) (z j) / (2 * Real.sqrt (ε j))) atTop
      (𝓝 (heat r x)) := by
  set m' : ℕ → ℕ := fun j => if Even ((m j : ℤ) + z j) then m j else 0 with hm'def
  set z' : ℕ → ℤ := fun j => if Even ((m j : ℤ) + z j) then z j else 0 with hz'def
  have hm' : ∀ᶠ j in atTop, m' j = m j :=
    hpar.mono (fun j hj => by simp only [m', hj, ite_true])
  have hz' : ∀ᶠ j in atTop, z' j = z j :=
    hpar.mono (fun j hj => by simp only [z', hj, ite_true])
  have hpar' : ∀ j, Even ((m' j : ℤ) + z' j) := fun j => by
    by_cases hj : Even ((m j : ℤ) + z j)
    · simp only [m', z', hj, ite_true]
    · simp only [m', z', hj, ite_false, Nat.cast_zero, add_zero]
      exact ⟨0, rfl⟩
  have h := (tendsto_walkProbability_div_two_sqrt ε m' z' r x hε0 hpar' hr
    (hmε.congr' (hm'.mono fun j hj => by simp only [hj]))
    (hzε.congr' (hz'.mono fun j hj => by simp only [hj]))).2
  have hval : heat r x = (Real.sqrt (2 * Real.pi * r))⁻¹ * Real.exp (-x ^ 2 / (2 * r)) := by
    unfold heat
    rw [Set.indicator_of_mem (show r ∈ Set.Ioi (0 : ℝ) from hr), mul_one]
  rw [hval]
  refine h.congr' ?_
  filter_upwards [hm', hz'] with j h1 h2
  rw [h1, h2]

/-! #### The discrete point of a continuum point -/

/-- The time index of the cell containing `q j`. Auxiliary to `lem:mombd`. -/
noncomputable def timeIndex (n K : ℕ) (τ : ℝ) (q : Fin K → ℝ × ℝ) (j : Fin K) : ℕ :=
  ⌊(q j).1 / polymerMesh n τ⌋₊ + 1

/-- The site index of the cell containing `q j`, of the parity of the time index. Auxiliary to `lem:mombd`. -/
noncomputable def spaceIndex (n K : ℕ) (τ : ℝ) (q : Fin K → ℝ × ℝ) (j : Fin K) : ℤ :=
  ⌊(q j).2 / Real.sqrt (polymerMesh n τ)⌋ +
    if Even (⌊(q j).2 / Real.sqrt (polymerMesh n τ)⌋ + (timeIndex n K τ q j : ℤ)) then 0 else 1

/-- The time indices padded with the two bridge endpoints; auxiliary to `lem:mombd`. -/
noncomputable def paddedTimeIndices (n K : ℕ) (τ : ℝ) (q : Fin K → ℝ × ℝ) : Fin (K + 2) → ℕ :=
  Fin.cons 0 (Fin.snoc (timeIndex n K τ q) (polymerLength n))

/-- The space indices padded with the two bridge endpoints; auxiliary to `lem:mombd`. -/
noncomputable def paddedSpaceIndices (n K : ℕ) (τ : ℝ) (q : Fin K → ℝ × ℝ) : Fin (K + 2) → ℤ :=
  Fin.cons 0 (Fin.snoc (spaceIndex n K τ q) 0)

private theorem floor_time {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) :
    (((⌊t / ε⌋₊ + 1 : ℕ) : ℝ) - 1) * ε ≤ t ∧ t < ((⌊t / ε⌋₊ + 1 : ℕ) : ℝ) * ε := by
  push_cast
  have h1 := Nat.floor_le (div_nonneg ht hε.le)
  have h2 := Nat.lt_floor_add_one (t / ε)
  constructor
  · rw [add_sub_cancel_right]
    calc (⌊t / ε⌋₊ : ℝ) * ε ≤ t / ε * ε := by gcongr
      _ = t := by field_simp
  · calc t = t / ε * ε := by field_simp
      _ < _ := by gcongr

private theorem floor_space {x s : ℝ} (hs : 0 < s) (i : ℕ) :
    (((⌊x / s⌋ + if Even (⌊x / s⌋ + (i : ℤ)) then 0 else 1 : ℤ) : ℝ) - 1) * s ≤ x ∧
      x < (((⌊x / s⌋ + if Even (⌊x / s⌋ + (i : ℤ)) then 0 else 1 : ℤ) : ℝ) + 1) * s ∧
      Even ((i : ℤ) + (⌊x / s⌋ + if Even (⌊x / s⌋ + (i : ℤ)) then 0 else 1)) := by
  have h1 := Int.floor_le (x / s)
  have h2 := Int.lt_floor_add_one (x / s)
  have hxs : x / s * s = x := by field_simp
  by_cases he : Even (⌊x / s⌋ + (i : ℤ))
  · simp only [he, ite_true, add_zero]
    refine ⟨?_, ?_, by rwa [add_comm]⟩
    · calc ((⌊x / s⌋ : ℝ) - 1) * s ≤ x / s * s := by gcongr; linarith
        _ = x := hxs
    · calc x = x / s * s := hxs.symm
        _ < _ := by gcongr
  · simp only [he, ite_false]
    refine ⟨?_, ?_, ?_⟩
    · push_cast
      calc ((⌊x / s⌋ : ℝ) + 1 - 1) * s ≤ x / s * s := by gcongr; linarith
        _ = x := hxs
    · push_cast
      calc x = x / s * s := hxs.symm
        _ < _ := by gcongr; linarith
    · rw [Int.not_even_iff_odd] at he
      have : (i : ℤ) + (⌊x / s⌋ + 1) = (⌊x / s⌋ + (i : ℤ)) + 1 := by ring
      rw [this]
      exact he.add_one

private theorem paddedTimeIndices_inner (n K : ℕ) (τ : ℝ) (q : Fin K → ℝ × ℝ) (j : Fin K) :
    paddedTimeIndices n K τ q j.castSucc.succ = timeIndex n K τ q j := by
  simp [paddedTimeIndices]

private theorem paddedTimeIndices_last' (n K : ℕ) (τ : ℝ) (q : Fin K → ℝ × ℝ) :
    paddedTimeIndices n K τ q (Fin.last K).succ = polymerLength n := by
  simp [paddedTimeIndices]

private theorem paddedSpaceIndices_inner (n K : ℕ) (τ : ℝ) (q : Fin K → ℝ × ℝ) (j : Fin K) :
    paddedSpaceIndices n K τ q j.castSucc.succ = spaceIndex n K τ q j := by
  simp [paddedSpaceIndices]

private theorem paddedSpaceIndices_last' (n K : ℕ) (τ : ℝ) (q : Fin K → ℝ × ℝ) :
    paddedSpaceIndices n K τ q (Fin.last K).succ = 0 := by
  simp [paddedSpaceIndices]

private theorem mesh_tendsto (τ : ℝ) : Tendsto (fun n => polymerMesh n τ) atTop (𝓝 0) := by
  unfold polymerMesh
  refine tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ?_)
  exact tendsto_atTop_mono (fun n => show n ≤ polymerLength n by unfold polymerLength; omega)
    tendsto_id

/-- The square root of the discrete mesh tends to zero; auxiliary to `lem:mombd`. -/
theorem sqrt_mesh_tendsto (τ : ℝ) :
    Tendsto (fun n => Real.sqrt (polymerMesh n τ)) atTop (𝓝 0) := by
  have := (mesh_tendsto τ).sqrt
  rwa [Real.sqrt_zero] at this

/-- The discrete point of the cell containing a continuum point. -/
private theorem paddedTimeIndices_bounds {K : ℕ} {τ : ℝ} (hτ : 0 < τ) {q : Fin K → ℝ × ℝ}
    (hq0 : ∀ j, 0 ≤ (q j).1) (n : ℕ) (l : Fin (K + 2)) :
    (paddedTimeIndices n K τ q l : ℝ) * polymerMesh n τ - polymerMesh n τ ≤ (paddedCoordinates K τ q l).1 ∧
      (paddedCoordinates K τ q l).1 ≤ (paddedTimeIndices n K τ q l : ℝ) * polymerMesh n τ ∧
      |(paddedCoordinates K τ q l).2 - (paddedSpaceIndices n K τ q l : ℝ) * Real.sqrt (polymerMesh n τ)| ≤
        Real.sqrt (polymerMesh n τ) ∧
      Even ((paddedTimeIndices n K τ q l : ℤ) + paddedSpaceIndices n K τ q l) := by
  have hε := mesh_pos (n := n) hτ
  have hs := Real.sqrt_pos.2 hε
  cases l using Fin.cases with
  | zero =>
    have h0 : paddedTimeIndices n K τ q 0 = 0 := rfl
    have h1 : paddedSpaceIndices n K τ q 0 = 0 := rfl
    rw [h0, h1, paddedCoordinates_zero]
    simp only [Nat.cast_zero, Int.cast_zero, zero_mul, sub_zero, abs_zero, add_zero]
    exact ⟨by linarith, le_refl _, hs.le, ⟨0, rfl⟩⟩
  | succ l =>
    cases l using Fin.lastCases with
    | last =>
      rw [paddedTimeIndices_last', paddedSpaceIndices_last', paddedCoordinates_last', length_mul_mesh]
      simp only [Int.cast_zero, zero_mul, sub_zero, abs_zero, add_zero]
      exact ⟨by linarith, le_refl _, hs.le, by exact_mod_cast even_polymerLength n⟩
    | cast j =>
      rw [paddedTimeIndices_inner, paddedSpaceIndices_inner, paddedCoordinates_inner]
      have ht := floor_time (hq0 j) hε
      have hx := floor_space (x := (q j).2) hs (timeIndex n K τ q j)
      unfold spaceIndex
      unfold timeIndex at ht hx ⊢
      refine ⟨by linarith [ht.1], ht.2.le, ?_, hx.2.2⟩
      rw [abs_le]
      constructor <;> nlinarith [hx.1, hx.2.1]

private theorem paddedTimeIndices_tendsto {K : ℕ} {τ : ℝ} (hτ : 0 < τ) {q : Fin K → ℝ × ℝ}
    (hq0 : ∀ j, 0 ≤ (q j).1) (l : Fin (K + 2)) :
    Tendsto (fun n => (paddedTimeIndices n K τ q l : ℝ) * polymerMesh n τ) atTop
        (𝓝 (paddedCoordinates K τ q l).1) ∧
      Tendsto (fun n => (paddedSpaceIndices n K τ q l : ℝ) * Real.sqrt (polymerMesh n τ)) atTop
        (𝓝 (paddedCoordinates K τ q l).2) := by
  constructor
  · have hup : Tendsto (fun n => (paddedCoordinates K τ q l).1 + polymerMesh n τ) atTop
        (𝓝 (paddedCoordinates K τ q l).1) := by
      simpa using tendsto_const_nhds.add (mesh_tendsto τ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun n => (paddedTimeIndices_bounds hτ hq0 n l).2.1) (fun n => ?_)
    have := (paddedTimeIndices_bounds hτ hq0 n l).1
    simp only
    linarith
  · have hup : Tendsto (fun n => (paddedCoordinates K τ q l).2 + Real.sqrt (polymerMesh n τ)) atTop
        (𝓝 (paddedCoordinates K τ q l).2) := by
      simpa using tendsto_const_nhds.add (sqrt_mesh_tendsto τ)
    have hlo : Tendsto (fun n => (paddedCoordinates K τ q l).2 - Real.sqrt (polymerMesh n τ)) atTop
        (𝓝 (paddedCoordinates K τ q l).2) := by
      simpa using tendsto_const_nhds.sub (sqrt_mesh_tendsto τ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hup (fun n => ?_) (fun n => ?_)
    · have := abs_le.1 (paddedTimeIndices_bounds hτ hq0 n l).2.2.1
      simp only
      linarith
    · have := abs_le.1 (paddedTimeIndices_bounds hτ hq0 n l).2.2.1
      simp only
      linarith

/-- Two ordered points are eventually at least two steps apart, in a cone. -/
private theorem eventually_gap {K : ℕ} {τ : ℝ} (hτ : 0 < τ) {q : Fin K → ℝ × ℝ}
    (hq0 : ∀ j, 0 ≤ (q j).1) (hmono : StrictMono (fun l => (paddedCoordinates K τ q l).1))
    {l l' : Fin (K + 2)} (hll : l < l') :
    ∀ᶠ n in atTop, paddedTimeIndices n K τ q l + 2 ≤ paddedTimeIndices n K τ q l' ∧
      |paddedSpaceIndices n K τ q l' - paddedSpaceIndices n K τ q l| ≤ (paddedTimeIndices n K τ q l' : ℤ) - paddedTimeIndices n K τ q l := by
  have hT : (paddedCoordinates K τ q l).1 < (paddedCoordinates K τ q l').1 := hmono hll
  have h1 := (paddedTimeIndices_tendsto hτ hq0 l').1.sub (paddedTimeIndices_tendsto hτ hq0 l).1
  have hZ : Tendsto (fun n => ((paddedSpaceIndices n K τ q l' : ℝ) - paddedSpaceIndices n K τ q l) * polymerMesh n τ)
      atTop (𝓝 0) := by
    have h := ((paddedTimeIndices_tendsto hτ hq0 l').2.sub (paddedTimeIndices_tendsto hτ hq0 l).2).mul
      (sqrt_mesh_tendsto τ)
    rw [mul_zero] at h
    refine h.congr (fun n => ?_)
    have hε := mesh_pos (n := n) hτ
    have hss : Real.sqrt (polymerMesh n τ) * Real.sqrt (polymerMesh n τ) = polymerMesh n τ :=
      Real.mul_self_sqrt hε.le
    calc ((paddedSpaceIndices n K τ q l' : ℝ) * Real.sqrt (polymerMesh n τ) -
          (paddedSpaceIndices n K τ q l : ℝ) * Real.sqrt (polymerMesh n τ)) * Real.sqrt (polymerMesh n τ)
        = ((paddedSpaceIndices n K τ q l' : ℝ) - paddedSpaceIndices n K τ q l) *
          (Real.sqrt (polymerMesh n τ) * Real.sqrt (polymerMesh n τ)) := by ring
      _ = _ := by rw [hss]
  have h2 := (h1.sub ((mesh_tendsto τ).const_mul 2)).sub hZ.abs
  rw [mul_zero, abs_zero, sub_zero, sub_zero] at h2
  filter_upwards [h2.eventually (lt_mem_nhds (sub_pos.2 hT))] with n hn
  have hε := mesh_pos (n := n) hτ
  have hA : |((paddedSpaceIndices n K τ q l' : ℝ) - paddedSpaceIndices n K τ q l)| * polymerMesh n τ <
      ((paddedTimeIndices n K τ q l' : ℝ) - paddedTimeIndices n K τ q l - 2) * polymerMesh n τ := by
    rw [abs_mul, abs_of_pos hε] at hn
    linarith
  have hB := lt_of_mul_lt_mul_right hA hε.le
  have hC := abs_nonneg ((paddedSpaceIndices n K τ q l' : ℝ) - paddedSpaceIndices n K τ q l)
  constructor
  · have : (paddedTimeIndices n K τ q l : ℝ) + 2 < paddedTimeIndices n K τ q l' := by linarith
    exact_mod_cast this.le
  · have : |((paddedSpaceIndices n K τ q l' : ℝ) - paddedSpaceIndices n K τ q l)| <
        (paddedTimeIndices n K τ q l' : ℝ) - paddedTimeIndices n K τ q l := by linarith
    have h3 : ((|paddedSpaceIndices n K τ q l' - paddedSpaceIndices n K τ q l| : ℤ) : ℝ) <
        (((paddedTimeIndices n K τ q l' : ℤ) - paddedTimeIndices n K τ q l : ℤ) : ℝ) := by
      push_cast
      exact this
    exact_mod_cast h3.le

/-! #### Pointwise convergence of the good part -/

/-- The good part of the kernel converges at every point to the continuum kernel. Auxiliary to `lem:mombd`. -/
theorem tendsto_HasNoUnitGap {τ : ℝ} (hτ : 0 < τ) (K : ℕ) (q : Fin K → ℝ × ℝ) :
    Tendsto (fun n => kernelPart n K τ (fun a => IsChronologicalTuple n K a ∧ HasNoUnitGap n K a) q) atTop
      (𝓝 (rhoK K 0 0 τ 0 q / heat τ 0)) := by
  -- On the open simplex, locate the unique lattice cell and apply the local limit.
  by_cases hmono : StrictMono (fun l => (paddedCoordinates K τ q l).1)
  · have hq0 : ∀ j, 0 ≤ (q j).1 := by
      intro j
      have := hmono (show (0 : Fin (K + 2)) < j.castSucc.succ from Fin.succ_pos _)
      simp only [paddedCoordinates_zero, paddedCoordinates_inner] at this
      exact this.le
    have hev : ∀ᶠ n in atTop, ∀ l l' : Fin (K + 2), l < l' →
        paddedTimeIndices n K τ q l + 2 ≤ paddedTimeIndices n K τ q l' ∧
          |paddedSpaceIndices n K τ q l' - paddedSpaceIndices n K τ q l| ≤ (paddedTimeIndices n K τ q l' : ℤ) - paddedTimeIndices n K τ q l := by
      rw [eventually_all]
      intro l
      rw [eventually_all]
      intro l'
      by_cases hll : l < l'
      · exact (eventually_gap hτ hq0 hmono hll).mono (fun n hn _ => hn)
      · exact Eventually.of_forall (fun n h => absurd h hll)
    set V : ℕ → ℝ := fun n =>
      (∏ j : Fin (K + 1), walkProbability (paddedTimeIndices n K τ q j.succ - paddedTimeIndices n K τ q j.castSucc)
        (paddedSpaceIndices n K τ q j.succ - paddedSpaceIndices n K τ q j.castSucc)) / walkProbability (polymerLength n) 0 /
        (2 * Real.sqrt (polymerMesh n τ)) ^ K with hV
    have heq : ∀ᶠ n in atTop,
        V n = kernelPart n K τ (fun a => IsChronologicalTuple n K a ∧ HasNoUnitGap n K a) q := by
      filter_upwards [hev] with n hn
      have hε := mesh_pos (n := n) hτ
      have hs := Real.sqrt_pos.2 hε
      have hmem : ∀ j, (timeIndex n K τ q j, spaceIndex n K τ q j) ∈ polymerIndices n := by
        intro j
        have h1 := hn 0 j.castSucc.succ (Fin.succ_pos _)
        have h2 := hn j.castSucc.succ (Fin.last K).succ
          (Fin.succ_lt_succ_iff.2 (Fin.castSucc_lt_last j))
        have h00 : paddedTimeIndices n K τ q 0 = 0 := rfl
        have h01 : paddedSpaceIndices n K τ q 0 = 0 := rfl
        rw [h00, h01, paddedTimeIndices_inner, paddedSpaceIndices_inner] at h1
        rw [paddedTimeIndices_inner, paddedTimeIndices_last', paddedSpaceIndices_inner, paddedSpaceIndices_last'] at h2
        have hpar := (paddedTimeIndices_bounds hτ hq0 n j.castSucc.succ).2.2.2
        rw [paddedTimeIndices_inner, paddedSpaceIndices_inner] at hpar
        have hi1 : 1 ≤ timeIndex n K τ q j := by unfold timeIndex; omega
        simp only [polymerIndices, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
          Finset.mem_filter]
        rw [abs_le] at h1 h2
        refine ⟨timeIndex n K τ q j, ⟨hi1, by omega⟩, spaceIndex n K τ q j, ⟨?_, hpar⟩, rfl⟩
        rcases min_choice (timeIndex n K τ q j) (polymerLength n - timeIndex n K τ q j) with hm | hm <;>
          rw [hm] <;> omega
      set a : Fin K → ↥(polymerIndices n) :=
        fun j => ⟨(timeIndex n K τ q j, spaceIndex n K τ q j), hmem j⟩ with ha
      have htimes : paddedTimes n K a = paddedTimeIndices n K τ q := rfl
      have hgood : HasNoUnitGap n K a := fun j => by
        rw [htimes]
        exact (hn _ _ Fin.castSucc_lt_succ).1
      have hcell : q ∈ productCell n K τ a := by
        intro j _
        have ht := floor_time (hq0 j) hε
        have hx := floor_space (x := (q j).2) hs (timeIndex n K τ q j)
        exact ⟨⟨ht.1, ht.2⟩, hx.1, hx.2.1⟩
      rw [kernelPart_eval hτ _ hcell, ite_eq_left ⟨HasNoUnitGap_IsChronologicalTuple hgood, hgood⟩]
      rfl
    -- Normalize each gap factor before taking the product limit.
    have hsplit : ∀ n, V n =
        (∏ j : Fin (K + 1), walkProbability (paddedTimeIndices n K τ q j.succ - paddedTimeIndices n K τ q j.castSucc)
          (paddedSpaceIndices n K τ q j.succ - paddedSpaceIndices n K τ q j.castSucc) / (2 * Real.sqrt (polymerMesh n τ))) /
        (walkProbability (polymerLength n) 0 / (2 * Real.sqrt (polymerMesh n τ))) := by
      intro n
      have hs := Real.sqrt_pos.2 (mesh_pos (n := n) hτ)
      have hD := walkProbability_zero_pos (even_polymerLength n)
      rw [hV, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      field_simp
      ring
    refine Tendsto.congr' heq ?_
    refine Tendsto.congr (fun n => (hsplit n).symm) ?_
    rw [rhoK_eq]
    refine Tendsto.div ?_ ?_ (HeatKernel.heat_pos hτ 0).ne'
    · refine tendsto_finsetProd _ (fun j _ => ?_)
      have hr : 0 < (paddedCoordinates K τ q j.succ).1 - (paddedCoordinates K τ q j.castSucc).1 :=
        sub_pos.2 (hmono Fin.castSucc_lt_succ)
      have hle : ∀ᶠ n in atTop, paddedTimeIndices n K τ q j.castSucc ≤ paddedTimeIndices n K τ q j.succ :=
        hev.mono (fun n hn => by
          have := (hn j.castSucc j.succ Fin.castSucc_lt_succ).1
          omega)
      refine tendsto_wp (fun n => polymerMesh n τ) _ _ _ _ (mesh_tendsto τ) ?_ hr ?_ ?_
      · filter_upwards [hle] with n hn
        have h1 := (paddedTimeIndices_bounds hτ hq0 n j.succ).2.2.2
        have h2 := (paddedTimeIndices_bounds hτ hq0 n j.castSucc).2.2.2
        rw [Nat.cast_sub hn]
        have : ((paddedTimeIndices n K τ q j.succ : ℤ) - paddedTimeIndices n K τ q j.castSucc) +
            (paddedSpaceIndices n K τ q j.succ - paddedSpaceIndices n K τ q j.castSucc) =
            ((paddedTimeIndices n K τ q j.succ : ℤ) + paddedSpaceIndices n K τ q j.succ) -
              ((paddedTimeIndices n K τ q j.castSucc : ℤ) + paddedSpaceIndices n K τ q j.castSucc) := by ring
        rw [this]
        exact h1.sub h2
      · have h := (paddedTimeIndices_tendsto hτ hq0 j.succ).1.sub (paddedTimeIndices_tendsto hτ hq0 j.castSucc).1
        refine h.congr' (hle.mono (fun n hn => ?_))
        simp only [Nat.cast_sub hn]
        ring
      · have h := (paddedTimeIndices_tendsto hτ hq0 j.succ).2.sub (paddedTimeIndices_tendsto hτ hq0 j.castSucc).2
        refine h.congr (fun n => ?_)
        push_cast
        ring
    · refine tendsto_wp (fun n => polymerMesh n τ) (fun n => polymerLength n) (fun _ => 0) τ 0
        (mesh_tendsto τ) (Eventually.of_forall (fun n => ?_)) hτ ?_ ?_
      · obtain ⟨r, hr⟩ := even_polymerLength n
        refine ⟨(r : ℤ), ?_⟩
        simp only [hr]
        push_cast
        ring
      · simp only [length_mul_mesh]
        exact tendsto_const_nhds
      · simp only [Int.cast_zero, zero_mul]
        exact tendsto_const_nhds
  · -- Outside the open simplex, a nonpositive heat gap forces both kernels to vanish.
    have hf : rhoK K 0 0 τ 0 q = 0 := by
      rw [Fin.strictMono_iff_lt_succ] at hmono
      simp only [not_forall, not_lt] at hmono
      obtain ⟨j, hj⟩ := hmono
      rw [rhoK_eq]
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      unfold heat
      rw [Set.indicator_of_notMem (show _ ∉ Set.Ioi (0 : ℝ) by
        simp only [Set.mem_Ioi, not_lt]; linarith), mul_zero]
    have hK : ∀ n, kernelPart n K τ (fun a => IsChronologicalTuple n K a ∧ HasNoUnitGap n K a) q = 0 := by
      intro n
      apply kernelPart_eval_zero
      rintro a ⟨-, hgood⟩ hq
      apply hmono
      rw [Fin.strictMono_iff_lt_succ]
      intro j
      have b1 := productCell_bounds hτ hq j.succ
      have b2 := productCell_bounds hτ hq j.castSucc
      have hg : (paddedTimes n K a j.castSucc : ℝ) + 2 ≤ paddedTimes n K a j.succ := by
        exact_mod_cast hgood j
      have hε := mesh_pos (n := n) hτ
      nlinarith
    simp only [hK, hf, zero_div]
    exact tendsto_const_nhds

/-! #### Norms and the uniform bound -/

end GreensCDRP.PolymerKernelLimit

end
