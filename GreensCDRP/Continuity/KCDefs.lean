module

public import GreensCDRP.Frozen.Assumptions.KolmogorovChentsovDyadicSet
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Implementation definitions for the Kolmogorov–Chentsov providers (gap G2)

Unfrozen implementation definitions used by the helper items of the Run 028 G2 blueprint
(`runs/028/kc/blueprint-r2.md`). They are not source-facing and appear in no frozen statement.
All are exposed, so importing modules can unfold them, and each comes with unfolding lemmas.

Notation: `d = m + 2`; coordinate `Fin.last (m + 1)` is the last coordinate `r^d` of
`kolmogorovChentsovIndexSet`, `Fin.castSucc (Fin.last m)` is `r^{d-1}`, and `Fin.castAdd 2 j` (`j : Fin m`) are
the cube coordinates.
-/

@[expose] public section

noncomputable section

namespace GreensCDRP

open scoped ENNReal

/-! ### Definitions -/

/-- The grid point with integer coordinates `k` at per-coordinate dyadic levels `l`:
its `i`-th coordinate is `k i / 2 ^ l i`. -/
def kcPt (m : ℕ) (l k : Fin (m + 2) → ℕ) : Fin (m + 2) → ℝ :=
  fun i => (k i : ℝ) / 2 ^ l i

/-- The integer box `∏ i, {0, …, 2 ^ l i}`: the integer coordinates of all grid points at
levels `l` in `[0, 1]^{m+2}`. -/
def kcBox (m : ℕ) (l : Fin (m + 2) → ℕ) : Finset (Fin (m + 2) → ℕ) :=
  Fintype.piFinset fun i => Finset.range (2 ^ l i + 1)

/-- The edge-start box in direction `i`: integer vectors `k` with `k i < 2 ^ l i` and
`k j ≤ 2 ^ l j` for every `j`, i.e. the possible lower endpoints of an axis edge in direction `i`. -/
def kcEdgeBox (m : ℕ) (l : Fin (m + 2) → ℕ) (i : Fin (m + 2)) : Finset (Fin (m + 2) → ℕ) :=
  Fintype.piFinset fun j => Finset.range (if j = i then 2 ^ l j else 2 ^ l j + 1)

/-- The extension of a process `X` indexed by the dyadic set `D_δ` to all of `ℝ^{m+2}`:
it equals `X x` at points `x` of `D_δ` and `X x₀` elsewhere. -/
def kcExtend {m : ℕ} {δ : ℝ} {Ω S : Type*} (X : ↥(kolmogorovChentsovDyadicSet m δ) → Ω → S)
    (x₀ : ↥(kolmogorovChentsovDyadicSet m δ)) (x : Fin (m + 2) → ℝ) : Ω → S := by
  classical
  exact if h : x ∈ kolmogorovChentsovDyadicSet m δ then X ⟨x, h⟩ else X x₀

/-- Integer coordinates of the dyadic rounding of `x` at levels `l`: round the last coordinate
up (`⌈x i · 2 ^ l i⌉₊`) and every other coordinate down (`⌊x i · 2 ^ l i⌋₊`). This choice keeps
the rounding of a point of `kolmogorovChentsovIndexSet` inside `kolmogorovChentsovIndexSet`. -/
def kcRoundIdx (m : ℕ) (l : Fin (m + 2) → ℕ) (x : Fin (m + 2) → ℝ) : Fin (m + 2) → ℕ :=
  fun i => if i = Fin.last (m + 1) then ⌈x i * 2 ^ l i⌉₊ else ⌊x i * 2 ^ l i⌋₊

/-- The dyadic rounding of `x` at levels `l`: the grid point `kcPt m l (kcRoundIdx m l x)`. -/
def kcRound (m : ℕ) (l : Fin (m + 2) → ℕ) (x : Fin (m + 2) → ℝ) : Fin (m + 2) → ℝ :=
  kcPt m l (kcRoundIdx m l x)

/-- The link supremum at stage `n` for the level schedule `L`: the largest increment
`edist (f u) (f (kcRound m (L n) u))` over grid points `u` of stage `n + 1` in `kolmogorovChentsovIndexSet m δ`. -/
def kcLinkSup (m : ℕ) (δ : ℝ) (L : ℕ → Fin (m + 2) → ℕ) {E : Type*} [EDist E]
    (f : (Fin (m + 2) → ℝ) → E) (n : ℕ) : ℝ≥0∞ :=
  ⨆ k ∈ kcBox m (L (n + 1)), ⨆ (_ : kcPt m (L (n + 1)) k ∈ kolmogorovChentsovIndexSet m δ),
    edist (f (kcPt m (L (n + 1)) k)) (f (kcRound m (L n) (kcPt m (L (n + 1)) k)))

/-- The edge supremum in direction `i` at levels `l`: the largest increment of `f` along an axis
edge `(kcPt m l k, kcPt m l (k + e_i))` with both endpoints in `kolmogorovChentsovIndexSet m δ`. -/
def kcEdgeSup (m : ℕ) (δ : ℝ) (l : Fin (m + 2) → ℕ) {E : Type*} [EDist E]
    (f : (Fin (m + 2) → ℝ) → E) (i : Fin (m + 2)) : ℝ≥0∞ :=
  ⨆ k ∈ kcEdgeBox m l i,
    ⨆ (_ : kcPt m l k ∈ kolmogorovChentsovIndexSet m δ ∧
        kcPt m l (Function.update k i (k i + 1)) ∈ kolmogorovChentsovIndexSet m δ),
      edist (f (kcPt m l k)) (f (kcPt m l (Function.update k i (k i + 1))))

/-- The anisotropic level schedule: at stage `n`, coordinate `i` is refined to dyadic level
`⌈n T / τ i⌉₊` with `T = ∑ j, τ j`. -/
def kcAnisoLevel (m : ℕ) (τ : Fin (m + 2) → ℝ) (n : ℕ) (i : Fin (m + 2)) : ℕ :=
  ⌈(n : ℝ) * (∑ j, τ j) / τ i⌉₊

/-! ### Unfolding lemmas -/

theorem kcPt_apply (m : ℕ) (l k : Fin (m + 2) → ℕ) (i : Fin (m + 2)) :
    kcPt m l k i = (k i : ℝ) / 2 ^ l i := rfl

theorem mem_kcBox {m : ℕ} {l k : Fin (m + 2) → ℕ} : k ∈ kcBox m l ↔ ∀ i, k i ≤ 2 ^ l i := by
  simp [kcBox, Fintype.mem_piFinset]

theorem mem_kcEdgeBox {m : ℕ} {l k : Fin (m + 2) → ℕ} {i : Fin (m + 2)} :
    k ∈ kcEdgeBox m l i ↔ k i < 2 ^ l i ∧ ∀ j, k j ≤ 2 ^ l j := by
  simp only [kcEdgeBox, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · intro h
    refine ⟨by simpa using h i, fun j => ?_⟩
    have hj := h j
    split_ifs at hj <;> omega
  · rintro ⟨hi, h⟩ j
    split_ifs with hj
    · subst hj
      exact hi
    · exact Nat.lt_succ_of_le (h j)

theorem card_kcBox (m : ℕ) (l : Fin (m + 2) → ℕ) :
    (kcBox m l).card = ∏ i, (2 ^ l i + 1) := by
  simp [kcBox, Fintype.card_piFinset]

theorem card_kcEdgeBox (m : ℕ) (l : Fin (m + 2) → ℕ) (i : Fin (m + 2)) :
    (kcEdgeBox m l i).card = ∏ j, (if j = i then 2 ^ l j else 2 ^ l j + 1) := by
  simp [kcEdgeBox, Fintype.card_piFinset]

theorem kcExtend_of_mem {m : ℕ} {δ : ℝ} {Ω S : Type*} (X : ↥(kolmogorovChentsovDyadicSet m δ) → Ω → S)
    (x₀ : ↥(kolmogorovChentsovDyadicSet m δ)) {x : Fin (m + 2) → ℝ} (hx : x ∈ kolmogorovChentsovDyadicSet m δ) :
    kcExtend X x₀ x = X ⟨x, hx⟩ := by
  simp [kcExtend, hx]

theorem kcExtend_of_not_mem {m : ℕ} {δ : ℝ} {Ω S : Type*} (X : ↥(kolmogorovChentsovDyadicSet m δ) → Ω → S)
    (x₀ : ↥(kolmogorovChentsovDyadicSet m δ)) {x : Fin (m + 2) → ℝ} (hx : x ∉ kolmogorovChentsovDyadicSet m δ) :
    kcExtend X x₀ x = X x₀ := by
  simp [kcExtend, hx]

theorem kcRoundIdx_last (m : ℕ) (l : Fin (m + 2) → ℕ) (x : Fin (m + 2) → ℝ) :
    kcRoundIdx m l x (Fin.last (m + 1)) =
      ⌈x (Fin.last (m + 1)) * 2 ^ l (Fin.last (m + 1))⌉₊ := by
  simp [kcRoundIdx]

theorem kcRoundIdx_of_ne_last (m : ℕ) (l : Fin (m + 2) → ℕ) (x : Fin (m + 2) → ℝ)
    {i : Fin (m + 2)} (hi : i ≠ Fin.last (m + 1)) :
    kcRoundIdx m l x i = ⌊x i * 2 ^ l i⌋₊ := by
  simp [kcRoundIdx, hi]

theorem kcRound_eq (m : ℕ) (l : Fin (m + 2) → ℕ) (x : Fin (m + 2) → ℝ) :
    kcRound m l x = kcPt m l (kcRoundIdx m l x) := rfl

theorem kcLinkSup_eq (m : ℕ) (δ : ℝ) (L : ℕ → Fin (m + 2) → ℕ) {E : Type*} [EDist E]
    (f : (Fin (m + 2) → ℝ) → E) (n : ℕ) :
    kcLinkSup m δ L f n =
      ⨆ k ∈ kcBox m (L (n + 1)), ⨆ (_ : kcPt m (L (n + 1)) k ∈ kolmogorovChentsovIndexSet m δ),
        edist (f (kcPt m (L (n + 1)) k)) (f (kcRound m (L n) (kcPt m (L (n + 1)) k))) := rfl

theorem kcEdgeSup_eq (m : ℕ) (δ : ℝ) (l : Fin (m + 2) → ℕ) {E : Type*} [EDist E]
    (f : (Fin (m + 2) → ℝ) → E) (i : Fin (m + 2)) :
    kcEdgeSup m δ l f i =
      ⨆ k ∈ kcEdgeBox m l i,
        ⨆ (_ : kcPt m l k ∈ kolmogorovChentsovIndexSet m δ ∧
            kcPt m l (Function.update k i (k i + 1)) ∈ kolmogorovChentsovIndexSet m δ),
          edist (f (kcPt m l k)) (f (kcPt m l (Function.update k i (k i + 1)))) := rfl

theorem kcAnisoLevel_apply (m : ℕ) (τ : Fin (m + 2) → ℝ) (n : ℕ) (i : Fin (m + 2)) :
    kcAnisoLevel m τ n i = ⌈(n : ℝ) * (∑ j, τ j) / τ i⌉₊ := rfl

/-! ### Coordinates of `Fin (m + 2)` -/

theorem fin_cases_kc {m : ℕ} (i : Fin (m + 2)) :
    (∃ j : Fin m, i = Fin.castAdd 2 j) ∨ i = Fin.castSucc (Fin.last m) ∨
      i = Fin.last (m + 1) := by
  rcases i with ⟨v, hv⟩
  by_cases h1 : v < m
  · exact Or.inl ⟨⟨v, h1⟩, Fin.ext rfl⟩
  · by_cases h2 : v = m
    · exact Or.inr (Or.inl (Fin.ext (by simp [h2])))
    · exact Or.inr (Or.inr (Fin.ext (by simp; omega)))

theorem castAdd_ne_last {m : ℕ} (j : Fin m) :
    (Fin.castAdd 2 j : Fin (m + 2)) ≠ Fin.last (m + 1) := by
  intro h
  have h' := congrArg Fin.val h
  simp at h'
  have := j.isLt
  omega

theorem castAdd_ne_castSucc_last {m : ℕ} (j : Fin m) :
    (Fin.castAdd 2 j : Fin (m + 2)) ≠ Fin.castSucc (Fin.last m) := by
  intro h
  have h' := congrArg Fin.val h
  simp at h'
  have := j.isLt
  omega

theorem castSucc_last_ne_last (m : ℕ) :
    (Fin.castSucc (Fin.last m) : Fin (m + 2)) ≠ Fin.last (m + 1) := by
  intro h
  have h' := congrArg Fin.val h
  simp at h'

/-! ### The dyadic set -/

theorem mem_kcDyadicSet_iff {m : ℕ} {δ : ℝ} {x : Fin (m + 2) → ℝ} :
    x ∈ kolmogorovChentsovDyadicSet m δ ↔ x ∈ kolmogorovChentsovIndexSet m δ ∧
      ∃ n : ℕ, ∃ k : Fin (m + 2) → ℕ, (∀ i, k i ≤ 2 ^ n) ∧ x = kcPt m (fun _ => n) k := by
  have hz : ∀ (n : ℕ) (a : ℝ), a * (2 : ℝ) ^ (-(n : ℤ)) = a / 2 ^ n := by
    intro n a
    rw [zpow_neg, zpow_natCast, div_eq_mul_inv]
  constructor
  · intro hx
    obtain ⟨n, k, hk, hxk, hI⟩ := Set.mem_iUnion.mp hx
    refine ⟨hI, n, k, hk, ?_⟩
    rw [hxk]
    funext i
    exact hz n _
  · rintro ⟨hI, n, k, hk, rfl⟩
    refine Set.mem_iUnion.mpr ⟨n, k, hk, ?_, hI⟩
    funext i
    exact (hz n _).symm

theorem kcDyadicSet_nonempty {m : ℕ} {δ : ℝ} (hδ : δ ∈ Set.Ico (0 : ℝ) 1) :
    (kolmogorovChentsovDyadicSet m δ).Nonempty := by
  refine ⟨kcPt m (fun _ => 0) (fun i => if i = Fin.last (m + 1) then 1 else 0), ?_⟩
  rw [mem_kcDyadicSet_iff]
  refine ⟨?_, 0, _, fun i => by split_ifs <;> simp, rfl⟩
  simp only [kolmogorovChentsovIndexSet, Set.mem_ofPred_eq]
  refine ⟨fun j => ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [kcPt, castAdd_ne_last, hδ.1, hδ.2.le]

end GreensCDRP

end

end
