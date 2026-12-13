module

public import RandomWalk.Basic
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The discrete polymer objects of the positivity route

The finite Gaussian polymer model used to prove strict positivity and negative moments of the
chaos series (Moreno-Flores's route, cited at `prop:IC`, line 373 of arXiv:2208.11255v3). Fix
`n` and put `N = 2(n+1)`. The polymer paths are the simple random walk bridges of length `N`
(`RandomWalk.walkBridges N`), averaged uniformly. Space-time is cut into cells of time width
`ε = τ / N` and space width `2√ε`, one for each site a bridge can visit. A white noise is read
on the normalized cell indicators, and the partition functions and the discrete chronological
kernels are built from those readings.

The mesh, cells and kernels are meant for `τ > 0`; for `τ ≤ 0` every cell is empty. These
definitions appear in no frozen statement. All are exposed, so importing modules can unfold
them.

Origin: Run 063 (objects), Run 084 (proposal), Run 087 (semantics review and the author's
decisions).
-/

@[expose] public section

noncomputable section

open MeasureTheory RandomWalk
open scoped BigOperators ENNReal

namespace GreensCDRP

/-- The bridge length `N = 2(n+1)`. -/
def polymerLength (n : ℕ) : ℕ := 2 * (n + 1)

/-- The sites `(i, z)` with `1 ≤ i ≤ N`, `|z| ≤ min(i, N - i)` and `z ≡ i (mod 2)`: exactly
the sites a bridge of length `N` visits at times `1, …, N`. The only site at time `N` is the
endpoint `(N, 0)`. -/
def polymerIndices (n : ℕ) : Finset (ℕ × ℤ) :=
  (Finset.Icc 1 (polymerLength n)).biUnion (fun i =>
    ((Finset.Icc (-((min i (polymerLength n - i) : ℕ) : ℤ))
      ((min i (polymerLength n - i) : ℕ) : ℤ)).filter
        (fun z => Even ((i : ℤ) + z))).image (fun z => (i, z)))

/-- The mesh `ε = τ / N`. -/
def polymerMesh (n : ℕ) (τ : ℝ) : ℝ := τ / (polymerLength n : ℝ)

/-- The cell of the site `(i, z)`: the rectangle `[(i-1)ε, iε) × [(z-1)√ε, (z+1)√ε)`, time
first. For `τ > 0`, the cells of distinct sites in `polymerIndices n` are disjoint. -/
def polymerCell (n : ℕ) (τ : ℝ) (j : ℕ × ℤ) : Set (ℝ × ℝ) :=
  Set.Ico (((j.1 : ℝ) - 1) * polymerMesh n τ) ((j.1 : ℝ) * polymerMesh n τ) ×ˢ
    Set.Ico (((j.2 : ℝ) - 1) * Real.sqrt (polymerMesh n τ))
      (((j.2 : ℝ) + 1) * Real.sqrt (polymerMesh n τ))

/-- The area of each cell, `v = 2 ε^{3/2}` (for `τ > 0`). -/
def polymerCellVolume (n : ℕ) (τ : ℝ) : ℝ :=
  2 * (polymerMesh n τ) ^ (3 / 2 : ℝ)

/-- The coupling `λ = β ε^{1/4} / √2`. It is chosen so that `λ / √v = β / (2√ε)`. -/
def polymerCoupling (n : ℕ) (τ β : ℝ) : ℝ :=
  β * (polymerMesh n τ) ^ (1 / 4 : ℝ) / Real.sqrt 2

/-- Every cell is a measurable set. -/
theorem measurableSet_polymerCell (n : ℕ) (τ : ℝ) (j : ℕ × ℤ) :
    MeasurableSet (polymerCell n τ j) :=
  measurableSet_Ico.prod measurableSet_Ico

/-- Every cell has finite area. -/
theorem volume_polymerCell_ne_top (n : ℕ) (τ : ℝ) (j : ℕ × ℤ) :
    volume (polymerCell n τ j) ≠ ∞ := by
  rw [polymerCell, Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_ne_top (by simp [Real.volume_Ico]) (by simp [Real.volume_Ico])

/-- The normalized cell indicator `f_j = 1_{C_j} / √v` as an element of `L²(ℝ²)`. A white noise
is read on these classes. -/
def polymerCellLp (n : ℕ) (τ : ℝ) (j : ℕ × ℤ) : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) :=
  (Real.sqrt (polymerCellVolume n τ))⁻¹ •
    indicatorConstLp 2 (measurableSet_polymerCell n τ j) (volume_polymerCell_ne_top n τ j)
      (1 : ℝ)

/-- The interior overlap `L*(e, f)` of two bridges: the number of times `1 ≤ i ≤ N - 1` at
which they are at the same place. -/
def polymerInteriorOverlap (n : ℕ) (e f : Fin (polymerLength n) → Bool) : ℕ :=
  ((Finset.Icc 1 (polymerLength n - 1)).filter
    (fun i => walkPosition e i = walkPosition f i)).card

/-- The overlap `L(e, f) = L*(e, f) + 1`; the `+1` counts the common endpoint `(N, 0)`. -/
def polymerOverlap (n : ℕ) (e f : Fin (polymerLength n) → Bool) : ℕ :=
  polymerInteriorOverlap n e f + 1

/-- The weight of a bridge in the environment `g`,
`w_e(g) = exp(λ ∑_{i=1}^{N} g(i, S_e(i)) - N λ² / 2)`. -/
def polymerExponentialWeight (n : ℕ) (l : ℝ) (g : (ℕ × ℤ) → ℝ)
    (e : Fin (polymerLength n) → Bool) : ℝ :=
  Real.exp (l * (∑ i ∈ Finset.Icc 1 (polymerLength n), g (i, walkPosition e i)) -
    (polymerLength n : ℝ) * l ^ 2 / 2)

/-- The partition function `R(g)`: the average of `w_e(g)` over the bridges of length `N`. -/
def polymerPartition (n : ℕ) (l : ℝ) (g : (ℕ × ℤ) → ℝ) : ℝ :=
  𝔼 e ∈ walkBridges (polymerLength n), polymerExponentialWeight n l g e

/-- The interior partition function `R*(g)`: the average over bridges of
`exp(λ ∑_{i=1}^{N-1} g(i, S_e(i)) - (N - 1) λ² / 2)`, that is `R` without the endpoint. -/
def polymerInteriorPartition (n : ℕ) (l : ℝ) (g : (ℕ × ℤ) → ℝ) : ℝ :=
  𝔼 e ∈ walkBridges (polymerLength n), Real.exp (l * (∑ i ∈ Finset.Icc 1 (polymerLength n - 1),
    g (i, walkPosition e i)) - ((polymerLength n : ℝ) - 1) * l ^ 2 / 2)

/-- The linear partition function `Q(g)`: the average over bridges of
`∏_{i=1}^{N-1} (1 + λ g(i, S_e(i)))`. It can be negative. -/
def polymerLinearPartition (n : ℕ) (l : ℝ) (g : (ℕ × ℤ) → ℝ) : ℝ :=
  𝔼 e ∈ walkBridges (polymerLength n), ∏ i ∈ Finset.Icc 1 (polymerLength n - 1),
    (1 + l * g (i, walkPosition e i))

/-- The overlap partition function `H(g)`: the average over pairs of bridges of
`L(e, f) w_e(g) w_f(g)`. -/
def polymerOverlapPartition (n : ℕ) (l : ℝ) (g : (ℕ × ℤ) → ℝ) : ℝ :=
  𝔼 e ∈ walkBridges (polymerLength n), 𝔼 f ∈ walkBridges (polymerLength n),
    (polymerOverlap n e f : ℝ) * polymerExponentialWeight n l g e *
      polymerExponentialWeight n l g f

open Classical in
/-- The discrete chronological kernel of order `k`. It is `1` for `k = 0`. For `k ≥ 1` it is
the sum, over sites `(i_1, z_1), …, (i_k, z_k)` of `polymerIndices n` with
`i_1 < ⋯ < i_k < N`, of the probability that a uniform bridge of length `N` visits them all
(`walkVisitProbability`) divided by `(2√ε)^k`, times the indicator of the product of their
cells. It vanishes off those products, in particular when two points share a time slab, and
for `k ≥ N`. -/
def polymerKernel (n k : ℕ) (τ : ℝ) : (Fin k → ℝ × ℝ) → ℝ :=
  if k = 0 then fun _ => 1 else fun q =>
    ∑ a : Fin k → ↥(polymerIndices n),
      if (∀ j, (a j).val.1 < polymerLength n) ∧ StrictMono (fun j => (a j).val.1) then
        walkVisitProbability (polymerLength n) k (fun j => (a j).val.1) (fun j => (a j).val.2) /
          (2 * Real.sqrt (polymerMesh n τ)) ^ k *
            ∏ j : Fin k, (polymerCell n τ (a j).val).indicator (fun _ => (1 : ℝ)) (q j)
      else 0

end GreensCDRP

end

end
