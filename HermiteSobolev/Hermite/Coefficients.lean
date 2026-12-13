module

public import HermiteSobolev.Frozen.Hermite.PlaneHermite
public import HermiteSobolev.Frozen.Space.L2
public import HermiteSobolev.Frozen.Space.Schwartz
public import HermiteSobolev.Frozen.Space.HermiteWeight
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Group.Measure

/-!
# Hermite coefficients and oscillator eigenvalues

The Hermite coordinates of an L² function are its integrable pairings with the
supplied plane Hermite representatives. The eigenvalues in `eq:HermiteEV` have
squares equal to the weights in `eq:norm1`.
-/

@[expose] public noncomputable section

namespace HermiteSobolev

open MeasureTheory

/-- Product Lebesgue measure is Haar on the plane in `sec:WNsetting`. -/
local instance instIsAddHaarMeasurePlaneVolume : (volume : Measure Plane).IsAddHaarMeasure :=
  inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure

/-- Hermite coordinates are integrable pairings with the same basis representatives
(`eq:HermiteEV`, `eq:norm1`). -/
theorem hermite_repr_eq_integral (b : HilbertBasis (ℕ × ℕ) ℝ L2)
    (hb : ∀ i, (b i : Plane → ℝ) =ᵐ[volume] planeHermite i)
    (v : L2) (i : ℕ × ℕ) :
    Integrable (fun z => v z * planeHermite i z) volume ∧
      b.repr v i = ∫ z, v z * planeHermite i z := by
  -- Identify the pointwise inner product using the supplied representatives.
  have he : (fun z => inner ℝ (b i z) (v z)) =ᵐ[volume]
      (fun z => v z * planeHermite i z) := by
    filter_upwards [hb i] with z hz
    simp only [Real.inner_apply, hz, mul_comm]
  -- The L² pairing supplies both integrability and the coordinate formula.
  exact ⟨(L2.integrable_inner (b i) v).congr he,
    (b.repr_apply_apply v i).trans ((L2.inner_def (b i) v).trans (integral_congr_ae he))⟩

/-- A Schwartz test has the same integrable Hermite coefficients as its L² image
(`eq:HermiteEV`, `eq:norm1`). -/
theorem schwartz_hermite_repr_eq_integral (b : HilbertBasis (ℕ × ℕ) ℝ L2)
    (hb : ∀ i, (b i : Plane → ℝ) =ᵐ[volume] planeHermite i)
    (f : Schwartz) (i : ℕ × ℕ) :
    Integrable (fun z => f z * planeHermite i z) volume ∧
      b.repr (f.toLp 2 volume) i = ∫ z, f z * planeHermite i z := by
  have h := hermite_repr_eq_integral b hb (f.toLp 2 volume) i
  -- Replace only the L² image of this test by its Schwartz representative.
  have he : (fun z => f.toLp 2 volume z * planeHermite i z) =ᵐ[volume]
      (fun z => f z * planeHermite i z) := by
    filter_upwards [f.coeFn_toLp 2 volume] with z hz
    rw [hz]
  exact ⟨h.1.congr he, h.2.trans (integral_congr_ae he)⟩

/-- The plane oscillator eigenvalue at a Hermite index (`eq:HermiteEV`). -/
def oscillatorEigenvalue (i : ℕ × ℕ) : ℝ := 2 * (1 + (i.1 : ℝ) + (i.2 : ℝ))

/-- Plane Hermite oscillator eigenvalues are positive (`eq:HermiteEV`). -/
theorem oscillatorEigenvalue_pos (i : ℕ × ℕ) : 0 < oscillatorEigenvalue i := by
  unfold oscillatorEigenvalue
  positivity

/-- The Sobolev weight is the square of the oscillator eigenvalue (`eq:norm1`). -/
theorem hermiteWeight_eq_oscillatorEigenvalue_sq (i : ℕ × ℕ) :
    hermiteWeight i = oscillatorEigenvalue i ^ 2 := by
  unfold hermiteWeight oscillatorEigenvalue
  ring

/-- The Hermite Sobolev weights are positive (`eq:norm1`). -/
theorem hermiteWeight_pos (i : ℕ × ℕ) : 0 < hermiteWeight i := by
  rw [hermiteWeight_eq_oscillatorEigenvalue_sq]
  exact sq_pos_of_pos (oscillatorEigenvalue_pos i)

/-- Squared Sobolev weights give the fourth-power polynomial in `eq:norm1`. -/
theorem hermiteWeight_sq (i : ℕ × ℕ) :
    hermiteWeight i ^ 2 = 16 * (1 + (i.1 : ℝ) + (i.2 : ℝ)) ^ 4 := by
  unfold hermiteWeight
  ring

end HermiteSobolev
