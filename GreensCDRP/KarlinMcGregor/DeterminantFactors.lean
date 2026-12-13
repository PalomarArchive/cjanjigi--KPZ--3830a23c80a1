module

public import GreensCDRP.Frozen.KMG.KmgForwardDeterminant
public import GreensCDRP.Frozen.KMG.KmgBackwardDeterminant
public import GreensCDRP.Frozen.KMG.GreenDeterminant

@[expose] public section

namespace GreensCDRP

private theorem det_weights {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (a b : Fin n → ℝ) :
    Matrix.det (fun i j => a j * A i j / b i) =
      ((∏ j, a j) / (∏ i, b i)) * Matrix.det A := by
  -- Extract the column weights, then the inverse row weights.
  simp only [div_eq_mul_inv]
  have hentry : (fun i j => a j * A i j * (b i)⁻¹) =
      (fun i j => (b i)⁻¹ * (a j * A i j)) := by
    ext i j
    exact mul_comm _ _
  rw [hentry]
  calc
    _ = (∏ i, (b i)⁻¹) * Matrix.det (fun i j => a j * A i j) :=
      Matrix.det_mul_column (fun i => (b i)⁻¹) (Matrix.of (fun i j => a j * A i j))
    _ = (∏ i, (b i)⁻¹) * ((∏ j, a j) * Matrix.det A) :=
      congrArg _ (Matrix.det_mul_row a A)
    _ = _ := by rw [← Finset.prod_inv_distrib]; ring

/-- Extract the boundary weights in the forward identity of `eq:detid`. -/
theorem kmg_forward_det_factor
    {n : ℕ} (z : NormalizedGreenFunction) (β s r t : ℝ)
    (hsr : s < r) (hrt : r < t) (ζ : ↥icm)
    (hd : HasFinitePositiveForwardBoundaryValues z β s r t hsr hrt ζ)
    (y w : Fin n → ℝ) :
    kmgForwardDeterminant z β s r t hsr hrt ζ hd y w =
      ((∏ j, (terminalSuperposition z β r t (w j) hrt ζ.1).toReal) /
        (∏ i,
          (terminalSuperposition z β s t (y i) (hsr.trans hrt) ζ.1).toReal)) *
        greenDeterminant z β s r hsr y w := by
  -- Apply determinant multilinearity to the displayed forward kernel.
  exact det_weights _ _ _

/-- Extract the boundary weights and transpose the backward matrix in `eq:detid`. -/
theorem kmg_backward_det_factor
    {n : ℕ} (z : NormalizedGreenFunction) (β s r t : ℝ)
    (hsr : s < r) (hrt : r < t) (μ : ↥icm)
    (hd : HasFinitePositiveBackwardBoundaryValues z β s r t hsr hrt μ)
    (x w : Fin n → ℝ) :
    kmgBackwardDeterminant z β s r t hsr hrt μ hd x w =
      ((∏ j, (superposition z β s r (w j) hsr μ.1).toReal) /
        (∏ i, (superposition z β s t (x i) (hsr.trans hrt) μ.1).toReal)) *
        greenDeterminant z β r t hrt w x := by
  -- Put the column weight first and extract both boundary factors.
  unfold kmgBackwardDeterminant kmgBackwardKernel
  simp only [mul_comm (greenFunction z β r _ t _ hrt)]
  have hscale := det_weights
    (Matrix.of (fun i j : Fin n => greenFunction z β r (w j) t (x i) hrt))
    (fun j => (superposition z β s r (w j) hsr μ.1).toReal)
    (fun i => (superposition z β s t (x i) (hsr.trans hrt) μ.1).toReal)
  refine hscale.trans ?_
  -- The remaining matrix is the transpose of the Green determinant matrix.
  exact congrArg _ (Matrix.det_transpose
    (Matrix.of (fun i j : Fin n => greenFunction z β r (w i) t (x j) hrt)))

end GreensCDRP

end
