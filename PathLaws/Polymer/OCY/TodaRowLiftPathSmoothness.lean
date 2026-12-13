module

public import PathLaws.Polymer.OCY.TodaRowLiftPath

@[expose] public section

/-! # Smoothness of finite-start Toda row paths -/

open Set
open scoped NNReal Topology

namespace PathLaws.Polymer.OCY

private noncomputable def rowPack (m : ℕ) (t : ℝ≥0) :
    (Fin m → C(Iic t, ℝ)) →L[ℝ] C(Iic t, Fin m → ℝ) where
  toFun f := ⟨fun u i => f i u, continuous_pi fun i => (f i).continuous⟩
  map_add' f g := by ext u i; rfl
  map_smul' c f := by ext u i; rfl
  cont := by
    -- Joint evaluation is continuous for the finite family of paths.
    apply ContinuousMap.continuous_of_continuous_uncurry
    apply continuous_pi
    intro i
    exact continuous_eval.comp (((continuous_apply i).comp continuous_fst).prodMk continuous_snd)

private noncomputable def lowerCoord (m : ℕ) (t : ℝ≥0) (i : Fin m) :
    C(Iic t, EuclideanSpace ℝ (Fin m)) →L[ℝ] C(Iic t, ℝ) :=
  ContinuousLinearMap.compLeftContinuous ℝ (Iic t)
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => ℝ) i)

/-- The finite-start Toda row path `rowLift` is jointly smooth in its initial
state and both drivers, by `contDiff_rowCoordinates`. -/
theorem contDiff_rowLift (m : ℕ) (t : ℝ≥0) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun z : (Fin (m + 1) → ℝ) ×
      C(Iic t, EuclideanSpace ℝ (Fin m)) × C(Iic t, ℝ) =>
        rowLift m t z.1 z.2.1 z.2.2) := by
  -- Projection of the lower row is a continuous linear operation.
  have hp : ContDiff ℝ n (fun p : C(Iic t, EuclideanSpace ℝ (Fin m)) =>
      rowLower m t p) := by
    apply contDiff_pi.mpr
    intro i
    exact (lowerCoord m t i).contDiff
  -- Center each driver at zero, and add the constant initial coordinate.
  have hd : ContDiff ℝ n (fun z : (Fin (m + 1) → ℝ) ×
      C(Iic t, EuclideanSpace ℝ (Fin m)) × C(Iic t, ℝ) =>
        rowDrive m t z.1 z.2.1 z.2.2) := by
    apply contDiff_pi.mpr
    intro j
    have hx : ContDiff ℝ n (fun z : (Fin (m + 1) → ℝ) ×
        C(Iic t, EuclideanSpace ℝ (Fin m)) × C(Iic t, ℝ) =>
          ContinuousMap.const (Iic t) (z.1 j)) :=
      (ContinuousLinearMap.const ℝ (Iic t)).contDiff.comp
      ((contDiff_apply ℝ ℝ j).comp contDiff_fst)
    cases j using Fin.lastCases with
    | last =>
      simp only [rowDrive, Fin.snoc_last]
      exact hx.add (contDiff_snd.snd.sub
        ((((ContinuousLinearMap.const ℝ (Iic t) : ℝ →L[ℝ] C(Iic t, ℝ))).comp
          (ContinuousMap.evalCLM ℝ (⟨0, t.2⟩ : Iic t))).contDiff.comp contDiff_snd.snd))
    | cast i =>
      simp only [rowDrive, Fin.snoc_castSucc]
      exact hx.add (((lowerCoord m t i).contDiff.comp contDiff_snd.fst).sub
        ((((ContinuousLinearMap.const ℝ (Iic t) : ℝ →L[ℝ] C(Iic t, ℝ))).comp
          ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => ℝ) i).comp
            (ContinuousMap.evalCLM ℝ (⟨0, t.2⟩ : Iic t)))).contDiff.comp contDiff_snd.fst))
  -- Apply the descending smooth recursion and pack its scalar coordinates.
  have h := (contDiff_rowCoordinates m t n).comp
    (hd.prodMk (hp.comp contDiff_snd.fst))
  exact (rowPack (m + 1) t).contDiff.comp h

end PathLaws.Polymer.OCY
