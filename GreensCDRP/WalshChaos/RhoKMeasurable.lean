module

public import GreensCDRP.Frozen.Assumptions.RhoK
public import GreensCDRP.Analysis.HeatMeasurable

/-! # Measurability of the chaos kernels in `eq:SHEchaos` -/

@[expose] public section

namespace GreensCDRP

/-- The kernel `ρ_k` in `eq:SHEchaos` is measurable, including at order zero. -/
theorem measurable_rhoK (k : ℕ) (s y t x : ℝ) :
    Measurable (rhoK k s y t x) := by
  -- Each padded coordinate is either an endpoint or a coordinate projection.
  have hq : ∀ j : Fin (k + 2), Measurable (fun p : Fin k → ℝ × ℝ =>
      (Fin.cons (α := fun _ => ℝ × ℝ) (s, y) (Fin.snoc (α := fun _ => ℝ × ℝ) p (t, x))) j) := by
    intro j
    induction j using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using
        (measurable_const : Measurable (fun _ : Fin k → ℝ × ℝ => (s, y)))
    | succ j =>
      simp only [Fin.cons_succ]
      induction j using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using
          (measurable_const : Measurable (fun _ : Fin k → ℝ × ℝ => (t, x)))
      | cast j => simpa only [Fin.snoc_castSucc] using measurable_pi_apply j
  -- Take heat kernels of successive differences, then their finite product.
  delta rhoK
  apply Finset.measurable_prod
  intro i _
  exact measurable_heat.comp (f := fun p : Fin k → ℝ × ℝ =>
    (((Fin.cons (α := fun _ => ℝ × ℝ) (s, y)
        (Fin.snoc (α := fun _ => ℝ × ℝ) p (t, x))) i.succ).1 -
      ((Fin.cons (α := fun _ => ℝ × ℝ) (s, y)
        (Fin.snoc (α := fun _ => ℝ × ℝ) p (t, x))) i.castSucc).1,
    ((Fin.cons (α := fun _ => ℝ × ℝ) (s, y)
        (Fin.snoc (α := fun _ => ℝ × ℝ) p (t, x))) i.succ).2 -
      ((Fin.cons (α := fun _ => ℝ × ℝ) (s, y)
        (Fin.snoc (α := fun _ => ℝ × ℝ) p (t, x))) i.castSucc).2))
    (((hq i.succ).fst.sub (hq i.castSucc).fst).prodMk
    ((hq i.succ).snd.sub (hq i.castSucc).snd))

end GreensCDRP

end
