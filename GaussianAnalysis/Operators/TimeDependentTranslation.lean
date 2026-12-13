module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Prod

/-! # Deterministic parameter-dependent spatial translations; [BI-4.3]. -/

@[expose] public section

noncomputable section
open MeasureTheory Filter

namespace GaussianAnalysis

variable {S G : Type*} [MeasurableSpace S] [AddCommGroup G] [MeasurableSpace G]
  [MeasurableAdd₂ G] [MeasurableNeg G]


/-- A measurable spatial shift depending on an untouched parameter preserves
product measure. Apply with time as the parameter in [BI-4.3]. -/
theorem measurePreserving_timeDependentTranslation (μ : Measure S) [SigmaFinite μ]
    (ν : Measure G) [SigmaFinite ν] [ν.IsAddRightInvariant] (a : S → G) (ha : Measurable a) :
    MeasurePreserving (fun q : S × G => (q.1, q.2 - a q.1))
      (μ.prod ν) (μ.prod ν) := by
  -- Fubini reduces the assertion to invariance of each spatial section.
  exact (MeasurePreserving.id μ).skew_product
    (measurable_snd.sub (ha.comp measurable_fst))
    (Eventually.of_forall fun s => (measurePreserving_sub_right ν (a s)).map_eq)

/-- Pullback by a deterministic time-dependent spatial shift is an L² linear
isometry; [BI-4.3]. The parameter space needs no topology. -/
def timeDependentL2Translation (μ : Measure S) [SigmaFinite μ]
    (ν : Measure G) [SigmaFinite ν] [ν.IsAddRightInvariant] (a : S → G) (ha : Measurable a) :
    Lp ℝ 2 (μ.prod ν) →ₗᵢ[ℝ]
      Lp ℝ 2 (μ.prod ν) :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_timeDependentTranslation μ ν a ha)

/-- The time-dependent isometry has the literal shifted representative;
[BI-4.3]. -/
theorem timeDependentL2Translation_coe (μ : Measure S) [SigmaFinite μ]
    (ν : Measure G) [SigmaFinite ν] [ν.IsAddRightInvariant] (a : S → G) (ha : Measurable a)
    (f : Lp ℝ 2 (μ.prod ν)) :
    (timeDependentL2Translation μ ν a ha f : S × G → ℝ) =ᵐ[μ.prod ν]
      fun q => f (q.1, q.2 - a q.1) :=
  Lp.coeFn_compMeasurePreserving f _

/-- Composing time-dependent spatial shifts adds them, on the same vector;
[BI-4.3]. In particular the negative shift is an inverse. -/
theorem timeDependentL2Translation_add (μ : Measure S) [SigmaFinite μ]
    (ν : Measure G) [SigmaFinite ν] [ν.IsAddRightInvariant] (a b : S → G)
    (ha : Measurable a) (hb : Measurable b)
    (f : Lp ℝ 2 (μ.prod ν)) :
    timeDependentL2Translation μ ν a ha (timeDependentL2Translation μ ν b hb f) =
      timeDependentL2Translation μ ν (a + b) (ha.add hb) f := by
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ f) = _
  rw [← Lp.compMeasurePreserving_comp_apply]
  have heq : ((fun q : S × G => (q.1, q.2 - b q.1)) ∘
      (fun q : S × G => (q.1, q.2 - a q.1))) =
      (fun q : S × G => (q.1, q.2 - (a + b) q.1)) := by
    funext q
    change (q.1, (q.2 - a q.1) - b q.1) = (q.1, q.2 - (a q.1 + b q.1))
    congr 1
    abel
  simp only [heq]
  rfl

/-- The zero time-dependent shift is the identity on the same L² vector;
[BI-4.3]. -/
theorem timeDependentL2Translation_zero (μ : Measure S) [SigmaFinite μ]
    (ν : Measure G) [SigmaFinite ν] [ν.IsAddRightInvariant]
    (f : Lp ℝ 2 (μ.prod ν)) :
    timeDependentL2Translation μ ν (fun _ => 0) measurable_const f = f := by
  change Lp.compMeasurePreserving (fun q : S × G => (q.1, q.2 - 0)) _ f = f
  have heq : (fun q : S × G => (q.1, q.2 - 0)) = id := by
    funext q
    simp only [sub_zero, Prod.eta, id_eq]
  simp only [heq]
  exact Lp.compMeasurePreserving_id_apply f

/-- Negating the deterministic shift supplies its inverse on every L² vector;
[BI-4.3]. -/
theorem timeDependentL2Translation_neg (μ : Measure S) [SigmaFinite μ]
    (ν : Measure G) [SigmaFinite ν] [ν.IsAddRightInvariant] (a : S → G)
    (ha : Measurable a) (f : Lp ℝ 2 (μ.prod ν)) :
    timeDependentL2Translation μ ν (-a) ha.neg
      (timeDependentL2Translation μ ν a ha f) = f := by
  rw [timeDependentL2Translation_add]
  simp only [neg_add_cancel]
  change timeDependentL2Translation μ ν (fun _ => 0) measurable_const f = f
  exact timeDependentL2Translation_zero μ ν f

end GaussianAnalysis

end
