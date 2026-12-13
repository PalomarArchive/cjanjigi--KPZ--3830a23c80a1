module

public import GreensCDRP.Frozen.Assumptions.CKPZTopology
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Homeomorph.Defs

/-!
# Exponential and logarithm coordinates for CKPZ

The bijection preceding `cor:KPZ` transports the CICM topology to CKPZ.
-/

@[expose] public section

namespace GreensCDRP

open Topology

/-- `cor:KPZ`: exponentiation sends CKPZ heights to CICM densities. -/
noncomputable def expCKPZ (f : ↥ckpz) : ↥cicm :=
  ⟨fun x => Real.exp (f.1 x),
    ⟨Real.continuous_exp.comp f.2.1, fun x => Real.exp_pos (f.1 x), f.2.2⟩⟩

/-- `cor:KPZ`: the logarithm sends positive CICM densities to CKPZ heights. -/
noncomputable def logCICM (g : ↥cicm) : ↥ckpz :=
  ⟨fun x => Real.log (g.1 x),
    ⟨g.2.1.log (fun x => (g.2.2.1 x).ne'), fun a ha => by
      simpa only [Real.exp_log (g.2.2.1 _)] using g.2.2.2 a ha⟩⟩

/-- `cor:KPZ`: the exponential coordinate is the pointwise exponential. -/
@[simp] theorem expCKPZ_apply (f : ↥ckpz) (x : ℝ) :
    (expCKPZ f).1 x = Real.exp (f.1 x) := rfl

/-- `cor:KPZ`: the logarithm coordinate is the pointwise logarithm. -/
@[simp] theorem logCICM_apply (g : ↥cicm) (x : ℝ) :
    (logCICM g).1 x = Real.log (g.1 x) := rfl

/-- `cor:KPZ`: taking the logarithm recovers the original height. -/
@[simp] theorem logCICM_expCKPZ (f : ↥ckpz) : logCICM (expCKPZ f) = f :=
  Subtype.ext (funext fun x => Real.log_exp (f.1 x))

/-- `cor:KPZ`: exponentiating the logarithm recovers the same positive density. -/
@[simp] theorem expCKPZ_logCICM (g : ↥cicm) : expCKPZ (logCICM g) = g :=
  Subtype.ext (funext fun x => Real.exp_log (g.2.2.1 x))

/-- `cor:KPZ`: the exponential/logarithm bijection between CKPZ and CICM. -/
noncomputable def expLogEquiv : ↥ckpz ≃ ↥cicm where
  toFun := expCKPZ
  invFun := logCICM
  left_inv := logCICM_expCKPZ
  right_inv := expCKPZ_logCICM

/-- `cor:KPZ`: CKPZ has the topology induced by exponentiation into CICM. -/
theorem ckpzTopology_eq_induced_expCKPZ :
    ckpzTopology = TopologicalSpace.induced expCKPZ cicmTopology := rfl

/-- `cor:KPZ`: CICM has the topology induced by the inverse logarithm map. -/
theorem cicmTopology_eq_induced_logCICM :
    cicmTopology = TopologicalSpace.induced logCICM ckpzTopology := by
  -- Pull back twice and cancel the exponential/logarithm inverses.
  rw [ckpzTopology_eq_induced_expCKPZ, induced_compose]
  simp only [Function.comp_def, expCKPZ_logCICM]
  exact (@induced_id ↥cicm cicmTopology).symm

/-- `cor:KPZ`: exponentiation is continuous for the transported topology. -/
theorem continuous_expCKPZ : Continuous[ckpzTopology, cicmTopology] expCKPZ :=
  continuous_iff_le_induced.mpr ckpzTopology_eq_induced_expCKPZ.le

/-- `cor:KPZ`: the logarithm is continuous for the transported topology. -/
theorem continuous_logCICM : Continuous[cicmTopology, ckpzTopology] logCICM :=
  continuous_iff_le_induced.mpr cicmTopology_eq_induced_logCICM.le

/-- `cor:KPZ`: exponential/logarithm coordinates give a homeomorphism. -/
noncomputable def expLogHomeomorph : @Homeomorph ↥ckpz ↥cicm ckpzTopology cicmTopology := by
  let _ : TopologicalSpace ↥ckpz := ckpzTopology
  let _ : TopologicalSpace ↥cicm := cicmTopology
  exact { toEquiv := expLogEquiv
          continuous_toFun := continuous_expCKPZ
          continuous_invFun := continuous_logCICM }

end GreensCDRP

end
