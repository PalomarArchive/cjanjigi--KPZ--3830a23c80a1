module

public import KPZErgodicity.Frozen.AppendixC.Extension.IsRegularSample
public import GreensCDRP.Convergence.Provider.JointContinuity

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `app:extend`, companion `thm:jcont`: physical CDRP solutions have positive
finite CICM profiles and continuous paths, simultaneously for all initial data. -/
theorem physical_solution_regular_ae_provider {Ω : Type*} [MeasurableSpace Ω]
    (M : SHEModel Ω) :
    ∀ᵐ ω ∂M.probability, IsRegularSample M ω := by
  let := M.isProbability
  -- Use the common event of joint continuity, including the initial time.
  filter_upwards [GreensCDRP.Provider.superposition_joint_continuous_ae
    Ω M.probability M.noise M.whiteNoise M.green M.rnField] with ω hω
  rcases hω with ⟨_, hpos, _, _, F, G, hF, hzero, hcont, _⟩
  intro S f
  let q (t : Set.Ici S) : {q : ℝ × ℝ // q.1 ≤ q.2} := ⟨(S, t.1), t.2⟩
  -- Identify the literal profile with the continuous witness on both time branches.
  have hprofile (t : Set.Ici S) :
      (fun x => (physicalSolution M S t ω f x).toReal) = (F (1, f, q t)).1 := by
    by_cases ht : S < t.1
    · simpa only [physicalSolution, dite_eq_left ht, density] using (hF 1 f S t.1 ht).1.symm
    · have htS : t.1 = S := le_antisymm (le_of_not_gt ht) t.2
      have hf := (hzero 1 f S).1
      funext x
      rw [physicalSolution, dite_eq_right ht, ENNReal.toReal_ofReal (le_of_lt (f.2.2.1 x))]
      simpa only [q, htS] using (congrFun hf x).symm
  have hvalid (t : Set.Ici S) : IsRegularAt M S t ω f := by
    constructor
    · intro x
      by_cases ht : S < t.1
      · have hp := hpos f S t.1 x 1 ht
        exact ⟨by simpa only [physicalSolution, dite_eq_left ht, density] using hp.1,
          by simpa only [physicalSolution, dite_eq_left ht, density] using hp.2.1⟩
      · simp only [physicalSolution, dite_eq_right ht]
        exact ⟨ENNReal.ofReal_pos.mpr (f.2.2.1 x), ENNReal.ofReal_lt_top⟩
    · rw [hprofile t]
      exact (F (1, f, q t)).2
  refine ⟨hvalid, ?_⟩
  -- Restrict the joint continuous evolution to the fixed initial datum and time.
  have hq : Continuous q :=
    (continuous_const.prodMk continuous_subtype_val).subtype_mk _
  have hpath : Continuous (fun t : Set.Ici S => F (1, f, q t)) :=
    hcont.comp (continuous_const.prodMk (continuous_const.prodMk hq))
  have heq : (fun t => solutionProfile M S t ω f (hvalid t)) =
      (fun t => F (1, f, q t)) := by
    funext t
    exact Subtype.ext (hprofile t)
  rw [heq]
  exact hpath

end KPZErgodicity.AppendixCExtension

end
