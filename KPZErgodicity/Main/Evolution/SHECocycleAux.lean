module

public import KPZErgodicity.AppendixC.SlabFactorization
public import KPZErgodicity.AppendixC.Provider.Extension.ShiftedRestart
public import KPZErgodicity.AppendixC.Provider.Extension.PhysicalSolutionIntegralAe
public import KPZErgodicity.State.NormalizedProfiles

@[expose] public section

/-! Normalized physical evolution for `phi-def` and `fi-coc`.
The companion joint-continuity theorem and the existing shifted restart supply
continuity in time and state and the normalized cocycle identity, respectively.
-/

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory
open scoped ENNReal NNReal

/-- `phi-def`: the normalized physical evolution is jointly continuous in elapsed
 time and initial state, on one event and on its regular sample domain. -/
theorem continuous_sols_time_state_ae {Ω : Type*} [MeasurableSpace Ω]
    (M : SHEModel Ω) :
    ∀ᵐ ω ∂M.probability, ∀ h : IsRegularSample M ω,
      Continuous (fun p : ℝ≥0 × State => sols M 0 ⟨p.1, p.1.2⟩ ⟨ω, h⟩ p.2) := by
  let := M.isProbability
  -- The companion theorem gives a continuous physical evolution on one event.
  filter_upwards [GreensCDRP.Provider.superposition_joint_continuous_ae
    Ω M.probability M.noise M.whiteNoise M.green M.rnField] with ω hω
  rcases hω with ⟨_, _, _, _, F, G, hF, hzero, hcont, _⟩
  intro h
  let q (p : ℝ≥0 × State) : {q : ℝ × ℝ // q.1 ≤ q.2} := ⟨(0, p.1), p.1.2⟩
  have hq : Continuous q :=
    (continuous_const.prodMk (continuous_subtype_val.comp continuous_fst)).subtype_mk _
  have hpath : Continuous (fun p : ℝ≥0 × State => F (1, p.2.1, q p)) :=
    hcont.comp (continuous_const.prodMk
      ((continuous_subtype_val.comp continuous_snd).prodMk hq))
  -- Its profile agrees with the literal solution, including at time zero.
  have heq (p : ℝ≥0 × State) :
      solutionProfile M 0 ⟨p.1, p.1.2⟩ ω p.2.1 ((h 0 p.2.1).valid _) =
        F (1, p.2.1, q p) := by
    apply Subtype.ext
    by_cases ht : 0 < (p.1 : ℝ)
    · simpa only [solutionProfile, physicalSolution, dite_eq_left ht, density, q]
        using (hF 1 p.2.1 0 p.1 ht).1.symm
    · have hz : (p.1 : ℝ) = 0 := le_antisymm (le_of_not_gt ht) p.1.2
      funext x
      change (physicalSolution M 0 ⟨p.1, p.1.2⟩ ω p.2.1 x).toReal = _
      rw [physicalSolution, dite_eq_right ht,
        ENNReal.toReal_ofReal (p.2.1.2.2.1 x).le]
      simpa only [q, hz] using (congrFun (hzero 1 p.2.1 0).1 x).symm
  have hnormalized := normalized_profile_polish.2.comp hpath
  exact hnormalized.congr (fun p => congrArg normalize (heq p).symm)

/-- `phi-def`: a same-time logarithmic ratio is the logarithm of the normalized
physical profile. All real values occur on the regular positive finite domain. -/
theorem log_sols_eq_bS {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    (S : ℝ) (t : Set.Ici S) (ω : Sample M) (f : State) (x : ℝ) :
    Real.log ((sols M S t ω f).1.1 x) =
      bS M S ω f ⟨(t.1, 0, t.1, x), t.2, t.2⟩ := by
  -- Both profile values are strictly positive before normalization.
  have hx := ((ω.2 S f.1).valid t).2.2.1 x
  have h0 := ((ω.2 S f.1).valid t).2.2.1 0
  change Real.log ((physicalSolution M S t ω.1 f.1 x).toReal /
      (physicalSolution M S t ω.1 f.1 0).toReal) = _
  exact Real.log_div hx.ne' h0.ne'

/-- `fi-coc`: the normalized physical flow satisfies the shifted cocycle law,
using the existing `CK8` and covariance restart on one event for all states. -/
theorem sols_shift_cocycle_ae {Ω : Type*} [MeasurableSpace Ω]
    (M : SHEModel Ω) (s t : ℝ≥0) :
    ∀ᵐ ω ∂M.probability, ∀ (h : IsRegularSample M ω)
      (h' : IsRegularSample M (M.noiseShift (s : ℝ) ω)) (f : State),
      sols M 0 ⟨(s + t : ℝ≥0), (s + t).2⟩ ⟨ω, h⟩ f =
        sols M 0 ⟨t, t.2⟩ ⟨M.noiseShift (s : ℝ) ω, h'⟩
          (sols M 0 ⟨s, s.2⟩ ⟨ω, h⟩ f) := by
  -- Reuse the source's shifted logarithmic restart, which follows CK8 and covariance.
  filter_upwards [joint_shift_restart_ae M 0 s s.2] with ω hω
  intro h h' f
  apply Subtype.ext
  apply Subtype.ext
  funext x
  apply Real.log_injOn_pos
    ((sols M 0 ⟨(s + t : ℝ≥0), (s + t).2⟩ ⟨ω, h⟩ f).1.2.2.1 x)
    ((sols M 0 ⟨t, t.2⟩ ⟨M.noiseShift (s : ℝ) ω, h'⟩
      (sols M 0 ⟨s, s.2⟩ ⟨ω, h⟩ f)).1.2.2.1 x)
  -- Evaluate the two logarithmic paths at equal terminal times and spatial points 0,x.
  have he := congrArg (fun p => p.2 ⟨((t : ℝ), 0, (t : ℝ), x), t.2, t.2⟩)
    (hω h h' f)
  rw [log_sols_eq_bS, log_sols_eq_bS]
  simpa only [thetaS, jointS, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    zero_add, add_zero, NNReal.coe_add, add_comm] using he

end KPZErgodicity.AppendixCExtension

end
