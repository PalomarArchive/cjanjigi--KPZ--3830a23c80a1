module

public import KPZErgodicity.Frozen.Main.EternalSolution.InvariantProfile
public import KPZErgodicity.Frozen.Main.SHECocycle.IsSheCocycle
public import KPZErgodicity.Frozen.AppendixC.Extension.PhysicalSolutionRegularAe
public import KPZErgodicity.AppendixC.TransitionKernels

/-! Fixed-time physical restart of invariant profiles for `lm:u-f`, `fi-inv`, and `u999`. -/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory AppendixCExtension
open scoped ENNReal NNReal

private theorem she_solution_value_eq_physicalSolution
    {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    (t : ℝ≥0) (ht : 0 < t) (ω : Ω) (f : State) (x v : ℝ)
    (hv : GreensCDRP.she_solution_value (M.green ω) 1 0 t x ht f.1.1 v) :
    v = (physicalSolution M 0 ⟨(t : ℝ), t.2⟩ ω f.1 x).toReal := by
  -- The characterized value is the same superposition as the strict physical branch.
  have htR : 0 < (t : ℝ) := by exact_mod_cast ht
  simpa only [physicalSolution, dite_eq_left htR, density] using hv.2.2.2.2.2.1

private theorem sols_time_congr
    {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) {S T : ℝ} (hST : S = T)
    (t : Set.Ici S) (u : Set.Ici T) (htu : t.1 = u.1) (ω : Sample M) (f : State) :
    sols M S t ω f = sols M T u ω f := by
  subst T
  have htu' : t = u := Subtype.ext htu
  subst u
  rfl

/-- `lm:u-f`, `fi-inv`, `u999`: at each fixed pair of real times S < T, physical
evolution restarts the invariant profile at the shifted sample. -/
theorem sols_invariant_graph_restart_ae
    {Ω : Type*} [MeasurableSpace Ω]
    (M : AppendixCExtension.SHEModel Ω) (B : AppendixE.WhiteNoiseBase M.probability)
    (D : SHECocycle B) (hD : is_she_cocycle M B D)
    (f : InvariantProfile D) (S T : ℝ) (hST : S < T) :
    ∀ᵐ ω ∂M.probability, ∃ h : AppendixCExtension.IsRegularSample M ω,
      AppendixCExtension.sols M S ⟨T, hST.le⟩ ⟨ω, h⟩ (f.1 (B.theta S ω)) =
        f.1 (B.theta T ω) := by
  let δ : ℝ≥0 := ⟨T - S, sub_nonneg.mpr hST.le⟩
  have hδR : 0 < (δ : ℝ) := sub_pos.mpr hST
  have hδ : 0 < δ := by exact_mod_cast hδR
  have hδS : (δ : ℝ) + S = T := sub_add_cancel T S
  -- Pull back the fixed-duration graph identity by the original base shift.
  have hinvariant : ∀ᵐ ω ∂M.probability,
      sheCocyclePhi D δ (B.theta S ω) (f.1 (B.theta S ω)) = f.1 (B.theta T ω) := by
    filter_upwards [(B.measure_preserving S).quasiMeasurePreserving.ae (f.2.2 δ hδ)]
      with ω hω
    calc
      sheCocyclePhi D δ (B.theta S ω) (f.1 (B.theta S ω)) =
          f.1 (B.theta (δ : ℝ) (B.theta S ω)) := hω
      _ = f.1 (B.theta T ω) := by rw [← B.theta_add, hδS]
  -- The physical formula and regularity hold at the shifted sample as well.
  have hregular := physical_solution_regular_ae M
  filter_upwards [hinvariant,
    (B.measure_preserving S).quasiMeasurePreserving.ae hD.2.2.2.2,
    hregular, (B.measure_preserving S).quasiMeasurePreserving.ae hregular,
    sols_shift_covariance M S 0 ⟨(δ : ℝ), δ.2⟩]
    with ω hinv hphysical h hshift hcov
  have hnoise : B.theta S ω = M.noiseShift S ω := hD.2.1 S ω
  have h' : IsRegularSample M (M.noiseShift S ω) := by
    rw [← hnoise]
    exact hshift
  have hsample : (⟨B.theta S ω, hshift⟩ : Sample M) = ⟨M.noiseShift S ω, h'⟩ :=
    Subtype.ext hnoise
  -- Identify the physical cocycle ratio pointwise, then the normalized states.
  have hcocycle : sheCocyclePhi D δ (B.theta S ω) (f.1 (B.theta S ω)) =
      sols M 0 ⟨(δ : ℝ), δ.2⟩ ⟨B.theta S ω, hshift⟩ (f.1 (B.theta S ω)) := by
    obtain ⟨d, hd, hnum⟩ := hphysical δ hδ (f.1 (B.theta S ω))
    have hden := she_solution_value_eq_physicalSolution M δ hδ
      (B.theta S ω) (f.1 (B.theta S ω)) 0 d hd
    apply Subtype.ext
    apply Subtype.ext
    funext x
    obtain ⟨n, hn, hratio⟩ := hnum x
    have hnumerator := she_solution_value_eq_physicalSolution M δ hδ
      (B.theta S ω) (f.1 (B.theta S ω)) x n hn
    exact hratio.trans (congrArg₂ (fun n d : ℝ => n / d) hnumerator hden)
  -- Covariance applies to the shifted random state because it holds for every state.
  have hcovariance := hcov h h' (f.1 (B.theta S ω))
  have htimes := sols_time_congr M (zero_add S)
    ⟨(δ : ℝ) + S, (add_le_add_iff_right S).mpr δ.2⟩ ⟨T, hST.le⟩
    hδS ⟨ω, h⟩ (f.1 (B.theta S ω))
  refine ⟨h, ?_⟩
  calc
    sols M S ⟨T, hST.le⟩ ⟨ω, h⟩ (f.1 (B.theta S ω)) =
        sols M 0 ⟨(δ : ℝ), δ.2⟩ ⟨M.noiseShift S ω, h'⟩
          (f.1 (B.theta S ω)) := htimes.symm.trans hcovariance.symm
    _ = sols M 0 ⟨(δ : ℝ), δ.2⟩ ⟨B.theta S ω, hshift⟩
          (f.1 (B.theta S ω)) := congrArg
            (fun η : Sample M => sols M 0 ⟨(δ : ℝ), δ.2⟩ η (f.1 (B.theta S ω)))
            hsample.symm
    _ = sheCocyclePhi D δ (B.theta S ω) (f.1 (B.theta S ω)) := hcocycle.symm
    _ = f.1 (B.theta T ω) := hinv

end KPZErgodicity

end
