module

public import KPZErgodicity.AppendixC.CompatibleWindows
public import KPZErgodicity.Frozen.AppendixC.Extension.Restart
public import KPZErgodicity.Frozen.AppendixC.Extension.ReadoutsMeasurable

/-! Gluing physical SHE restarts on the original noise in `lm:u-f` and `u999`. -/

@[expose] public section

namespace KPZErgodicity

open AppendixCExtension MeasureTheory

/-- `lm:u-f`, `u999`: measurable physical states with adjacent normalized restarts
give a measurable global Green field and cocycle on one full subset of the original
noise space, by `b400` and the compatible-window gluing in `pr:bfP3`. -/
theorem exists_glued_she_restart_windows
    {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    (g : ℕ → Ω → State) (hg : ∀ n, Measurable (g n))
    (hstep : ∀ n : ℕ, ∀ᵐ ω ∂M.probability, ∃ h : IsRegularSample M ω,
      sols M (-((n + 1 : ℕ) : ℝ))
        ⟨-(n : ℝ), by
          change -((n + 1 : ℕ) : ℝ) ≤ -(n : ℝ)
          push_cast
          linarith⟩ ⟨ω, h⟩ (g (n + 1) ω) = g n ω) :
    ∃ (E : Set Ω) (_ : MeasurableSet E) (_ : M.probability E = 1)
      (reg : ∀ ω : E, IsRegularSample M ω.1) (p : E → Gamma),
      Measurable p ∧ ∀ (ω : E) (n : ℕ),
        restrictS (-(n : ℝ)) (p ω) =
          jointS M (-(n : ℝ)) (⟨ω.1, reg ω⟩, g n ω.1) := by
  classical
  let : IsProbabilityMeasure M.probability := M.isProbability
  -- Restart identifies the adjacent cocycles; both Green windows use the same noise.
  have hadj (n : ℕ) : ∀ᵐ ω ∂M.probability, ∃ h : IsRegularSample M ω,
      restrictST
        (show -((n + 1 : ℕ) : ℝ) ≤ -(n : ℝ) by push_cast; linarith)
        (jointS M (-((n + 1 : ℕ) : ℝ)) (⟨ω, h⟩, g (n + 1) ω)) =
          jointS M (-(n : ℝ)) (⟨ω, h⟩, g n ω) := by
    have hlt : -((n + 1 : ℕ) : ℝ) < -(n : ℝ) := by push_cast; linarith
    filter_upwards [hstep n, restart M (-((n + 1 : ℕ) : ℝ)) (-(n : ℝ)) hlt]
      with ω hstate hrestart
    obtain ⟨hstateReg, hstate⟩ := hstate
    obtain ⟨h, hrestart⟩ := hrestart
    refine ⟨h, ?_⟩
    apply Prod.ext
    · ext q
      rfl
    · change (restrictST hlt.le
        (jointS M (-((n + 1 : ℕ) : ℝ)) (⟨ω, h⟩, g (n + 1) ω))).2 =
          bS M (-(n : ℝ)) ⟨ω, h⟩ (g n ω)
      rw [hrestart (g (n + 1) ω), hstate]
  -- All adjacent equations hold together; remove a measurable null superset of failures.
  have hall := ae_all_iff.mpr hadj
  obtain ⟨N, hNsub, hNm, hN⟩ := exists_measurable_superset_of_null (ae_iff.mp hall)
  let E : Set Ω := Nᶜ
  have hEall (ω : E) : ∀ n : ℕ, ∃ h : IsRegularSample M ω.1,
      restrictST
        (show -((n + 1 : ℕ) : ℝ) ≤ -(n : ℝ) by push_cast; linarith)
        (jointS M (-((n + 1 : ℕ) : ℝ)) (⟨ω.1, h⟩, g (n + 1) ω.1)) =
          jointS M (-(n : ℝ)) (⟨ω.1, h⟩, g n ω.1) := by
    by_contra hbad
    exact ω.2 (hNsub hbad)
  -- The zero-th equation supplies one regularity certificate for every window.
  let reg (ω : E) : IsRegularSample M ω.1 := (hEall ω 0).choose
  have hcompat (ω : E) (n : ℕ) :
      restrictST
        (show -((n + 1 : ℕ) : ℝ) ≤ -(n : ℝ) by push_cast; linarith)
        (jointS M (-((n + 1 : ℕ) : ℝ)) (⟨ω.1, reg ω⟩, g (n + 1) ω.1)) =
          jointS M (-(n : ℝ)) (⟨ω.1, reg ω⟩, g n ω.1) :=
    (hEall ω n).choose_spec
  let windows : E → CompatibleWindows := fun ω =>
    ⟨fun n => jointS M (-(n : ℝ)) (⟨ω.1, reg ω⟩, g n ω.1), hcompat ω⟩
  -- Measurable readouts retain their coupling to the original sample and state.
  have hsample : Measurable (fun ω : E => (⟨ω.1, reg ω⟩ : Sample M)) :=
    measurable_subtype_coe.subtype_mk
  have hwindows : Measurable windows := by
    apply Measurable.subtype_mk
    apply Measurable.of_eval
    intro n
    exact ((readouts_measurable M).1 (-(n : ℝ))).1.comp
      (hsample.prodMk ((hg n).comp measurable_subtype_coe))
  -- The inverse gluing homeomorphism recovers both fields with every restriction.
  obtain ⟨e, he⟩ := compatible_windows_homeomorph
  refine ⟨E, hNm.compl, (prob_compl_eq_one_iff hNm).mpr hN, reg,
    fun ω => e.symm (windows ω), e.symm.measurable.comp hwindows, ?_⟩
  intro ω n
  change restrictS (-(n : ℝ)) (e.symm (windows ω)) = (windows ω).1 n
  rw [← he (e.symm (windows ω)) n, e.apply_symm_apply]

end KPZErgodicity
