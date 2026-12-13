module

public import ExtremeDecomposition.Proofs.AveragingInvariantFieldAux

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace ExtremeDecomposition

variable {Ω : Type*} [m : MeasurableSpace Ω]

private theorem invariant_iff_ae_membership (Q : MarkovKernel Ω) (A : Set Ω) :
    IsQInvariant Q A ↔ MeasurableSet A ∧
      ∀ x, ∀ᵐ y ∂Q.val x, (y ∈ A ↔ x ∈ A) := by
  classical
  let : IsMarkovKernel Q.val := Q.property
  constructor
  · rintro ⟨hA, hfix⟩
    refine ⟨hA, fun x => ?_⟩
    have hval : (Q.val x).real A = A.indicator (fun _ => (1 : ℝ)) x :=
      (integral_indicator_one hA).symm.trans (hfix x).2.symm
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx] at hval
      have hmass : Q.val x A = 1 := (ENNReal.toReal_eq_one_iff _).mp hval
      filter_upwards [(mem_ae_iff_prob_eq_one hA).mpr hmass] with y hy
      exact iff_of_true hy hx
    · rw [indicator_of_notMem hx] at hval
      have hmass : Q.val x A = 0 := (measureReal_eq_zero_iff (μ := Q.val x) (s := A)).mp hval
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hmass] with y hy
      exact iff_of_false hy hx
  · rintro ⟨hA, hrow⟩
    refine ⟨hA, fun x => ⟨(integrable_const (1 : ℝ)).indicator hA, ?_⟩⟩
    have heq : A.indicator (fun _ => (1 : ℝ)) =ᵐ[Q.val x]
        fun _ => A.indicator (fun _ => (1 : ℝ)) x := by
      filter_upwards [hrow x] with y hy
      change (if y ∈ A then 1 else 0) = if x ∈ A then 1 else 0
      rw [hy]
    exact (integral_eq_const heq).symm

private theorem invariant_empty (Q : MarkovKernel Ω) : IsQInvariant Q ∅ := by
  apply (invariant_iff_ae_membership Q ∅).2
  exact ⟨MeasurableSet.empty, fun _ => Eventually.of_forall fun _ => Iff.rfl⟩

private theorem invariant_compl (Q : MarkovKernel Ω) (A : Set Ω)
    (hA : IsQInvariant Q A) : IsQInvariant Q Aᶜ := by
  obtain ⟨hm, hr⟩ := (invariant_iff_ae_membership Q A).1 hA
  refine (invariant_iff_ae_membership Q Aᶜ).2 ⟨hm.compl, fun x => ?_⟩
  filter_upwards [hr x] with y hy
  exact not_congr hy

private theorem invariant_iUnion (Q : MarkovKernel Ω) (A : ℕ → Set Ω)
    (hA : ∀ n, IsQInvariant Q (A n)) : IsQInvariant Q (⋃ n, A n) := by
  have hrow := fun n => (invariant_iff_ae_membership Q (A n)).1 (hA n)
  refine (invariant_iff_ae_membership Q (⋃ n, A n)).2
    ⟨MeasurableSet.iUnion fun n => (hrow n).1, fun x => ?_⟩
  filter_upwards [ae_all_iff.mpr fun n => (hrow n).2 x] with y hy
  simp only [mem_iUnion, hy]

private theorem fixed_threshold (Q : MarkovKernel Ω) (havg : HasAveragingProperty Q)
    {f : Ω → ℝ} (hf : IsBoundedMeasurable m f)
    (hfix : KernelActsOnFunction Q f f) (c : ℝ) :
    IsQInvariant Q {x | c < f x} := by
  -- Continuous cutoffs lie in Dynkin's transformation class H by polynomial closure.
  let φ : ℕ → ℝ → ℝ := fun n t => min 1 (max 0 ((n : ℝ) * (t - c)))
  have hcont (n : ℕ) : Continuous (φ n) :=
    continuous_const.min (continuous_const.max
      (continuous_const.mul (continuous_id.sub continuous_const)))
  have hbound (n : ℕ) (t : ℝ) : |φ n t| ≤ 1 := by
    rw [abs_of_nonneg (le_min zero_le_one (le_max_left _ _))]
    exact min_le_left _ _
  have hφfix (n : ℕ) : KernelActsOnFunction Q
      (fun x => φ n (f x)) (fun x => φ n (f x)) :=
    kernelActsOnFunction_continuous_comp_self havg hf hfix (hcont n) 1 (hbound n)
  -- The cutoffs increase to the strict threshold indicator, including equality at c.
  have hlim (x : Ω) : Tendsto (fun n => φ n (f x)) atTop
      (𝓝 ({x | c < f x}.indicator (fun _ => (1 : ℝ)) x)) := by
    by_cases hx : c < f x
    · have hlarge : Tendsto (fun n : ℕ => (n : ℝ) * (f x - c)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr hx)
      have hevent : (fun n : ℕ => φ n (f x)) =ᶠ[atTop] (fun _ => 1) := by
        filter_upwards [hlarge.eventually_ge_atTop 1] with n hn
        exact min_eq_left ((le_max_right _ _).trans' hn)
      rw [indicator_of_mem (show x ∈ {x | c < f x} from hx)]
      exact tendsto_const_nhds.congr' hevent.symm
    · have hzero (n : ℕ) : φ n (f x) = 0 := by
        have hnonpos : (n : ℝ) * (f x - c) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (sub_nonpos.mpr (le_of_not_gt hx))
        simp only [φ, max_eq_left hnonpos, min_eq_right zero_le_one]
      rw [indicator_of_notMem (show x ∉ {x | c < f x} from hx)]
      simpa only [hzero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have hm : MeasurableSet {x | c < f x} := measurableSet_lt measurable_const hf.1
  have hind : IsBoundedMeasurable m ({x | c < f x}.indicator (fun _ => (1 : ℝ))) := by
    refine ⟨measurable_const.indicator hm, 1, fun x => ?_⟩
    by_cases hx : c < f x <;> simp only [indicator_apply, mem_ofPred_eq, hx, ↓reduceIte, abs_one,
      abs_zero, zero_le_one, le_refl]
  exact ⟨hm, kernelActsOnFunction_bounded_limit
    (fun n => (hcont n).measurable.comp hf.1) hφfix hind 1
    (fun n x => hbound n (f x)) hlim⟩

/-- Dynkin Theorem 3.3, 3° and the beginning of 4°: the invariant events form
a sigma-algebra, and every bounded kernel output is measurable for that field. -/
theorem exists_invariantField_with_measurable_action
    {Ω : Type*} [m : MeasurableSpace Ω] (Q : MarkovKernel Ω)
    (havg : HasAveragingProperty Q) :
    ∃ m₀ : MeasurableSpace Ω, m₀ ≤ m ∧ @IsInvariantField Ω m Q m₀ ∧
      ∀ f : Ω → ℝ, IsBoundedMeasurable m f →
        ∃ Qf : Ω → ℝ, @KernelActsOnFunction Ω m Q f Qf ∧ IsBoundedMeasurable m₀ Qf := by
  let : IsMarkovKernel Q.val := Q.property
  -- Step 3°: the events fixed by Q are closed under the sigma-algebra operations.
  let m₀ : MeasurableSpace Ω :=
    { MeasurableSet' := IsQInvariant Q
      measurableSet_empty := invariant_empty Q
      measurableSet_compl := invariant_compl Q
      measurableSet_iUnion := invariant_iUnion Q }
  let _ : MeasurableSpace Ω := m
  have hle : m₀ ≤ m := fun _ hA => hA.1
  have hfield : IsInvariantField Q m₀ := fun _ => Iff.rfl
  refine ⟨m₀, hle, hfield, fun f hf => ?_⟩
  -- Step 4°: setting the first test equal to one in (3.21) gives Q²f = Qf.
  obtain ⟨Qone, Qf, QQf, hone, hQf, hQQf, hav⟩ :=
    havg (fun _ => 1) f (isBoundedMeasurable_const 1) hf
  have honeEq : Qone = fun _ => 1 := hone.unique (kernelActsOnFunction_const Q 1)
  have hQfBound : IsBoundedMeasurable m Qf := by
    rw [hQf.unique (fun x => ⟨hf.integrable (Q.val x), rfl⟩)]
    exact (isBoundedMeasurable_kernel_integral Q hf).2
  have hfixed : KernelActsOnFunction Q Qf Qf := by
    have hout : QQf = Qf := by
      funext x
      rw [hav x, honeEq, one_mul]
    simpa only [one_mul, hout] using hQQf
  -- Step 3°: invariant threshold events give measurability of each fixed output.
  have hmeas : @Measurable Ω ℝ m₀ inferInstance Qf := by
    apply measurable_of_Ioi
    intro c
    exact fixed_threshold Q havg hQfBound hfixed c
  exact ⟨Qf, hQf, hmeas, hQfBound.2⟩

/-- Provider form of the helper for Dynkin Theorem 3.3, 3°–4°: kernel outputs
are measurable for the field of invariant events. -/
theorem exists_invariantField_with_measurable_action_provider
    {Ω : Type*} [m : MeasurableSpace Ω] (Q : MarkovKernel Ω)
    (havg : HasAveragingProperty Q) :
    ∃ m₀ : MeasurableSpace Ω, m₀ ≤ m ∧ @IsInvariantField Ω m Q m₀ ∧
      ∀ f : Ω → ℝ, IsBoundedMeasurable m f →
        ∃ Qf : Ω → ℝ, @KernelActsOnFunction Ω m Q f Qf ∧ IsBoundedMeasurable m₀ Qf :=
  exists_invariantField_with_measurable_action Q havg

end ExtremeDecomposition

end
