module

public import GreensCDRP.Frozen.Assumptions.DyadicPoints
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.Data.Fin.VecNotation
import GreensCDRP.GaussianAdapters.HeatKernel
import GreensCDRP.WalshChaos.ChaosSumScaling
import Mathlib.Topology.Instances.Rat
import Mathlib.MeasureTheory.OuterMeasure.AE

/-! Common events for the diagonal and zero-temperature identities in `lem:fixGreen`
and `lem:uniq`, and for the dyadic sums of `eq:rnchaos`. -/

@[expose] public section

namespace GreensCDRP

open MeasureTheory

private theorem continuous_ae_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : Ω → (ℝ × ℝ × ℝ × ℝ) → ℝ) (hf : ∀ ω, Continuous (f ω))
    (hq : ∀ q : ℚ × ℚ × ℚ × ℚ,
      ∀ᵐ ω ∂P, f ω (q.1, q.2.1, q.2.2.1, q.2.2.2) = 1) :
    ∀ᵐ ω ∂P, ∀ p, f ω p = 1 := by
  have hq' := ae_all_iff.2 hq
  filter_upwards [hq'] with ω hω
  have hd := (Rat.denseRange_cast (𝕜 := ℝ)).prodMap
    ((Rat.denseRange_cast (𝕜 := ℝ)).prodMap
      ((Rat.denseRange_cast (𝕜 := ℝ)).prodMap (Rat.denseRange_cast (𝕜 := ℝ))))
  have he : f ω = fun _ => (1 : ℝ) := hd.equalizer (hf ω) continuous_const (funext hω)
  intro p
  exact congr_fun he p

/-- The normalized field is one simultaneously on the diagonal (`lem:fixGreen`). -/
theorem isRnField_ae_diagonal_eq_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ t y x β : ℝ, Z ω (⟨(t, y, t, x), le_refl t⟩, β) = 1 := by
  obtain ⟨-, I, -, hfield⟩ := hZ
  -- Extend the countable rational agreement event by continuity.
  have hall : ∀ᵐ ω ∂P, ∀ p : ℝ × ℝ × ℝ × ℝ,
        Z ω (⟨(p.1, p.2.1, p.1, p.2.2.1), le_refl p.1⟩, p.2.2.2) = 1 := by
    apply continuous_ae_one P
      (fun ω p => Z ω (⟨(p.1, p.2.1, p.1, p.2.2.1), le_refl p.1⟩, p.2.2.2))
    · intro ω
      apply (Z ω).continuous.comp
      fun_prop
    · intro q
      exact (hfield (q.1 : ℝ) q.2.1 q.1 q.2.2.1 q.2.2.2 (le_refl _)).2.1 rfl
  filter_upwards [hall] with ω hω
  intro t y x β
  exact hω (t, y, x, β)

/-- The zero-temperature field is one on one event for all ordered points (`lem:uniq`). -/
theorem isRnField_ae_zero_eq_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (s y t x : ℝ) (h : s ≤ t), Z ω (⟨(s, y, t, x), h⟩, 0) = 1 := by
  obtain ⟨-, I, -, hfield⟩ := hZ
  have hall : ∀ᵐ ω ∂P, ∀ p : ℝ × ℝ × ℝ × ℝ,
        Z ω (⟨(min p.1 p.2.2.1, p.2.1, max p.1 p.2.2.1, p.2.2.2),
          (show min p.1 p.2.2.1 ≤ max p.1 p.2.2.1 from min_le_max)⟩, 0) = 1 := by
    apply continuous_ae_one P
      (fun ω p => Z ω (⟨(min p.1 p.2.2.1, p.2.1, max p.1 p.2.2.1, p.2.2.2),
        (show min p.1 p.2.2.1 ≤ max p.1 p.2.2.1 from min_le_max)⟩, 0))
    · intro ω
      apply (Z ω).continuous.comp
      fun_prop
    · intro q
      exact (hfield (min (q.1 : ℝ) q.2.2.1) q.2.1 (max (q.1 : ℝ) q.2.2.1)
        q.2.2.2 0 min_le_max).2.2 rfl
  filter_upwards [hall] with ω hω
  intro s y t x h
  simpa only [min_eq_left h, max_eq_right h] using hω (s, y, t, x)

/-- One event carries the dyadic chaos sums, diagonal, and zero-temperature identities
(`eq:rnchaos`, `lem:fixGreen`). -/
theorem isRnField_exists_dyadic_sums_common_event {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)) (hZ : IsNormalizedGreenField P W Z) :
    ∃ I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P),
      (∀ k : ℕ, IsMultipleWienerIntegral P W k (I k)) ∧
      ∃ V U : ℝ → ℝ → ℝ → ℝ → ℝ → Lp ℝ 2 P,
        (∀ s y t x β : ℝ, ![s, y, t, x, β] ∈ dyadicPoints 5 → s < t →
          HasChaosSeriesSum P I β (fun k q => rhoK k s y t x q / heat (t - s) (x - y))
            (V s y t x β) ∧
          HasChaosSeriesSum P I β (fun k q => rhoK k s y t x q) (U s y t x β)) ∧
        ∀ᵐ ω ∂P,
          (∀ (s y t x β : ℝ) (h : s < t), ![s, y, t, x, β] ∈ dyadicPoints 5 →
            1 + V s y t x β ω = Z ω (⟨(s, y, t, x), h.le⟩, β) ∧
            heat (t - s) (y - x) + U s y t x β ω =
              heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), h.le⟩, β)) ∧
          (∀ t x y β : ℝ, Z ω (⟨(t, y, t, x), le_refl t⟩, β) = 1) ∧
          (∀ (s y t x : ℝ) (h : s ≤ t), Z ω (⟨(s, y, t, x), h⟩, 0) = 1) := by
  classical
  have hdiag := isRnField_ae_diagonal_eq_one P W Z hZ
  have hzero := isRnField_ae_zero_eq_one P W Z hZ
  obtain ⟨_, I, hI, hfield⟩ := hZ
  let V : ℝ → ℝ → ℝ → ℝ → ℝ → Lp ℝ 2 P := fun s y t x β =>
    if h : s < t then Classical.choose ((hfield s y t x β h.le).1 h) else 0
  let U : ℝ → ℝ → ℝ → ℝ → ℝ → Lp ℝ 2 P := fun s y t x β =>
    heat (t - s) (x - y) • V s y t x β
  have hV (s y t x β : ℝ) (h : s < t) :
      HasChaosSeriesSum P I β (fun k q => rhoK k s y t x q / heat (t - s) (x - y))
        (V s y t x β) ∧
      (fun ω => Z ω (⟨(s, y, t, x), h.le⟩, β)) =ᵐ[P] fun ω => 1 + V s y t x β ω := by
    simpa only [V, h, ↓reduceDIte] using Classical.choose_spec ((hfield s y t x β h.le).1 h)
  refine ⟨I, hI, V, U, ?_, ?_⟩
  · intro s y t x β _ h
    refine ⟨(hV s y t x β h).1, ?_⟩
    have hc := hasChaosSeriesSum_const_mul P I β (heat (t - s) (x - y))
      (fun k q => rhoK k s y t x q / heat (t - s) (x - y)) (V s y t x β)
      (hV s y t x β h).1
    simpa only [mul_div_cancel₀ _ (HeatKernel.heat_pos (sub_pos.2 h) (x - y)).ne'] using hc
  · have hd : (dyadicPoints 5).Countable := by
      apply (Set.countable_range (fun p : (Fin 5 → ℤ) × (Fin 5 → ℕ) =>
        fun i => (p.1 i : ℝ) / 2 ^ p.2 i)).mono
      rintro r ⟨k, n, hn⟩
      exact ⟨(k, n), (funext hn).symm⟩
    have hpoint (s y t x β : ℝ) (h : s < t) : ∀ᵐ ω ∂P,
        1 + V s y t x β ω = Z ω (⟨(s, y, t, x), h.le⟩, β) ∧
        heat (t - s) (y - x) + U s y t x β ω =
          heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), h.le⟩, β) := by
      filter_upwards [(hV s y t x β h).2, Lp.coeFn_smul (heat (t - s) (x - y))
        (V s y t x β)] with ω hz hu
      refine ⟨hz.symm, ?_⟩
      change heat (t - s) (y - x) + (heat (t - s) (x - y) • V s y t x β) ω = _
      rw [hu, Pi.smul_apply, smul_eq_mul, heat_sub_comm, hz]
      ring
    have hevent : ∀ᵐ ω ∂P, ∀ q ∈ dyadicPoints 5, ∀ h : q 0 < q 2,
        1 + V (q 0) (q 1) (q 2) (q 3) (q 4) ω =
          Z ω (⟨(q 0, q 1, q 2, q 3), h.le⟩, q 4) ∧
        heat (q 2 - q 0) (q 1 - q 3) + U (q 0) (q 1) (q 2) (q 3) (q 4) ω =
          heat (q 2 - q 0) (q 3 - q 1) * Z ω (⟨(q 0, q 1, q 2, q 3), h.le⟩, q 4) := by
      apply (ae_ball_iff hd).2
      intro q _
      by_cases h : q 0 < q 2
      · filter_upwards [hpoint (q 0) (q 1) (q 2) (q 3) (q 4) h] with ω hω
        intro _
        exact hω
      · exact Filter.Eventually.of_forall (fun _ h' => (h h').elim)
    filter_upwards [hevent, hdiag, hzero] with ω hω hdω hzω
    refine ⟨?_, ?_, ?_⟩
    · intro s y t x β h hdy
      exact hω ![s, y, t, x, β] hdy h
    · intro t x y β
      exact hdω t y x β
    · intro s y t x h
      exact hzω s y t x h

end GreensCDRP

end
