module

public import KPZErgodicity.Main.Busemann.GreenBridgeExterior
public import KPZErgodicity.Main.Busemann.GreenRealRatioLimit
public import KPZErgodicity.Main.Busemann.ShiftRatio
public import KPZErgodicity.Main.Shape.GreenShortGap
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
import GreensCDRP.KMG.Provider.StrictTotalPositivity
import HermiteSobolev.Symmetry.Invariance

@[expose] public section
namespace KPZErgodicity
open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- The two shifted CDRP fields share the reconstruction, regularity, positivity, CK,
real-terminal-time ratio and fixed-gap bridge events, together with shift covariance.
This is step 2 of `runs/KM-PROVE-BUSEMANN-SHIFT-ASSEMBLY/source-time-plan.md`,
using `green_fixed_gap_bridge_outside_tendsto_zero_ae`,
`green_ratio_limit_real_time_ae`, `green_short_gap_log_eventually_lt`,
`green_chapman_kolmogorov_ae` and `is_point_source_ratio_shift_ae`. -/
theorem busemann_shift_common_event
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) (r z : ℝ) :
    ∃ m : ℕ, ∃ hm : r < (m : ℝ), ∃ E : Set HermiteSobolev.HDual,
      @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
      HermiteSobolev.completedMeasure P.1 E = 1 ∧
      ∀ ω ∈ E,
      (∀ e ∈ ({ω, HermiteSobolev.dualSymmetry R (.shift (-r) (-z)) ω} : Set _),
        (∀ lam : ℚ, is_dense_green_ratio_limit (Z e) lam (B e (lam : ℝ) .minus)) ∧
        (∀ (lam : ℝ) (sig : BusemannSign) (q : (ℝ × ℝ) × (ℝ × ℝ)),
          dense_signed_limit rationalBusemannSlopes
            (fun mu => B e mu.1 .minus) lam sig q (B e lam sig q)) ∧
        (∃ _hz : green_positive (Z e), ∀ C : ℝ, 0 < C → ∀ ε : ℝ, 0 < ε →
          ∀ᶠ n : ℕ+ in atTop, ∀ p : ↥(greenExpandingBox C n),
            p.1.1.2.2.1 - p.1.1.1 ≤ 1 → |Real.log (Z e (p.1, 1))| < ε * (n : ℝ)) ∧
        GreensCDRP.HasStrictlyTotallyPositiveGreenFunction (Z e) ∧
        (∀ (a v d t y : ℝ) (had : a < d) (hdt : d < t),
          Integrable (fun u : ℝ => AppendixC.green (Z e) d u t y hdt *
            AppendixC.green (Z e) a v d u had) ∧
          AppendixC.green (Z e) a v t y (had.trans hdt) =
            ∫ u : ℝ, AppendixC.green (Z e) d u t y hdt *
              AppendixC.green (Z e) a v d u had) ∧
        (∀ (lam : ℚ) (b : ContinuousCocycle),
          is_dense_green_ratio_limit (Z e) lam b → ∀ s t x y : ℝ,
          ∃ v : ℕ → ℝ,
            (∀ᶠ n : ℕ in atTop, is_point_source_ratio (Z e) (-((n : ℝ) + 1))
              ((lam : ℝ) * ((n : ℝ) + 1)) s x t y (v n)) ∧
            Tendsto v atTop (nhds (Real.exp (b ((s,x),(t,y))))))) ∧
      (∀ (a b s x t y v : ℝ),
        is_point_source_ratio (Z ω) a b s x t y v ↔
        is_point_source_ratio (Z (HermiteSobolev.dualSymmetry R (.shift (-r) (-z)) ω))
          (a+r) (b+z) (s+r) (x+z) (t+r) (y+z) v) ∧
      ∀ (ℓ p h t y : ℚ) (N : ℕ) (hℓp : (ℓ : ℝ) < p) (hph : (p : ℝ) < h)
          (ht : -((N : ℝ) + 1) < (t : ℝ)),
        let L : ℕ → ℝ := fun n => (n : ℝ) + (N : ℝ) + 1
        let d : ℕ → ℝ := fun n => -L n
        let a : ℕ → ℝ := fun n => d n - ((m : ℝ) - r)
        let v : ℕ → ℝ := fun n => (p : ℝ) * L n + ((p : ℝ) * (m : ℝ) + z)
        let F : ℕ → Set ℝ := fun n => (Set.Ioo ((ℓ : ℝ) * L n) ((h : ℝ) * L n))ᶜ
        let had : ∀ n, a n < d n := fun n => by dsimp [a]; linarith
        let hdt : ∀ n, d n < (t : ℝ) := fun n => by
          have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          dsimp [d, L]; linarith only [ht, hn]
        (∀ n, Integrable (fun u => AppendixC.green
          (Z (HermiteSobolev.dualSymmetry R (.shift (-r) (-z)) ω)) (d n) u t y (hdt n) *
          AppendixC.green (Z (HermiteSobolev.dualSymmetry R (.shift (-r) (-z)) ω))
            (a n) (v n) (d n) u (had n))) ∧
        (∀ n, 0 < AppendixC.green (Z (HermiteSobolev.dualSymmetry R (.shift (-r) (-z)) ω))
          (a n) (v n) t y ((had n).trans (hdt n))) ∧
        Tendsto (fun n => (∫ u in F n, AppendixC.green
          (Z (HermiteSobolev.dualSymmetry R (.shift (-r) (-z)) ω)) (d n) u t y (hdt n) *
          AppendixC.green (Z (HermiteSobolev.dualSymmetry R (.shift (-r) (-z)) ω))
            (a n) (v n) (d n) u (had n)) /
          AppendixC.green (Z (HermiteSobolev.dualSymmetry R (.shift (-r) (-z)) ω))
            (a n) (v n) t y ((had n).trans (hdt n))) atTop (nhds 0) := by
  classical
  let : IsProbabilityMeasure P.1 := P.property.1
  -- Fix the integer gap before taking the countable bridge intersection.
  obtain ⟨m, hm⟩ := exists_nat_gt r
  refine ⟨m, hm, ?_⟩
  obtain ⟨G, hG, _⟩ := HermiteSobolev.TestActions.exists_unique_dualAutomorphisms ι U R
  have hcoe : (G (.shift (-r) (-z)) : HermiteSobolev.HDual → HermiteSobolev.HDual) =
      HermiteSobolev.dualSymmetry R (.shift (-r) (-z)) :=
    congrArg (fun T : HermiteSobolev.HDual →L[ℝ] HermiteSobolev.HDual =>
      (T : HermiteSobolev.HDual → HermiteSobolev.HDual)) (hG _)
  -- The completed shift pulls back every full-measure event.
  have hmp : MeasurePreserving (HermiteSobolev.dualSymmetry R (.shift (-r) (-z))) P.1 P.1 := by
    have hp := HermiteSobolev.generated_dual_group_measurePreserving
      ι U R P G hG _ (Subgroup.subset_closure ⟨.shift (-r) (-z), rfl⟩)
    change MeasurePreserving (G (.shift (-r) (-z)) : HermiteSobolev.HDual → HermiteSobolev.HDual) P.1 P.1 at hp
    rw [hcoe] at hp
    exact hp
  have hbridge : ∀ᵐ ω ∂P.1,
      ∀ (ℓ p h t y : ℚ) (N : ℕ) (hℓp : (ℓ : ℝ) < p) (hph : (p : ℝ) < h)
          (ht : -((N : ℝ) + 1) < (t : ℝ)),
        let L : ℕ → ℝ := fun n => (n : ℝ) + (N : ℝ) + 1
        let d : ℕ → ℝ := fun n => -L n
        let a : ℕ → ℝ := fun n => d n - ((m : ℝ) - r)
        let v : ℕ → ℝ := fun n => (p : ℝ) * L n + ((p : ℝ) * (m : ℝ) + z)
        let F : ℕ → Set ℝ := fun n => (Set.Ioo ((ℓ : ℝ) * L n) ((h : ℝ) * L n))ᶜ
        let had : ∀ n, a n < d n := fun n => by dsimp [a]; linarith
        let hdt : ∀ n, d n < (t : ℝ) := fun n => by
          have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          dsimp [d, L]; linarith only [ht, hn]
        (∀ n, Integrable (fun u => AppendixC.green
          (Z ω) (d n) u t y (hdt n) *
          AppendixC.green (Z ω)
            (a n) (v n) (d n) u (had n))) ∧
        (∀ n, 0 < AppendixC.green (Z ω)
          (a n) (v n) t y ((had n).trans (hdt n))) ∧
        Tendsto (fun n => (∫ u in F n, AppendixC.green
          (Z ω) (d n) u t y (hdt n) *
          AppendixC.green (Z ω)
            (a n) (v n) (d n) u (had n)) /
          AppendixC.green (Z ω)
            (a n) (v n) t y ((had n).trans (hdt n))) atTop (nhds 0) := by
    apply ae_all_iff.2
    intro ℓ
    apply ae_all_iff.2
    intro p
    apply ae_all_iff.2
    intro h
    apply ae_all_iff.2
    intro t
    apply ae_all_iff.2
    intro y
    apply ae_all_iff.2
    intro N
    by_cases hℓp : (ℓ : ℝ) < p
    · by_cases hph : (p : ℝ) < h
      · by_cases ht : -((N : ℝ) + 1) < (t : ℝ)
        · filter_upwards [green_fixed_gap_bridge_outside_tendsto_zero_ae _ P.1 W hW Z hZ
            ((m : ℝ) - r) ((p : ℝ) * (m : ℝ) + z) t y ℓ p h N
            (sub_pos.mpr hm) hℓp hph ht] with ω hω
          exact fun _ _ _ => hω
        · exact Filter.Eventually.of_forall (fun _ _ _ h => (ht h).elim)
      · exact Filter.Eventually.of_forall (fun _ _ h => (hph h).elim)
    · exact Filter.Eventually.of_forall (fun _ h => (hℓp h).elim)
  have hbridgec : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, _ := hbridge
  -- The simultaneous field events and covariance event are intersected before parameter choices.
  have hfield := hB.2.2.2.and ((green_short_gap_log_eventually_lt P.1 W hW Z hZ).and
    ((GreensCDRP.Provider.greenFunction_strict_total_positivity_ae _ P.1 W hW Z hZ).and
    ((green_chapman_kolmogorov_ae _ P.1 W hW Z hZ).and
      (green_ratio_limit_real_time_ae P.1 W hW Z hZ))))
  have hall := hfield.and ((hmp.completion_self.quasiMeasurePreserving.ae hfield).and
    ((is_point_source_ratio_shift_ae ι U R P W hW hrecall Z hZ r z).and
      (hmp.completion_self.quasiMeasurePreserving.ae hbridgec)))
  -- Extract a completed-measurable full-measure subset.
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) := ⟨measure_univ (μ := P.1)⟩
  obtain ⟨A, hA, hmA, hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hall)
  refine ⟨Aᶜ, hmA.compl, (prob_compl_eq_one_iff hmA).mpr hnull, ?_⟩
  intro ω hω
  have hw := show _ from not_not.mp (fun hn => hω (hA hn))
  refine ⟨?_, hw.2.2.1, hw.2.2.2⟩
  intro e he
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with rfl | rfl
  · exact ⟨hw.1.1.1, hw.1.1.2, hw.1.2⟩
  · exact ⟨hw.2.1.1.1, hw.2.1.1.2, hw.2.1.2⟩
end KPZErgodicity
end
