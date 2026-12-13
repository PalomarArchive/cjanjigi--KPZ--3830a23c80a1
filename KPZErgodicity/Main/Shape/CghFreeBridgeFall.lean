module

public import KPZErgodicity.Main.Shape.CghFullWidthChords
public import PathLaws.BrownianBridgeGibbs.Estimates
public import PathLaws.Brownian.BridgeDisintegration
public import PathLaws.Brownian.BridgeMeasurability
public import PathLaws.Frozen.Assumptions.BrownianBridgeLaw
public import PathLaws.Frozen.BI.P10aBridgeDisintegration.ReverseIntervalPath
public import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic

/-! Free-bridge fall comparisons for CGH `p.locreg`, following the repaired
geometry in KM-OUTLINE-INT, §2. The deterministic resampling intervals are
`[0,2]` and `[a-2,a]`. These half-threshold events contain the corresponding
full-threshold downward events in `p.locreg`; the reverse event also bounds
the terminal increment used by the corrected first-hit rise argument. -/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

private theorem measurableSet_guarded_fall {l h : ℝ}
    (K : Set (Set.Icc l h)) (hK : IsClosed K)
    (f : Set.Icc l h → ℝ) (hf : Continuous f) (b : ℝ) :
    MeasurableSet {p : C(Set.Icc l h, ℝ) | ∃ u, u ∈ K ∧ p u + f u ≤ b} := by
  have hc : IsClosed {q : C(Set.Icc l h, ℝ) × Set.Icc l h |
      q.2 ∈ K ∧ q.1 q.2 + f q.2 ≤ b} :=
    (hK.preimage continuous_snd).inter
      (isClosed_le (continuous_eval.add (hf.comp continuous_snd)) continuous_const)
  have hp := isClosedMap_fst_of_compactSpace _ hc
  convert hp.measurableSet using 1
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists, exists_and_right,
    exists_eq_right]

private theorem small_le_half_sqrt (a : ℝ≥0) (haSmall : (a : ℝ) ≤ 1 / 100) :
    (a : ℝ) ≤ Real.sqrt (a : ℝ) / 2 := by
  have hsq : (2 * (a : ℝ)) ^ 2 ≤ (a : ℝ) := by
    have hm := mul_le_mul_of_nonneg_right haSmall a.coe_nonneg
    nlinarith only [hm, a.coe_nonneg]
  have hh : 2 * (a : ℝ) ≤ Real.sqrt (a : ℝ) :=
    (Real.le_sqrt (by positivity) a.coe_nonneg).mpr hsq
  linarith only [hh]

-- Remove the chord using the common zero-endpoint Brownian noise, then use
-- the accepted short-prefix estimate at duration two.
private theorem bridge_fall_of_chord_general_le
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)))
    (a : ℝ≥0) (ha : 0 < a) (ha1 : (a : ℝ) ≤ 1)
    (r : ℝ) (hr : 0 < r) (y z : ℝ)
    (E : Set C(Set.Icc (0 : ℝ) 2, ℝ)) (hE : MeasurableSet E)
    (hchord : ∀ p ∈ E, ∃ u : Set.Icc (0 : ℝ) 2,
      u.1 ≤ (a : ℝ) ∧
        p u - (y + u.1 / 2 * (z - y)) ≤ -r) :
    (PathLaws.brownianBridgeLaw (by norm_num : (0 : ℝ) < 2) y z W :
      Measure C(Set.Icc (0 : ℝ) 2, ℝ)) E ≤
      ENNReal.ofReal (8 * Real.exp (-r ^ 2 / (2 * (a : ℝ)))) := by
  have ha2 : a < (2 : ℝ≥0) := by exact_mod_cast (show (a : ℝ) < 2 by linarith)
  let F : Set C(Set.Icc (0 : ℝ) 2, ℝ) :=
    {p | ∃ u : Set.Icc (0 : ℝ) 2, u.1 ≤ (a : ℝ) ∧
      p u ≤ -r}
  have hF : MeasurableSet F := by
    simpa only [F, Set.mem_ofPred_eq, add_zero] using measurableSet_guarded_fall
      {u : Set.Icc (0 : ℝ) 2 | u.1 ≤ (a : ℝ)}
      (isClosed_le continuous_subtype_val continuous_const)
      (fun _ => 0) continuous_const (-r)
  -- Remove the affine chord using the same centered Brownian path.
  have hcompare :
      (PathLaws.brownianBridgeLaw (by norm_num : (0 : ℝ) < 2) y z W :
        Measure C(Set.Icc (0 : ℝ) 2, ℝ)) E ≤
      (PathLaws.brownianBridgeLaw (by norm_num : (0 : ℝ) < 2) 0 0 W :
        Measure C(Set.Icc (0 : ℝ) 2, ℝ)) F := by
    change (W : Measure C(ℝ≥0, ℝ)).map _ E ≤
      (W : Measure C(ℝ≥0, ℝ)).map _ F
    rw [Measure.map_apply (PathLaws.measurable_brownianBridgePath _ y z) hE,
      Measure.map_apply (PathLaws.measurable_brownianBridgePath _ 0 0) hF]
    apply measure_mono
    intro w hw
    obtain ⟨u, hu, hfall⟩ := hchord _ hw
    refine ⟨u, hu, ?_⟩
    change w ⟨u.1 - 0, _⟩ - (u.1 - 0) / (2 - 0) * w ⟨2 - 0, _⟩ +
      0 + (u.1 - 0) / (2 - 0) * (0 - 0) ≤ _
    change w ⟨u.1 - 0, _⟩ - (u.1 - 0) / (2 - 0) * w ⟨2 - 0, _⟩ +
      y + (u.1 - 0) / (2 - 0) * (z - y) -
        (y + u.1 / 2 * (z - y)) ≤ _ at hfall
    simp only [sub_zero, mul_zero, add_zero] at hfall ⊢
    linarith only [hfall]
  -- Identify the event with the short-prefix fall.
  have hprefix : F = {p | ∃ u : Set.Icc (0 : ℝ) (a : ℝ),
      PathLaws.prefixPath ha2.le p u ≤ -r} := by
    ext p
    constructor
    · rintro ⟨u, hu, hv⟩
      exact ⟨⟨u.1, u.2.1, hu⟩, hv⟩
    · rintro ⟨u, hu⟩
      exact ⟨⟨u.1, u.2.1, u.2.2.trans (by exact_mod_cast ha2.le)⟩, u.2.2, hu⟩
  -- Apply the duration-two estimate and bound its prefactor.
  have hbound := PathLaws.BrownianBridgeGibbs.brownianBridge_fall_le
    W hW 2 a (by norm_num) ha2 ha r hr
  rw [← hprefix] at hbound
  norm_num only [NNReal.coe_ofNat] at hbound
  have hratio : (2 : ℝ) / ((2 - a : ℝ≥0) : ℝ) ≤ 4 := by
    rw [NNReal.coe_sub ha2.le, NNReal.coe_ofNat, div_le_iff₀]
    · linarith only [ha1]
    · linarith only [ha1]
  have hsqrt : Real.sqrt ((2 : ℝ) / ((2 - a : ℝ≥0) : ℝ)) ≤ 2 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by norm_num at hratio ⊢; exact hratio)
  apply hcompare.trans (hbound.trans _)
  apply ENNReal.ofReal_le_ofReal
  gcongr
  linarith only [hsqrt]

-- Specialize the common prefix estimate to the two thresholds used below.
private theorem bridge_fall_of_chord_le
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)))
    (a : ℝ≥0) (ha : 0 < a) (haSmall : (a : ℝ) ≤ 1 / 100)
    (s : ℝ) (hs : 4 ≤ s) (y z : ℝ)
    (E : Set C(Set.Icc (0 : ℝ) 2, ℝ)) (hE : MeasurableSet E)
    (hchord : ∀ p ∈ E, ∃ u : Set.Icc (0 : ℝ) 2, u.1 ≤ (a : ℝ) ∧
      p u - (y + u.1 / 2 * (z - y)) ≤ -s * Real.sqrt (a : ℝ) / 4) :
    (PathLaws.brownianBridgeLaw (by norm_num : (0 : ℝ) < 2) y z W :
      Measure C(Set.Icc (0 : ℝ) 2, ℝ)) E ≤
      ENNReal.ofReal (8 * Real.exp (-(s ^ 2) / 32)) := by
  have hr : 0 < s * Real.sqrt (a : ℝ) / 4 := by
    have hapos : (0 : ℝ) < a := ha
    positivity
  have hexponent : -(s * Real.sqrt (a : ℝ) / 4) ^ 2 / (2 * (a : ℝ)) =
      -(s ^ 2) / 32 := by
    rw [div_pow, mul_pow, Real.sq_sqrt a.coe_nonneg]
    field_simp [ne_of_gt (show (0 : ℝ) < a from ha)]
    ring
  -- Substitute the quarter-scale threshold into the shared estimate.
  simpa only [hexponent] using bridge_fall_of_chord_general_le W hW a ha
    (by linarith : (a : ℝ) ≤ 1) _ hr y z E hE (by simpa only [neg_div, neg_mul] using hchord)

-- Specialize the common prefix estimate to the two thresholds used below.
private theorem bridge_full_width_fall_of_chord_le
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)))
    (a : ℝ≥0) (ha : 0 < a) (haSmall : (a : ℝ) ≤ 1)
    (s : ℝ) (hs : 32 ≤ s) (y z : ℝ)
    (E : Set C(Set.Icc (0 : ℝ) 2, ℝ)) (hE : MeasurableSet E)
    (hchord : ∀ p ∈ E, ∃ u : Set.Icc (0 : ℝ) 2, u.1 ≤ (a : ℝ) ∧
      p u - (y + u.1 / 2 * (z - y)) ≤ -s * Real.sqrt (a : ℝ) / 32) :
    (PathLaws.brownianBridgeLaw (by norm_num : (0 : ℝ) < 2) y z W :
      Measure C(Set.Icc (0 : ℝ) 2, ℝ)) E ≤
      ENNReal.ofReal (8 * Real.exp (-(s ^ 2) / 2048)) := by
  have hr : 0 < s * Real.sqrt (a : ℝ) / 32 := by
    have hapos : (0 : ℝ) < a := ha
    positivity
  have hexponent : -(s * Real.sqrt (a : ℝ) / 32) ^ 2 / (2 * (a : ℝ)) =
      -(s ^ 2) / 2048 := by
    rw [div_pow, mul_pow, Real.sq_sqrt a.coe_nonneg]
    field_simp [ne_of_gt (show (0 : ℝ) < a from ha)]
    ring
  -- Substitute the one-thirty-second-scale threshold into the shared estimate.
  simpa only [hexponent] using bridge_fall_of_chord_general_le W hW a ha
    (by linarith : (a : ℝ) ≤ 1) _ hr y z E hE (by simpa only [neg_div, neg_mul] using hchord)

/-- CGH `p.locreg`, forward fall comparison on `[0,2]` under the free bridge
law. The event has half the source threshold and thus contains its downward
event; deterministic first-curve domination supplies the later transfer. -/
theorem cgh_free_bridge_forward_fall_le
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)))
    (a : ℝ≥0) (ha : 0 < a) (haSmall : (a : ℝ) ≤ 1 / 100)
    (s y z : ℝ) (hs : 4 ≤ s) (hy : y ≤ s / 4) (hz : -s / 4 ≤ z + 2) :
    (PathLaws.brownianBridgeLaw (s := 0) (t := 2) (by norm_num) y z W :
        Measure C(Set.Icc (0 : ℝ) 2, ℝ))
      {p | ∃ u : Set.Icc (0 : ℝ) 2, u.1 ≤ (a : ℝ) ∧
        p u + u.1 ^ 2 / 2 ≤ y - s * Real.sqrt (a : ℝ) / 2} ≤
      ENNReal.ofReal (8 * Real.exp (-(s ^ 2) / 32)) := by
  have hE := measurableSet_guarded_fall
    {u : Set.Icc (0 : ℝ) 2 | u.1 ≤ (a : ℝ)}
    (isClosed_le continuous_subtype_val continuous_const)
    (fun u => u.1 ^ 2 / 2) (by fun_prop) (y - s * Real.sqrt (a : ℝ) / 2)
  apply bridge_fall_of_chord_le W hW a ha haSmall s hs y z _ hE
  rintro p ⟨u, hu, hfall⟩
  refine ⟨u, hu, ?_⟩
  -- The endpoint guards bound the chord loss by s*u/2.
  have hends : y - z ≤ s := by linarith only [hy, hz, hs]
  have hchord : -s * u.1 / 2 ≤ u.1 / 2 * (z - y) := by
    nlinarith only [mul_le_mul_of_nonneg_right hends (div_nonneg u.2.1 (by norm_num : (0 : ℝ) ≤ 2))]
  -- Small width leaves a quarter-threshold for the centered noise.
  have hwidth : s * u.1 ≤ s * Real.sqrt (a : ℝ) / 2 := by
    have hh := hu.trans (small_le_half_sqrt a haSmall)
    nlinarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ s by linarith only [hs])]
  nlinarith only [hfall, hchord, hwidth, sq_nonneg u.1]

-- Translate and reverse a corrected fall event at an arbitrary level.
private theorem reverse_bridge_fall_eq
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)))
    (a : ℝ≥0) (y z b : ℝ) :
    (PathLaws.brownianBridgeLaw (by linarith only : (a : ℝ) - 2 < (a : ℝ)) y z W :
      Measure C(Set.Icc ((a : ℝ) - 2) (a : ℝ), ℝ))
      {p | ∃ u : Set.Icc ((a : ℝ) - 2) (a : ℝ), 0 ≤ u.1 ∧ p u + u.1 ^ 2 / 2 ≤ b} =
    (PathLaws.brownianBridgeLaw (by norm_num : (0 : ℝ) < 2) z y W :
      Measure C(Set.Icc (0 : ℝ) 2, ℝ))
      {p | ∃ r : Set.Icc (0 : ℝ) 2, r.1 ≤ (a : ℝ) ∧
        p r + ((a : ℝ) - r.1) ^ 2 / 2 ≤ b} := by
  let E : Set C(Set.Icc (0 : ℝ) 2, ℝ) :=
    {p | ∃ r : Set.Icc (0 : ℝ) 2, r.1 ≤ (a : ℝ) ∧
      p r + ((a : ℝ) - r.1) ^ 2 / 2 ≤
        b}
  have hE : MeasurableSet E := measurableSet_guarded_fall
    {r : Set.Icc (0 : ℝ) 2 | r.1 ≤ (a : ℝ)}
    (isClosed_le continuous_subtype_val continuous_const)
    (fun r => ((a : ℝ) - r.1) ^ 2 / 2) (by fun_prop) _
  have hB := measurableSet_guarded_fall
    {u : Set.Icc ((a : ℝ) - 2) (a : ℝ) | 0 ≤ u.1}
    (isClosed_le continuous_const continuous_subtype_val)
    (fun u => u.1 ^ 2 / 2) (by fun_prop) b
  change MeasurableSet {p : C(Set.Icc ((a : ℝ) - 2) (a : ℝ), ℝ) |
    ∃ u, 0 ≤ u.1 ∧ p u + u.1 ^ 2 / 2 ≤
      b} at hB
  -- The accepted reverse-law pushforward swaps the endpoint values.
  have hR : Measurable (PathLaws.reverseIntervalPath 0 2) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    exact ContinuousMap.measurable_eval _
  have hscale : PathLaws.scaledPathLaw 1 W = W := by
    apply ProbabilityMeasure.toMeasure_injective
    change (W : Measure C(ℝ≥0, ℝ)).map (fun w => Real.sqrt (1 : ℝ≥0) • w) = _
    simp only [NNReal.coe_one, Real.sqrt_one, one_smul]
    exact Measure.map_id
  have hrev := PathLaws.map_reverseIntervalPath_brownianBridgeLaw_provider
    W hW 1 2 (by norm_num) y z
  rw [hscale] at hrev
  change (PathLaws.brownianBridgeLaw (by norm_num : (0 : ℝ) < 2) y z W :
    Measure C(Set.Icc (0 : ℝ) 2, ℝ)).map (PathLaws.reverseIntervalPath 0 2) =
    (PathLaws.brownianBridgeLaw (by norm_num : (0 : ℝ) < 2) z y W :
      Measure C(Set.Icc (0 : ℝ) 2, ℝ)) at hrev
  -- Translate to [0,2] using the literal elapsed time and duration, then reverse.
  have heval (w : C(ℝ≥0, ℝ)) (u : Set.Icc ((a : ℝ) - 2) (a : ℝ))
      (r : Set.Icc (0 : ℝ) 2) (hr : r.1 = (a : ℝ) - u.1) :
      PathLaws.brownianBridgePath (by linarith only : (a : ℝ) - 2 < (a : ℝ)) y z w u =
      PathLaws.reverseIntervalPath 0 2
        (PathLaws.brownianBridgePath (by norm_num : (0 : ℝ) < 2) y z w) r := by
    have ht : (a : ℝ) - ((a : ℝ) - 2) = 2 - 0 := by ring
    have hu : u.1 - ((a : ℝ) - 2) = (0 + 2 - r.1) - 0 := by rw [hr]; ring
    change w ⟨u.1 - ((a : ℝ) - 2), _⟩ -
      (u.1 - ((a : ℝ) - 2)) / ((a : ℝ) - ((a : ℝ) - 2)) *
        w ⟨(a : ℝ) - ((a : ℝ) - 2), _⟩ + y +
      (u.1 - ((a : ℝ) - 2)) / ((a : ℝ) - ((a : ℝ) - 2)) * (z - y) = _
    simp only [PathLaws.reverseIntervalPath, PathLaws.brownianBridgePath,
      ContinuousMap.coe_mk, hu, ht]
    rfl
  -- The reflected time identifies the two fall events under that law.
  have htranslate :
      (PathLaws.brownianBridgeLaw (by linarith only : (a : ℝ) - 2 < (a : ℝ)) y z W :
        Measure C(Set.Icc ((a : ℝ) - 2) (a : ℝ), ℝ))
        {p | ∃ u : Set.Icc ((a : ℝ) - 2) (a : ℝ), 0 ≤ u.1 ∧
          p u + u.1 ^ 2 / 2 ≤ b} =
      (PathLaws.brownianBridgeLaw (by norm_num : (0 : ℝ) < 2) z y W :
        Measure C(Set.Icc (0 : ℝ) 2, ℝ)) E := by
    rw [← hrev, Measure.map_apply hR hE]
    change (W : Measure C(ℝ≥0, ℝ)).map _ _ = (W : Measure C(ℝ≥0, ℝ)).map _ _
    rw [Measure.map_apply (PathLaws.measurable_brownianBridgePath _ y z) hB,
      Measure.map_apply (PathLaws.measurable_brownianBridgePath _ y z) (hR hE)]
    congr 1
    ext w
    constructor
    · rintro ⟨u, hu, hfall⟩
      let r : Set.Icc (0 : ℝ) 2 :=
        ⟨(a : ℝ) - u.1, by constructor <;> linarith [u.2.1, u.2.2]⟩
      refine ⟨r, by dsimp [r]; linarith only [hu], ?_⟩
      have hv := heval w u r rfl
      have ht : (a : ℝ) - r.1 = u.1 := by dsimp [r]; ring
      change _ + ((a : ℝ) - r.1) ^ 2 / 2 ≤ _
      rw [ht, ← hv]
      exact hfall
    · rintro ⟨r, hr, hfall⟩
      let u : Set.Icc ((a : ℝ) - 2) (a : ℝ) :=
        ⟨(a : ℝ) - r.1, by constructor <;> linarith [r.2.1, r.2.2]⟩
      refine ⟨u, by dsimp [u]; linarith only [hr], ?_⟩
      rw [heval w u r (by dsimp [u]; ring)]
      exact hfall
  exact htranslate

/-- CGH `p.locreg`, reverse fall comparison on `[a-2,a]` under the free
bridge law. This half-threshold event contains the reversed downward event
and includes the terminal increment needed in the corrected first-hit rise
comparison. Arbitrary-center transfer is separate, via spatial stationarity. -/
theorem cgh_free_bridge_reverse_fall_le
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)))
    (a : ℝ≥0) (ha : 0 < a) (haSmall : (a : ℝ) ≤ 1 / 100)
    (s y z : ℝ) (hs : 4 ≤ s)
    (hy : y + ((a : ℝ) - 2) ^ 2 / 2 ≥ -s / 4)
    (hz : z + (a : ℝ) ^ 2 / 2 ≤ s / 4) :
    (PathLaws.brownianBridgeLaw (s := (a : ℝ) - 2) (t := (a : ℝ))
        (by linarith only) y z W : Measure C(Set.Icc ((a : ℝ) - 2) (a : ℝ), ℝ))
      {p | ∃ u : Set.Icc ((a : ℝ) - 2) (a : ℝ), 0 ≤ u.1 ∧
        p u + u.1 ^ 2 / 2 ≤ z + (a : ℝ) ^ 2 / 2 - s * Real.sqrt (a : ℝ) / 2} ≤
      ENNReal.ofReal (8 * Real.exp (-(s ^ 2) / 32)) := by
  let E : Set C(Set.Icc (0 : ℝ) 2, ℝ) :=
    {p | ∃ r : Set.Icc (0 : ℝ) 2, r.1 ≤ (a : ℝ) ∧
      p r + ((a : ℝ) - r.1) ^ 2 / 2 ≤
        z + (a : ℝ) ^ 2 / 2 - s * Real.sqrt (a : ℝ) / 2}
  have hE : MeasurableSet E := measurableSet_guarded_fall
    {r : Set.Icc (0 : ℝ) 2 | r.1 ≤ (a : ℝ)}
    (isClosed_le continuous_subtype_val continuous_const)
    (fun r => ((a : ℝ) - r.1) ^ 2 / 2) (by fun_prop) _
  -- Transfer the event through the shared reverse bridge law.
  rw [reverse_bridge_fall_eq W hW a y z]
  apply bridge_fall_of_chord_le W hW a ha haSmall s hs z y E hE
  rintro p ⟨r, hr, hfall⟩
  refine ⟨r, hr, ?_⟩
  -- The corrected chord is the chord of the corrected endpoints plus -r+r²/2.
  have hends : -(s / 2) ≤
      (y + ((a : ℝ) - 2) ^ 2 / 2) - (z + (a : ℝ) ^ 2 / 2) := by
    linarith only [hy, hz]
  have hmul := mul_le_mul_of_nonneg_right hends (div_nonneg r.2.1 (by norm_num : (0 : ℝ) ≤ 2))
  have hchord : -s * r.1 / 2 ≤
      r.1 / 2 * (y - z) + ((a : ℝ) - r.1) ^ 2 / 2 - (a : ℝ) ^ 2 / 2 := by
    have hs4 := mul_nonneg (show 0 ≤ s - 4 by linarith only [hs]) r.2.1
    nlinarith only [hmul, hs4, sq_nonneg r.1]
  have hwidth : s * r.1 ≤ s * Real.sqrt (a : ℝ) / 2 := by
    have hh := hr.trans (small_le_half_sqrt a haSmall)
    nlinarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ s by linarith only [hs])]
  nlinarith only [hfall, hchord, hwidth]

/-- CGH `p.locreg` full-width forward fall bound, using
`cgh_full_width_forward_chord` and `brownianBridge_fall_le`. -/
theorem cgh_free_bridge_forward_full_width_fall_le
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)))
    (a : ℝ≥0) (ha : 0 < a) (haSmall : (a : ℝ) ≤ 1)
    (s y z : ℝ) (hs : 32 ≤ s) (hy : y ≤ s / 4) (hz : -s / 4 ≤ z + 2) :
    (PathLaws.brownianBridgeLaw (s := 0) (t := 2) (by norm_num) y z W :
        Measure C(Set.Icc (0 : ℝ) 2, ℝ))
      {p | ∃ u : Set.Icc (0 : ℝ) 2, u.1 ≤ (a : ℝ) ∧
        p u + u.1 ^ 2 / 2 ≤ y - 3 * s * Real.sqrt (a : ℝ) / 8} ≤
      ENNReal.ofReal (8 * Real.exp (-(s ^ 2) / 2048)) := by
  have hE := measurableSet_guarded_fall
    {u : Set.Icc (0 : ℝ) 2 | u.1 ≤ (a : ℝ)}
    (isClosed_le continuous_subtype_val continuous_const)
    (fun u => u.1 ^ 2 / 2) (by fun_prop) (y - 3 * s * Real.sqrt (a : ℝ) / 8)
  apply bridge_full_width_fall_of_chord_le W hW a ha haSmall s hs y z _ hE
  rintro p ⟨u, hu, hfall⟩
  refine ⟨u, hu, ?_⟩
  -- The corrected chord bounds the free bridge mean from below.
  have hc := cgh_full_width_forward_chord (a : ℝ) u.1 s y (by exact_mod_cast ha) haSmall u.2.1 hu hs hy
  have hm := mul_le_mul_of_nonneg_left hz (div_nonneg u.2.1 (by norm_num : (0 : ℝ) ≤ 2))
  nlinarith [hc, hm]

/-- CGH `p.locreg` full-width reverse fall bound, using
`cgh_full_width_reverse_chord` and the reverse bridge path law. -/
theorem cgh_free_bridge_reverse_full_width_fall_le
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)))
    (a : ℝ≥0) (ha : 0 < a) (haSmall : (a : ℝ) ≤ 1)
    (s y z : ℝ) (hs : 32 ≤ s)
    (hy : y + ((a : ℝ) - 2) ^ 2 / 2 ≥ -s / 4)
    (hz : z + (a : ℝ) ^ 2 / 2 ≤ s / 4) :
    (PathLaws.brownianBridgeLaw (s := (a : ℝ) - 2) (t := (a : ℝ))
        (by linarith only) y z W : Measure C(Set.Icc ((a : ℝ) - 2) (a : ℝ), ℝ))
      {p | ∃ u : Set.Icc ((a : ℝ) - 2) (a : ℝ), 0 ≤ u.1 ∧
        p u + u.1 ^ 2 / 2 ≤ z + (a : ℝ) ^ 2 / 2 - 3 * s * Real.sqrt (a : ℝ) / 8} ≤
      ENNReal.ofReal (8 * Real.exp (-(s ^ 2) / 2048)) := by
  let E : Set C(Set.Icc (0 : ℝ) 2, ℝ) :=
    {p | ∃ r : Set.Icc (0 : ℝ) 2, r.1 ≤ (a : ℝ) ∧
      p r + ((a : ℝ) - r.1) ^ 2 / 2 ≤
        z + (a : ℝ) ^ 2 / 2 - 3 * s * Real.sqrt (a : ℝ) / 8}
  have hE : MeasurableSet E := measurableSet_guarded_fall
    {r : Set.Icc (0 : ℝ) 2 | r.1 ≤ (a : ℝ)}
    (isClosed_le continuous_subtype_val continuous_const)
    (fun r => ((a : ℝ) - r.1) ^ 2 / 2) (by fun_prop) _
  -- Transfer the event through the shared reverse bridge law.
  rw [reverse_bridge_fall_eq W hW a y z]
  apply bridge_full_width_fall_of_chord_le W hW a ha haSmall s hs z y E hE
  rintro p ⟨r, hr, hfall⟩
  refine ⟨r, hr, ?_⟩
  -- Apply the reverse corrected chord at the reflected point.
  have hc := cgh_full_width_reverse_chord (a : ℝ) ((a : ℝ) - r.1) s
    (z + (a : ℝ) ^ 2 / 2) (by exact_mod_cast ha) haSmall (by linarith)
    (by linarith [r.2.1]) hs hz
  have hm := mul_le_mul_of_nonneg_left hy (div_nonneg r.2.1 (by norm_num : (0 : ℝ) ≤ 2))
  nlinarith [hc, hm]

end KPZErgodicity
