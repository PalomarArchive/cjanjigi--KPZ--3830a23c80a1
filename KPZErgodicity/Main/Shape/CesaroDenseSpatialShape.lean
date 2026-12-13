module

public import KPZErgodicity.Main.Busemann.CesaroDenseSpatialLaw
public import KPZErgodicity.Main.Busemann.CesaroLimitTranslation
public import KPZErgodicity.Frozen.Main.CocycleDrift.IsCesaroLimitLaw
public import PathLaws.Brownian.MeasureTransport
public import KPZErgodicity.Main.Shape.GreenGridCellBorelCantelli

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- Under `is_cesaro_limit_law`, the centered dense-slope spatial section has
its literal Brownian increment path law, by `cesaro_limit_map_futurePair` and
`extended_dense_slope_spatial_brownian_law` (KE39, lm:Bus54). -/
theorem cesaro_dense_centered_spatial_law
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (hconstructed : is_cesaro_limit_law P BM D Z ν) (t : ℝ) (l : D) :
    @IdentDistrib (ExtendedSpace HermiteSobolev.HDual D) C(ℝ, ℝ) C(ℝ, ℝ)
      (extendedSigma ν) inferInstance inferInstance
      (fun p => ⟨fun x => extendedBusemann p l ((t, 0), (t, x)) - (l : ℝ) * x,
        by fun_prop⟩)
      (fun B => ⟨fun x => B x - B 0, by fun_prop⟩)
      (extendedProbability ν) BM := by
  obtain ⟨U, hreadout, hkernel, hU, Sseq, hprob, hS, hweak⟩ := hconstructed
  let : IsProbabilityMeasure ν := hprob
  let : IsProbabilityMeasure P.1 := P.property.1
  let : PolishSpace HermiteSobolev.HDual := HermiteSobolev.polishSpace_HDual
  -- Identify all future pairs from the terminal-start marginal and restart law.
  have hlaw (T S : ℝ) (hST : S ≤ T) (a : D) :
      IdentDistrib (extendedFuturePair Z T a)
        (fun p : BrownianStartSample HermiteSobolev.HDual =>
          (brownianFutureGreen (Z p.1) T, finiteStartIncrements S T hST (U (S, a) p)))
        ν (P.1.prod BM) := by
    have heq := cesaro_limit_map_futurePair ι P W hW Z hZ BM hBM D T U hU
      (hreadout T) (hkernel T) ν Sseq hS (hweak T) a
    have hj := finite_start_joint_future_law_provider P.1 W hW Z hZ BM hBM a S T hST
      (fun p => U (S, a) p) (fun p => U (T, a) p) (hU S a) (hU T a)
    let : LocallyCompactSpace (Set.Ici T) := isClosed_Ici.locallyCompactSpace
    have hc := continuous_extendedFutureRestriction D T
    have hg : Measurable (fun ω => brownianFutureGreen (Z ω) T) :=
      (measurable_futureGreen_noiseSigma P.1 W Z hZ T).mono
        (GreensCDRP.noiseSigma_le P.1 W hW.1 _ _ _) le_rfl
    have hm : Measurable (extendedFuturePair Z T a) :=
      (hg.comp measurable_fst).prodMk (((measurable_pi_apply a).comp measurable_snd).comp hc.measurable)
    exact (IdentDistrib.mk hm.aemeasurable hj.aemeasurable_snd heq).trans hj.symm
  -- Project the two-dimensional increment law and subtract the deterministic drift.
  let F : C(ℝ × ℝ, ℝ) → C(ℝ, ℝ) := fun f =>
    ⟨fun x => f (0, x) - (l : ℝ) * x, by fun_prop⟩
  have hF : Measurable F := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro x
    change Measurable (fun f : C(ℝ × ℝ, ℝ) => f (0, x) - (l : ℝ) * x)
    exact (ContinuousMap.measurable_eval (0, x)).sub measurable_const
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  have h := (extended_dense_slope_spatial_brownian_law ι P W hW Z hZ BM hBM
    D U hU ν hlaw t l).comp hF
  convert h using 1 <;> ext p x <;> simp [F, brownianSpatialIncrements]

/-- The centered dense spatial section is a standard two-sided Brownian path,
by `cesaro_dense_centered_spatial_law` and the Brownian path-law transport
(KE39, lm:Bus54). -/
theorem cesaro_dense_centered_spatial_brownian
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (hconstructed : is_cesaro_limit_law P BM D Z ν) (t : ℝ) (l : D) :
    @PathLaws.IsTwoSidedBrownianReal (ExtendedSpace HermiteSobolev.HDual D)
      (extendedSigma ν)
      (fun p => ⟨fun x => extendedBusemann p l ((t, 0), (t, x)) - (l : ℝ) * x,
        by fun_prop⟩) (extendedProbability ν) := by
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  -- A standard two-sided Brownian path starts at zero almost surely.
  have hb := (PathLaws.isTwoSidedBrownianReal_iff_drift_one_zero_provider BM (fun B => B)).mpr hBM
  have hz : ∀ᵐ B ∂BM, B 0 = 0 := hb.1.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have hc : PathLaws.IsTwoSidedBrownianReal
      (fun B : C(ℝ, ℝ) => ⟨fun x => B x - B 0, by fun_prop⟩) BM := by
    apply hb.congr_paths
    filter_upwards [hz] with B hB
    ext x
    simp only [ContinuousMap.coe_mk, hB, sub_zero]
  -- Transfer the centered path law to the completed Cesàro probability space.
  exact hc.of_identDistrib (cesaro_dense_centered_spatial_law
    ι P W hW Z hZ BM hBM D ν hconstructed t l).symm

/-- The centered spatial window has the two-half Brownian maximal tail, uniformly
in the deterministic time, by `cesaro_dense_centered_spatial_brownian` and
`PathLaws.brownian_abs_max_tail_le_provider` (KE39, lm:Bus54). -/
theorem cesaro_dense_spatial_window_tail
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (hconstructed : is_cesaro_limit_law P BM D Z ν) (t : ℝ) (l : D)
    (R : ℝ≥0) (hR : 0 < R) (a : ℝ) (ha : 0 < a) :
    extendedProbability ν {p | ∃ x : ℝ, |x| ≤ R ∧
        a ≤ |extendedBusemann p l ((t, 0), (t, x)) - (l : ℝ) * x|} ≤
      ENNReal.ofReal (8 * Real.exp (-(a ^ 2) / (2 * (R : ℝ)))) := by
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  have hprob : IsProbabilityMeasure ν := by
    obtain ⟨_, _, _, _, _, hp, _, _⟩ := hconstructed
    exact hp
  let : IsProbabilityMeasure ν := hprob
  let : IsProbabilityMeasure (extendedProbability ν) :=
    ⟨(Measure.completion_apply ν Set.univ).trans measure_univ⟩
  let B (p : ExtendedSpace HermiteSobolev.HDual D) : C(ℝ, ℝ) :=
    ⟨fun x => extendedBusemann p l ((t, 0), (t, x)) - (l : ℝ) * x, by fun_prop⟩
  let Bp (p : ExtendedSpace HermiteSobolev.HDual D) : C(ℝ≥0, ℝ) :=
    ⟨fun u => B p (u : ℝ), (B p).continuous.comp NNReal.continuous_coe⟩
  let Bm (p : ExtendedSpace HermiteSobolev.HDual D) : C(ℝ≥0, ℝ) :=
    ⟨fun u => B p (-(u : ℝ)), (B p).continuous.comp NNReal.continuous_coe.neg⟩
  have hB := cesaro_dense_centered_spatial_brownian ι P W hW Z hZ BM hBM D ν hconstructed t l
  have hp := PathLaws.brownian_abs_max_tail_le_provider (extendedProbability ν) Bp hB.1 R hR a ha
  have hm := PathLaws.brownian_abs_max_tail_le_provider (extendedProbability ν) Bm hB.2.1 R hR a ha
  -- Every point is on one of the two half-paths, each bounded by its maximum.
  calc
    _ ≤ extendedProbability ν ({p | a ≤ PathLaws.pathAbsMax R (Bp p)} ∪
        {p | a ≤ PathLaws.pathAbsMax R (Bm p)}) := by
      apply measure_mono
      rintro p ⟨x, hx, hax⟩
      by_cases hx0 : 0 ≤ x
      · left
        let u : ℝ≥0 := ⟨x, hx0⟩
        have hu : u ≤ R := by exact_mod_cast (by simpa only [abs_of_nonneg hx0] using hx : x ≤ (R : ℝ))
        exact hax.trans ((PathLaws.pathAbsMax_le_iff_provider R (Bp p) _).1 le_rfl u hu)
      · right
        have hx0' : x ≤ 0 := le_of_not_ge hx0
        let u : ℝ≥0 := ⟨-x, neg_nonneg.mpr hx0'⟩
        have hu : u ≤ R := by exact_mod_cast (by simpa only [abs_of_nonpos hx0'] using hx : -x ≤ (R : ℝ))
        have hval := (PathLaws.pathAbsMax_le_iff_provider R (Bm p) _).1 le_rfl u hu
        have hval' : |extendedBusemann p l ((t, 0), (t, x)) - (l : ℝ) * x| ≤
            PathLaws.pathAbsMax R (Bm p) := by
          change |extendedBusemann p l ((t, 0), (t, -(-x))) - (l : ℝ) * (-(-x))| ≤
            PathLaws.pathAbsMax R (Bm p) at hval
          simpa only [neg_neg] using hval
        exact hax.trans hval'
    _ ≤ _ := (measure_union_le _ _).trans (by
      calc
        _ ≤ ENNReal.ofReal (4 * Real.exp (-(a ^ 2) / (2 * (R : ℝ)))) +
            ENNReal.ofReal (4 * Real.exp (-(a ^ 2) / (2 * (R : ℝ)))) := add_le_add hp hm
        _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring)

/-- For a fixed dense slope, integer box radius, and positive tolerance, the
uniform window tail is summable over the time slices by
`green_grid_finite_events_eventually` (KE39, lm:Bus54). -/
theorem cesaro_dense_integer_box_eventually
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (hconstructed : is_cesaro_limit_law P BM D Z ν) (l : D)
    (C : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ p ∂extendedProbability ν, ∃ N : ℕ, ∀ n : ℕ+, N ≤ (n : ℕ) →
      ∀ t : ℤ, t ∈ anchorIntegers (C + 1) n → ∀ x : ℝ,
        |x| ≤ ((C + 1 : ℕ) : ℝ) * (n : ℝ) →
        |extendedBusemann p l (((t : ℝ), 0), ((t : ℝ), x)) - (l : ℝ) * x| <
          ε * (n : ℝ) := by
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  let I (n : ℕ+) : Set ℤ := ↑(anchorIntegers (C + 1) n)
  let E (n : ℕ+) (t : I n) : Set (ExtendedSpace HermiteSobolev.HDual D) :=
    {p | ∃ x : ℝ, |x| ≤ ((C + 1 : ℕ) : ℝ) * (n : ℝ) ∧
      ε * (n : ℝ) ≤ |extendedBusemann p l (((t.1 : ℝ), 0), ((t.1 : ℝ), x)) - (l : ℝ) * x|}
  let b : ℝ := ε ^ 2 / (2 * ((C + 1 : ℕ) : ℝ))
  have hb : 0 < b := by dsimp [b]; positivity
  -- The number of integer times in the symmetric box is linear in n.
  have hcount (n : ℕ+) : (I n).encard ≤ ((2 * (C + 1) + 1) * (n : ℕ) ^ 1 : ℕ) := by
    rw [show I n = ↑(anchorIntegers (C + 1) n) from rfl,
      Set.encard_coe_eq_coe_finsetCard]
    have hn : 1 ≤ (n : ℕ) := n.pos
    have hc : (anchorIntegers (C + 1) n).card ≤ (2 * (C + 1) + 1) * (n : ℕ) := by
      simp only [anchorIntegers, Int.card_Icc]
      have he : ((((C + 1) * (n : ℕ) : ℕ) : ℤ) + 1 -
          -(((C + 1) * (n : ℕ) : ℕ) : ℤ)) =
          ((2 * (C + 1) * (n : ℕ) + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [he, Int.toNat_natCast]
      nlinarith only [hn]
    simpa only [pow_one] using (show (↑(anchorIntegers (C + 1) n).card : ℕ∞) ≤
      ↑((2 * (C + 1) + 1) * (n : ℕ)) by exact_mod_cast hc)
  -- The Gaussian exponent simplifies to a fixed positive multiple of n.
  have htail (n : ℕ+) (_ : 1 ≤ (n : ℕ)) (t : I n) :
      extendedProbability ν (E n t) ≤ ENNReal.ofReal (8 * Real.exp (-b * (n : ℝ))) := by
    let R : ℝ≥0 := ⟨((C + 1 : ℕ) : ℝ) * (n : ℝ), by positivity⟩
    have hR : 0 < R := by
      apply NNReal.coe_pos.mp
      change 0 < ((C + 1 : ℕ) : ℝ) * (n : ℝ)
      positivity
    have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
    have hC : (0 : ℝ) < ((C + 1 : ℕ) : ℝ) := by positivity
    have ht := cesaro_dense_spatial_window_tail ι P W hW Z hZ BM hBM D ν hconstructed
      (t.1 : ℝ) l R hR (ε * (n : ℝ)) (mul_pos hε hn)
    have he : -(ε * (n : ℝ)) ^ 2 / (2 * (R : ℝ)) = -b * (n : ℝ) := by
      change -(ε * (n : ℝ)) ^ 2 / (2 * (((C + 1 : ℕ) : ℝ) * (n : ℝ))) =
        -(ε ^ 2 / (2 * ((C + 1 : ℕ) : ℝ))) * (n : ℝ)
      field_simp
    change extendedProbability ν (E n t) ≤
      ENNReal.ofReal (8 * Real.exp (-(ε * (n : ℝ)) ^ 2 / (2 * (R : ℝ)))) at ht
    rw [he] at ht
    exact ht
  -- Borel–Cantelli removes the exceptional windows simultaneously at each scale.
  have he := green_grid_finite_events_eventually (extendedProbability ν) I E
    (2 * (C + 1) + 1) 1 8 b hb hcount 1 le_rfl htail
  filter_upwards [he] with p hp
  obtain ⟨N, hN⟩ := hp
  refine ⟨N, fun n hn t ht x hx => ?_⟩
  exact lt_of_not_ge (fun h => hN n hn ⟨t, ht⟩ ⟨x, hx, h⟩)

/-- On one event, every dense slope has sublinear centered spatial increments
on all integer time slices in every expanding box. The countable intersection
uses `cesaro_dense_integer_box_eventually` (KE39, lm:Bus54). -/
theorem cesaro_dense_spatial_shape_ae
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (hconstructed : is_cesaro_limit_law P BM D Z ν) :
    ∀ᵐ p ∂extendedProbability ν, ∀ (l : D) (C ε : ℝ), 0 < ε →
      ∃ N : ℕ, ∀ n : ℕ+, N ≤ (n : ℕ) → ∀ t : ℤ,
        |(t : ℝ)| ≤ C * (n : ℝ) → ∀ x : ℝ, |x| ≤ C * (n : ℝ) →
        |extendedBusemann p l (((t : ℝ), 0), ((t : ℝ), x)) - (l : ℝ) * x| <
          ε * (n : ℝ) := by
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  -- Intersect over the countable dense slopes, integer radii, and reciprocal tolerances.
  have hall : ∀ᵐ p ∂extendedProbability ν, ∀ (l : D) (R k : ℕ), ∃ N : ℕ,
      ∀ n : ℕ+, N ≤ (n : ℕ) → ∀ t : ℤ, t ∈ anchorIntegers (R + 1) n →
        ∀ x : ℝ, |x| ≤ ((R + 1 : ℕ) : ℝ) * (n : ℝ) →
        |extendedBusemann p l (((t : ℝ), 0), ((t : ℝ), x)) - (l : ℝ) * x| <
          (1 / ((k : ℝ) + 1)) * (n : ℝ) := by
    apply ae_all_iff.mpr
    intro l
    apply ae_all_iff.mpr
    intro R
    apply ae_all_iff.mpr
    intro k
    exact cesaro_dense_integer_box_eventually ι P W hW Z hZ BM hBM D ν hconstructed l R _ (by positivity)
  filter_upwards [hall] with p hp
  intro l C ε hε
  obtain ⟨R, hR⟩ := exists_nat_gt C
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := hp l R k
  refine ⟨N, fun n hn t ht x hx => ?_⟩
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hR' : C ≤ ((R + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hbox : C * (n : ℝ) ≤ ((R + 1 : ℕ) : ℝ) * (n : ℝ) :=
    mul_le_mul_of_nonneg_right hR' hn0
  have ht' : |(t : ℝ)| ≤ ((R + 1 : ℕ) : ℝ) * (n : ℝ) := ht.trans hbox
  have hmem : t ∈ anchorIntegers (R + 1) n := by
    simp only [anchorIntegers, Finset.mem_Icc]
    have hb := abs_le.mp ht'
    constructor
    · exact_mod_cast hb.1
    · exact_mod_cast hb.2
  -- The larger integer box and smaller tolerance imply the requested estimate.
  exact (hN n hn t hmem x (hx.trans hbox)).trans_le (mul_le_mul_of_nonneg_right hk.le hn0)

end KPZErgodicity

end
