module

public import KPZHorizon.Frozen.OCY.ScalingLimit.ScaledChaosMajorant
public import KPZHorizon.Frozen.OCY.ScalingLimit.ScaledChaosKernel
public import KPZHorizon.OCY.PoissonHeat
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import PathLaws.Poisson.SquaredProduct
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic

/-! Fixed-scale integrability and the central-binomial comparison in H `856`,
with the two ordering constraints of KH-E49. -/

@[expose] public section

open MeasureTheory Filter Topology

namespace KPZHorizon.FixedOrder

/-- H `856`, KH-E49: both endpoint gaps divided by the scale converge to
the real time gap, retaining the two independent endpoint floors. -/
theorem scaling_gap_ratios (s x t y : ℝ) :
    Tendsto (fun N : ℕ+ => ((⌊t * (N : ℝ)⌋ - ⌊s * (N : ℝ)⌋ : ℤ) : ℝ) / (N : ℝ))
      atTop (𝓝 (t - s)) ∧
    Tendsto (fun N : ℕ+ =>
      (ocyBrownianCoordinate N t y - ocyBrownianCoordinate N s x) / (N : ℝ))
      atTop (𝓝 (t - s)) := by
  let d : ℕ+ → ℤ := fun N => ⌊t * (N : ℝ)⌋ - ⌊s * (N : ℝ)⌋
  have hN : Tendsto (fun N : ℕ+ => (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  have hi := tendsto_inv_atTop_zero.comp hN
  -- The two endpoint floor errors are bounded independently of the scale.
  have he : ∀ N : ℕ+, |(d N : ℝ) - (t - s) * (N : ℝ)| ≤ 2 := by
    intro N
    dsimp only [d]
    rw [Int.cast_sub]
    have ht := Int.floor_le (t * (N : ℝ))
    have ht' := Int.lt_floor_add_one (t * (N : ℝ))
    have hs := Int.floor_le (s * (N : ℝ))
    have hs' := Int.lt_floor_add_one (s * (N : ℝ))
    exact abs_le.mpr ⟨by linarith only [ht', hs], by linarith only [ht, hs']⟩
  have he0 : Tendsto (fun N => ((d N : ℝ) - (t - s) * (N : ℝ)) / (N : ℝ))
      atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    apply squeeze_zero (fun _ => abs_nonneg _) (fun N => ?_)
      (by simpa only [mul_zero, div_eq_mul_inv] using hi.const_mul 2)
    rw [abs_div, abs_of_pos (show (0 : ℝ) < N by positivity)]
    exact div_le_div_of_nonneg_right (he N) (by positivity)
  have hd : Tendsto (fun N => (d N : ℝ) / (N : ℝ)) atTop (𝓝 (t - s)) := by
    convert he0.add_const (t - s) using 1
    · ext N; field_simp; ring
    · simp only [zero_add]
  have hb : Tendsto (fun N : ℕ+ =>
      (ocyBrownianCoordinate N t y - ocyBrownianCoordinate N s x) / (N : ℝ))
      atTop (𝓝 (t - s)) := by
    have hh := ((tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hN)).const_mul
      (y - x)).add_const (t - s)
    simp only [mul_zero, zero_add] at hh
    apply hh.congr'
    apply Eventually.of_forall
    intro N
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ N by positivity)
    dsimp only [ocyBrownianCoordinate, Function.comp_apply]
    field_simp
    nlinarith only [congrArg (fun z : ℝ => (y - x) * z) hsq]
  exact ⟨hd, hb⟩

/-- H `856`, KH-E49: strictly ordered times eventually give positive level and
Brownian-coordinate gaps, and the level gap tends to infinity. -/
theorem scaling_gaps (s x t y : ℝ) (hst : s < t) :
    (∀ᶠ N : ℕ+ in atTop,
      0 < ⌊t * (N : ℝ)⌋ - ⌊s * (N : ℝ)⌋ ∧
      0 < ocyBrownianCoordinate N t y - ocyBrownianCoordinate N s x) ∧
    Tendsto (fun N : ℕ+ => (⌊t * (N : ℝ)⌋ - ⌊s * (N : ℝ)⌋).toNat)
      atTop atTop := by
  let d : ℕ+ → ℤ := fun N => ⌊t * (N : ℝ)⌋ - ⌊s * (N : ℝ)⌋
  have hN : Tendsto (fun N : ℕ+ => (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  obtain ⟨hd, hb⟩ := scaling_gap_ratios s x t y
  have hdp : ∀ᶠ N in atTop, 0 < d N := by
    filter_upwards [hd.eventually_const_lt (sub_pos.mpr hst)] with N h
    have hh := (div_pos_iff_of_pos_right (show (0 : ℝ) < N by positivity)).mp h
    exact_mod_cast hh
  have hbp : ∀ᶠ N : ℕ+ in atTop,
      0 < ocyBrownianCoordinate N t y - ocyBrownianCoordinate N s x := by
    filter_upwards [hb.eventually_const_lt (sub_pos.mpr hst)] with N h
    exact (div_pos_iff_of_pos_right (by positivity)).mp h
  refine ⟨hdp.and hbp, ?_⟩
  have hdt : Tendsto (fun N => (d N : ℝ)) atTop atTop := by
    apply (hd.pos_mul_atTop (sub_pos.mpr hst) hN).congr'
    exact Eventually.of_forall fun N => div_mul_cancel₀ _ (by positivity)
  have hnt : Tendsto (fun N => ((d N).toNat : ℝ)) atTop atTop := by
    apply hdt.congr'
    filter_upwards [hdp] with N h
    exact_mod_cast (Int.toNat_of_nonneg h.le).symm
  exact (tendsto_natCast_atTop_iff (R := ℝ)).mp hnt

/-- H `856`, KH-E49: strictly increasing augmented times eventually satisfy
both prelimit ordering constraints. -/
theorem eventually_mem_domain (k : ℕ) (p : ↥GreensCDRP.strictTimeOrderedQuadruples)
    (z : Fin k → ℝ × ℝ)
    (ho : ∀ i : Fin (k + 1),
      (PathLaws.Simplex.withEndpoints k (p.1.1, p.1.2.1)
        (p.1.2.2.1, p.1.2.2.2) z i.castSucc).1 <
      (PathLaws.Simplex.withEndpoints k (p.1.1, p.1.2.1)
        (p.1.2.2.1, p.1.2.2.2) z i.succ).1) :
    ∀ᶠ N : ℕ+ in atTop, z ∈ scaledChaosDomain k N p := by
  let q := PathLaws.Simplex.withEndpoints k
    (p.1.1, p.1.2.1) (p.1.2.2.1, p.1.2.2.2) z
  have hh (i : Fin (k + 1)) : ∀ᶠ N : ℕ+ in atTop,
      0 < ⌊(q i.succ).1 * (N : ℝ)⌋ - ⌊(q i.castSucc).1 * (N : ℝ)⌋ ∧
      0 < ocyBrownianCoordinate N (q i.succ).1 (q i.succ).2 -
        ocyBrownianCoordinate N (q i.castSucc).1 (q i.castSucc).2 :=
    (scaling_gaps _ _ _ _ (ho i)).1
  filter_upwards [eventually_all.mpr hh] with N hN i
  exact ⟨(sub_pos.mp (hN i).1).le, (sub_pos.mp (hN i).2).le⟩

/-- H `856`, KH-E49: the ratio of the central-binomial majorant to a squared
Poisson mass, with the zero-count convention included. -/
noncomputable def centralBinomialCorrection (d : ℕ) : ℝ :=
  (2 : ℝ) ^ (2 * d) * (d.factorial : ℝ) ^ 2 /
    (((2 * d).factorial : ℝ) * Real.sqrt (max d 1 : ℕ) * Real.sqrt Real.pi)

private theorem binomial_ratio_eq (d : ℕ) (hd : 0 < d) :
    (2 : ℝ) ^ (2 * d) * (d.factorial : ℝ) ^ 2 /
        (((2 * d).factorial : ℝ) * Real.sqrt (max d 1 : ℕ) * Real.sqrt Real.pi) =
      Stirling.stirlingSeq d ^ 2 / (Stirling.stirlingSeq (2 * d) * Real.sqrt Real.pi) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  rw [max_eq_left hd]
  have hroot : Real.sqrt (2 * (2 * d : ℕ)) = 2 * Real.sqrt (d : ℝ) := by
    rw [show (2 * (2 * d : ℕ) : ℝ) = 4 * (d : ℝ) by push_cast; ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have hpow : (((2 * d : ℕ) : ℝ) / Real.exp 1) ^ (2 * d) =
      (2 : ℝ) ^ (2 * d) * ((d : ℝ) / Real.exp 1) ^ (2 * d) := by
    rw [show ((2 * d : ℕ) : ℝ) / Real.exp 1 = 2 * ((d : ℝ) / Real.exp 1) by
      push_cast; ring, mul_pow]
  have hs := Real.sq_sqrt hdR.le
  have hs₂ := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * d by positivity)
  unfold Stirling.stirlingSeq
  rw [hroot, hpow, div_pow, mul_pow, hs₂, ← pow_mul, Nat.mul_comm d 2]
  field_simp
  nlinarith only [hs]

/-- H `856`, KH-E49: the central-binomial correction to a squared Poisson
mass tends to one as its count grows. -/
theorem binomial_ratio_tendsto :
    Tendsto centralBinomialCorrection atTop (𝓝 1) := by
  have htwo : Tendsto (fun d : ℕ => 2 * d) atTop atTop :=
    tendsto_atTop_mono (fun d => show d ≤ 2 * d by omega) tendsto_id
  have h := (Stirling.tendsto_stirlingSeq_sqrt_pi.pow 2).div
    ((Stirling.tendsto_stirlingSeq_sqrt_pi.comp htwo).mul_const (Real.sqrt Real.pi))
    (by positivity)
  have hh : (Real.sqrt Real.pi) ^ 2 / (Real.sqrt Real.pi * Real.sqrt Real.pi) = 1 := by
    rw [← sq, div_self (by positivity : (Real.sqrt Real.pi) ^ 2 ≠ 0)]
  rw [hh] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with d hd
  exact (binomial_ratio_eq d hd).symm

/-- H `856`: endpoint insertion is measurable in every coordinate. -/
theorem measurable_endpoints (k : ℕ) (a b : ℝ × ℝ) (i : Fin (k + 2)) :
    Measurable (fun z : Fin k → ℝ × ℝ => PathLaws.Simplex.withEndpoints k a b z i) := by
  unfold PathLaws.Simplex.withEndpoints
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Fin.cons_zero] using
      (measurable_const : Measurable (fun _ : Fin k → ℝ × ℝ => a))
  · simp only [Fin.cons_succ]
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa only [Fin.snoc_last] using
        (measurable_const : Measurable (fun _ : Fin k → ℝ × ℝ => b))
    · simpa only [Fin.snoc_castSucc] using
        (measurable_pi_apply j : Measurable (fun z : Fin k → ℝ × ℝ => z j))

/-- H `856`, KH-E49: the two prelimit ordering constraints are measurable. -/
theorem measurable_domain (k : ℕ) (N : ℕ+)
    (p : ↥GreensCDRP.strictTimeOrderedQuadruples) : MeasurableSet (scaledChaosDomain k N p) := by
  change MeasurableSet {z | ∀ i : Fin (k + 1), _ ∧ _}
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  have hl := measurable_endpoints k (p.1.1, p.1.2.1) (p.1.2.2.1, p.1.2.2.2) i.castSucc
  have hr := measurable_endpoints k (p.1.1, p.1.2.1) (p.1.2.2.1, p.1.2.2.2) i.succ
  exact (measurableSet_le (hl.fst.mul_const _ |>.floor) (hr.fst.mul_const _ |>.floor)).inter
    (measurableSet_le ((hl.fst.mul_const _).add (hl.snd.mul_const _))
      ((hr.fst.mul_const _).add (hr.snd.mul_const _)))

private theorem sum_adjacent (k : ℕ) (f : Fin (k + 2) → ℝ) :
    ∑ i : Fin (k + 1), (f i.succ - f i.castSucc) = f (Fin.last (k + 1)) - f 0 := by
  have h₁ := Fin.sum_univ_succ f
  have h₂ := Fin.sum_univ_castSucc f
  rw [Finset.sum_sub_distrib]
  linear_combination h₂ - h₁

private theorem local_majorant_eq (N : ℕ+) (s x t y : ℝ)
    (hd : 0 ≤ ⌊t * (N : ℝ)⌋ - ⌊s * (N : ℝ)⌋)
    (hL : 0 ≤ ocyBrownianCoordinate N t y - ocyBrownianCoordinate N s x) :
    let d := (⌊t * (N : ℝ)⌋ - ⌊s * (N : ℝ)⌋).toNat
    let L := ocyBrownianCoordinate N t y - ocyBrownianCoordinate N s x
    pN N t y s x ^ 2 * ((2 : ℝ) ^ (2 * d) * (d.factorial : ℝ) ^ 2 /
      (((2 * d).factorial : ℝ) * Real.sqrt (max d 1 : ℕ) * Real.sqrt Real.pi)) =
      (N : ℝ) / Real.sqrt Real.pi * Real.exp (-2 * L) *
        (2 : ℝ) ^ (2 * d) * (L ^ (2 * d) /
          (((2 * d).factorial : ℝ) * Real.sqrt (max d 1 : ℕ))) := by
  dsimp only
  have hgap : (t - s) * (N : ℝ) + Real.sqrt (N : ℝ) * (y - x) =
      ocyBrownianCoordinate N t y - ocyBrownianCoordinate N s x := by
    unfold ocyBrownianCoordinate; ring
  rw [pN, hgap, PathLaws.Poisson.q_formula _ _ hd hL, mul_pow, div_pow, mul_pow,
    Real.sq_sqrt (show (0 : ℝ) ≤ N by positivity), ← pow_mul,
    Nat.mul_comm (⌊t * (N : ℝ)⌋ - ⌊s * (N : ℝ)⌋).toNat 2]
  rw [← Real.exp_nat_mul]
  norm_num only [Nat.cast_ofNat]
  rw [show 2 * -(ocyBrownianCoordinate N t y - ocyBrownianCoordinate N s x) =
    -2 * (ocyBrownianCoordinate N t y - ocyBrownianCoordinate N s x) by ring]
  field_simp

/-- H `856`, KH-E49: on the two ordering constraints the majorant is the
squared Poisson product times its central-binomial corrections. -/
theorem majorant_eq_product (k : ℕ) (N : ℕ+)
    (p : ↥GreensCDRP.strictTimeOrderedQuadruples) (z : Fin k → ℝ × ℝ)
    (hz : z ∈ scaledChaosDomain k N p) :
    let q := PathLaws.Simplex.withEndpoints k
      (p.1.1, p.1.2.1) (p.1.2.2.1, p.1.2.2.2) z
    scaledChaosMajorant k N p z = ∏ i : Fin (k + 1),
      pN N (q i.succ).1 (q i.succ).2 (q i.castSucc).1 (q i.castSucc).2 ^ 2 *
        centralBinomialCorrection (⌊(q i.succ).1 * (N : ℝ)⌋ -
          ⌊(q i.castSucc).1 * (N : ℝ)⌋).toNat := by
  let q := PathLaws.Simplex.withEndpoints k
    (p.1.1, p.1.2.1) (p.1.2.2.1, p.1.2.2.2) z
  let d : Fin (k + 1) → ℕ := fun i =>
    (⌊(q i.succ).1 * (N : ℝ)⌋ - ⌊(q i.castSucc).1 * (N : ℝ)⌋).toNat
  let L : Fin (k + 1) → ℝ := fun i =>
    ocyBrownianCoordinate N (q i.succ).1 (q i.succ).2 -
      ocyBrownianCoordinate N (q i.castSucc).1 (q i.castSucc).2
  have hd : ∑ i, d i = (⌊p.1.2.2.1 * (N : ℝ)⌋ - ⌊p.1.1 * (N : ℝ)⌋).toNat := by
    have hsum := sum_adjacent k (fun j => (⌊(q j).1 * (N : ℝ)⌋ : ℝ))
    have hi (i : Fin (k + 1)) : (d i : ℝ) =
        (⌊(q i.succ).1 * (N : ℝ)⌋ : ℝ) - ⌊(q i.castSucc).1 * (N : ℝ)⌋ := by
      dsimp only [d]
      exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr (hz i).1)
    have hend := Int.floor_mono (mul_le_mul_of_nonneg_right p.property.le
      (show (0 : ℝ) ≤ N by positivity))
    have hcast : ((⌊p.1.2.2.1 * (N : ℝ)⌋ - ⌊p.1.1 * (N : ℝ)⌋).toNat : ℝ) =
        (⌊p.1.2.2.1 * (N : ℝ)⌋ : ℝ) - ⌊p.1.1 * (N : ℝ)⌋ := by
      exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hend)
    apply Nat.cast_injective (R := ℝ)
    rw [Nat.cast_sum, hcast]
    simp_rw [hi]
    simpa only [q, PathLaws.Simplex.withEndpoints, Fin.cons_zero, Fin.cons_last,
      Fin.snoc_last] using hsum
  have hL : ∑ i, L i = ocyBrownianCoordinate N p.1.2.2.1 p.1.2.2.2 -
      ocyBrownianCoordinate N p.1.1 p.1.2.1 := by
    simpa only [L, q, PathLaws.Simplex.withEndpoints, Fin.cons_zero, Fin.cons_last,
      Fin.snoc_last] using sum_adjacent k (fun j => ocyBrownianCoordinate N (q j).1 (q j).2)
  change scaledChaosMajorant k N p z = _
  rw [scaledChaosMajorant, Set.indicator_of_mem hz]
  simp only [centralBinomialCorrection]
  simp_rw [local_majorant_eq N _ _ _ _ (sub_nonneg.mpr (hz _).1) (sub_nonneg.mpr (hz _).2)]
  change _ = ∏ i : Fin (k + 1), (N : ℝ) / Real.sqrt Real.pi * Real.exp (-2 * L i) *
    (2 : ℝ) ^ (2 * d i) * (L i ^ (2 * d i) /
      (((2 * d i).factorial : ℝ) * Real.sqrt (max (d i) 1 : ℕ)))
  simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.exp_sum, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, hd, hL, div_pow]
  ring

private theorem measurable_q : Measurable (fun p : ℤ × ℝ => PathLaws.Poisson.q p.1 p.2) := by
  apply measurable_from_prod_countable_right
  intro n
  by_cases hn : 0 ≤ n
  · have he : (fun y => PathLaws.Poisson.q n y) = (Set.Ici (0 : ℝ)).indicator
        (fun y => Real.exp (-y) * y ^ n.toNat / (n.toNat.factorial : ℝ)) := by
      funext y
      by_cases hy : 0 ≤ y
      · rw [Set.indicator_of_mem (show y ∈ Set.Ici 0 from hy),
          PathLaws.Poisson.q_formula n y hn hy]
      · rw [Set.indicator_of_notMem (show y ∉ Set.Ici 0 from hy),
          PathLaws.Poisson.q, dite_eq_right (fun h => hy h.2)]
    rw [he]
    exact (by fun_prop : Measurable (fun y : ℝ =>
      Real.exp (-y) * y ^ n.toNat / (n.toNat.factorial : ℝ))).indicator measurableSet_Ici
  · have he : (fun y => PathLaws.Poisson.q n y) = 0 := by
      funext y
      exact dite_eq_right (fun h => hn h.1)
    rw [he]
    exact measurable_const

/-- H `L2diffWN`: the scaled deterministic kernel is measurable. -/
theorem measurable_kernel (k : ℕ) (N : ℕ+)
    (p : ↥GreensCDRP.strictTimeOrderedQuadruples) : Measurable (scaledChaosKernel k N p) := by
  apply Measurable.indicator _ (measurable_domain k N p)
  apply Finset.measurable_prod
  intro i _
  have hl := measurable_endpoints k (p.1.1, p.1.2.1) (p.1.2.2.1, p.1.2.2.2) i.castSucc
  have hr := measurable_endpoints k (p.1.1, p.1.2.1) (p.1.2.2.1, p.1.2.2.2) i.succ
  unfold pN
  apply Measurable.const_mul
  exact measurable_q.comp ((((hr.fst.mul_const (N : ℝ)).floor).sub
    ((hl.fst.mul_const (N : ℝ)).floor)).prodMk
      (((hr.fst.sub hl.fst).mul_const (N : ℝ)).add
        ((hr.snd.sub hl.snd).const_mul (Real.sqrt (N : ℝ)))))

private theorem q_bounds (n : ℤ) (y : ℝ) :
    0 ≤ PathLaws.Poisson.q n y ∧ PathLaws.Poisson.q n y ≤ 1 := by
  by_cases h : PathLaws.Poisson.poisson_domain n y
  · rw [PathLaws.Poisson.q, dite_eq_left h]
    refine ⟨measureReal_nonneg, ?_⟩
    have : IsProbabilityMeasure (ProbabilityTheory.poissonMeasure ⟨y, h.2⟩) :=
      ProbabilityTheory.instIsProbabilityMeasureNatPoissonMeasure _
    exact measureReal_le_one
  · rw [PathLaws.Poisson.q, dite_eq_right h]
    exact ⟨le_rfl, zero_le_one⟩

/-- H `pN2_integral`: a fixed scaled kernel is bounded by its scale factor. -/
theorem kernel_bounds (k : ℕ) (N : ℕ+) (p : ↥GreensCDRP.strictTimeOrderedQuadruples)
    (z : Fin k → ℝ × ℝ) :
    0 ≤ scaledChaosKernel k N p z ∧
      scaledChaosKernel k N p z ≤ Real.sqrt (N : ℝ) ^ (k + 1) := by
  classical
  have hpN (s x t y : ℝ) : 0 ≤ pN N t y s x ∧ pN N t y s x ≤ Real.sqrt (N : ℝ) :=
    ⟨mul_nonneg (Real.sqrt_nonneg _) (q_bounds _ _).1,
      mul_le_of_le_one_right (Real.sqrt_nonneg _) (q_bounds _ _).2⟩
  by_cases hz : z ∈ scaledChaosDomain k N p
  · rw [scaledChaosKernel, Set.indicator_of_mem hz]
    refine ⟨Finset.prod_nonneg (fun i _ => (hpN _ _ _ _).1), ?_⟩
    calc
      _ ≤ ∏ _i : Fin (k + 1), Real.sqrt (N : ℝ) :=
        Finset.prod_le_prod₀ (fun i _ => (hpN _ _ _ _).1) (fun i _ => (hpN _ _ _ _).2)
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · rw [scaledChaosKernel, Set.indicator_of_notMem hz]
    exact ⟨le_rfl, pow_nonneg (Real.sqrt_nonneg _) _⟩

private theorem domain_bounded (k : ℕ) (N : ℕ+)
    (p : ↥GreensCDRP.strictTimeOrderedQuadruples) :
    ∃ a b : Fin k → ℝ × ℝ, scaledChaosDomain k N p ⊆ Set.Icc a b := by
  let A : ℝ := ⌊p.1.1 * (N : ℝ)⌋
  let B : ℝ := ⌊p.1.2.2.1 * (N : ℝ)⌋ + 1
  let U := ocyBrownianCoordinate N p.1.1 p.1.2.1
  let V := ocyBrownianCoordinate N p.1.2.2.1 p.1.2.2.2
  refine ⟨fun _ => (A / (N : ℝ), (U - B) / Real.sqrt (N : ℝ)),
    fun _ => (B / (N : ℝ), (V - A) / Real.sqrt (N : ℝ)), ?_⟩
  intro z hz
  let q := PathLaws.Simplex.withEndpoints k
    (p.1.1, p.1.2.1) (p.1.2.2.1, p.1.2.2.2) z
  have hd : Monotone (fun i => ⌊(q i).1 * (N : ℝ)⌋) :=
    Fin.monotone_iff_le_succ.mpr (fun i => (hz i).1)
  have hu : Monotone (fun i => ocyBrownianCoordinate N (q i).1 (q i).2) :=
    Fin.monotone_iff_le_succ.mpr (fun i => (hz i).2)
  have hb (i : Fin k) :
      A ≤ (z i).1 * (N : ℝ) ∧ (z i).1 * (N : ℝ) ≤ B ∧
      U ≤ ocyBrownianCoordinate N (z i).1 (z i).2 ∧
      ocyBrownianCoordinate N (z i).1 (z i).2 ≤ V := by
    have hd0 := hd (Fin.zero_le i.castSucc.succ)
    have hd1 := hd (Fin.le_last i.castSucc.succ)
    have hu0 := hu (Fin.zero_le i.castSucc.succ)
    have hu1 := hu (Fin.le_last i.castSucc.succ)
    simp only [q, PathLaws.Simplex.withEndpoints, Fin.cons_zero, Fin.cons_succ,
      Fin.snoc_castSucc, Fin.cons_last, Fin.snoc_last] at hd0 hd1 hu0 hu1
    have hd0R : A ≤ (⌊(z i).1 * (N : ℝ)⌋ : ℝ) := by
      dsimp only [A]; exact_mod_cast hd0
    have hd1R : (⌊(z i).1 * (N : ℝ)⌋ : ℝ) + 1 ≤ B := by
      have hh : (⌊(z i).1 * (N : ℝ)⌋ : ℝ) ≤ ⌊p.1.2.2.1 * (N : ℝ)⌋ := by
        exact_mod_cast hd1
      dsimp only [B]
      linarith only [hh]
    exact ⟨hd0R.trans (Int.floor_le _), (Int.lt_floor_add_one _).le.trans hd1R, hu0, hu1⟩
  constructor
  · intro i
    obtain ⟨hlo, hhi, hu0, _⟩ := hb i
    refine ⟨(div_le_iff₀ (by positivity)).mpr hlo, (div_le_iff₀ (by positivity)).mpr ?_⟩
    unfold ocyBrownianCoordinate at hu0
    linarith only [hu0, hhi]
  · intro i
    obtain ⟨hlo, _, _, hu1⟩ := hb i
    refine ⟨(le_div_iff₀ (by positivity)).mpr (hb i).2.1,
      (le_div_iff₀ (by positivity)).mpr ?_⟩
    unfold ocyBrownianCoordinate at hu1
    linarith only [hu1, hlo]

/-- H `pN2_integral`: every fixed scaled kernel belongs to L², including
scales with a zero or negative Brownian-coordinate endpoint gap. -/
theorem kernel_memLp (k : ℕ) (N : ℕ+)
    (p : ↥GreensCDRP.strictTimeOrderedQuadruples) :
    MemLp (scaledChaosKernel k N p) 2 volume := by
  classical
  obtain ⟨a, b, hab⟩ := domain_bounded k N p
  have hB : MeasurableSet (Set.Icc a b) := measurableSet_Icc
  apply (memLp_indicator_const 2 hB (Real.sqrt (N : ℝ) ^ (k + 1))
    (Or.inr isCompact_Icc.measure_lt_top.ne)).mono' (measurable_kernel k N p).aestronglyMeasurable
  apply Eventually.of_forall
  intro z
  rw [Real.norm_eq_abs, abs_of_nonneg (kernel_bounds k N p z).1]
  by_cases hz : z ∈ scaledChaosDomain k N p
  · rw [Set.indicator_of_mem (hab hz)]
    exact (kernel_bounds k N p z).2
  · rw [scaledChaosKernel, Set.indicator_of_notMem hz]
    exact Set.indicator_nonneg (fun _ _ => pow_nonneg (Real.sqrt_nonneg _) _) _

/-- H `856`: the central-binomial correction is positive at every count. -/
theorem central_binomial_correction_pos (d : ℕ) : 0 < centralBinomialCorrection d := by
  unfold centralBinomialCorrection
  positivity

private theorem correction_bounds : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ d : ℕ, 1 ≤ c * centralBinomialCorrection d ∧ centralBinomialCorrection d ≤ C := by
  obtain ⟨c, hc, hfact⟩ := PathLaws.Poisson.inv_factorial_sq_le_impl
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto centralBinomialCorrection
    binomial_ratio_tendsto).bddAbove
  refine ⟨c, max C 1, hc, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun d => ⟨?_, ?_⟩⟩
  · have hh := hfact d
    rw [Real.sqrt_mul Real.pi_pos.le] at hh
    have h := (div_le_iff₀ (show (0 : ℝ) < (d.factorial : ℝ) ^ 2 by positivity)).mp hh
    convert h using 1
    unfold centralBinomialCorrection
    ring
  · exact (hC (Set.mem_range_self d)).trans (le_max_left _ _)

/-- H `856`: the majorant is measurable, including on floor-cell boundaries. -/
theorem measurable_majorant (k : ℕ) (N : ℕ+)
    (p : ↥GreensCDRP.strictTimeOrderedQuadruples) : Measurable (scaledChaosMajorant k N p) := by
  unfold scaledChaosMajorant
  apply Measurable.indicator _ (measurable_domain k N p)
  apply Measurable.const_mul
  apply Finset.measurable_prod
  intro i _
  have hl := measurable_endpoints k (p.1.1, p.1.2.1) (p.1.2.2.1, p.1.2.2.2) i.castSucc
  have hr := measurable_endpoints k (p.1.1, p.1.2.1) (p.1.2.2.1, p.1.2.2.2) i.succ
  have hn : Measurable (Int.toNat : ℤ → ℕ) := measurable_of_countable _
  have hd := hn.comp (((hr.fst.mul_const (N : ℝ)).floor).sub
    ((hl.fst.mul_const (N : ℝ)).floor))
  have hfac : Measurable (fun d : ℕ => ((2 * d).factorial : ℝ)) := measurable_of_countable _
  have hmax : Measurable (fun d : ℕ => Real.sqrt (max d 1 : ℕ)) := measurable_of_countable _
  exact (((hr.fst.mul_const _).add (hr.snd.mul_const _)).sub
    ((hl.fst.mul_const _).add (hl.snd.mul_const _))).pow (hd.const_mul 2) |>.div
      ((hfac.comp hd).mul (hmax.comp hd))

/-- H `856`, KH-E49: the majorant and squared kernel are comparable by
constants depending only on the chaos order. -/
theorem majorant_comparison (k : ℕ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (N : ℕ+) (p : ↥GreensCDRP.strictTimeOrderedQuadruples) (z : Fin k → ℝ × ℝ),
      scaledChaosKernel k N p z ^ 2 ≤ c * scaledChaosMajorant k N p z ∧
      0 ≤ scaledChaosMajorant k N p z ∧
      scaledChaosMajorant k N p z ≤ C * scaledChaosKernel k N p z ^ 2 := by
  classical
  obtain ⟨c, C, hc, hC, hb⟩ := correction_bounds
  refine ⟨c ^ (k + 1), C ^ (k + 1), pow_pos hc _, pow_pos hC _, fun N p z => ?_⟩
  by_cases hz : z ∈ scaledChaosDomain k N p
  · let q := PathLaws.Simplex.withEndpoints k
      (p.1.1, p.1.2.1) (p.1.2.2.1, p.1.2.2.2) z
    let a : Fin (k + 1) → ℝ := fun i =>
      pN N (q i.succ).1 (q i.succ).2 (q i.castSucc).1 (q i.castSucc).2 ^ 2
    let b : Fin (k + 1) → ℝ := fun i => centralBinomialCorrection
      (⌊(q i.succ).1 * (N : ℝ)⌋ - ⌊(q i.castSucc).1 * (N : ℝ)⌋).toNat
    have hbr (i : Fin (k + 1)) : 1 ≤ c * b i ∧ b i ≤ C := hb _
    have he : scaledChaosMajorant k N p z = (∏ i, a i) * ∏ i, b i := by
      rw [majorant_eq_product k N p z hz, Finset.prod_mul_distrib]
    have hK : scaledChaosKernel k N p z ^ 2 = ∏ i, a i := by
      rw [scaledChaosKernel, Set.indicator_of_mem hz, ← Finset.prod_pow]
    have ha : 0 ≤ ∏ i, a i := Finset.prod_nonneg (fun i _ => sq_nonneg _)
    have hb0 : 0 ≤ ∏ i, b i :=
      Finset.prod_nonneg (fun i _ => (central_binomial_correction_pos _).le)
    have hlo : 1 ≤ c ^ (k + 1) * ∏ i, b i := by
      have h := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin (k + 1))))
        (fun _ _ => zero_le_one) (fun i _ => (hbr i).1)
      simpa only [Finset.prod_const_one, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin] using h
    have hhi : (∏ i, b i) ≤ C ^ (k + 1) := by
      have h := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin (k + 1))))
        (fun i _ => (central_binomial_correction_pos _).le) (fun i _ => (hbr i).2)
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
    rw [he, hK]
    refine ⟨?_, mul_nonneg ha hb0, ?_⟩
    · nlinarith only [mul_le_mul_of_nonneg_left hlo ha]
    · nlinarith only [mul_le_mul_of_nonneg_left hhi ha]
  · rw [scaledChaosKernel, scaledChaosMajorant, Set.indicator_of_notMem hz,
      Set.indicator_of_notMem hz]
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, le_refl, and_self]

/-- H `856`: every fixed majorant is integrable, by comparison with the
square-integrable fixed-scale Poisson kernel. -/
theorem majorant_integrable (k : ℕ) (N : ℕ+)
    (p : ↥GreensCDRP.strictTimeOrderedQuadruples) : Integrable (scaledChaosMajorant k N p) volume := by
  obtain ⟨_, C, _, _, hb⟩ := majorant_comparison k
  have hsq := (memLp_two_iff_integrable_sq (measurable_kernel k N p).aestronglyMeasurable).mp
    (kernel_memLp k N p)
  apply (hsq.const_mul C).mono' (measurable_majorant k N p).aestronglyMeasurable
  exact Eventually.of_forall (fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hb N p z).2.1]
    exact (hb N p z).2.2)

/-- H `rhointcomp`–`prelimitint`: the normalization left after the grid mass
has the heat-convolution prefactor as its limit. -/
theorem mass_prefactor_tendsto (k : ℕ) (p : ↥GreensCDRP.strictTimeOrderedQuadruples) :
    Tendsto (fun N : ℕ+ =>
      let d := (⌊p.1.2.2.1 * (N : ℝ)⌋ - ⌊p.1.1 * (N : ℝ)⌋).toNat
      let L := ocyBrownianCoordinate N p.1.2.2.1 p.1.2.2.2 -
        ocyBrownianCoordinate N p.1.1 p.1.2.1
      Real.sqrt ((max d 1 : ℕ) / (N : ℝ)) * centralBinomialCorrection d *
        (∏ i : Fin k, L / (2 * (d : ℝ) + i.val + 1)) *
          pN N p.1.2.2.1 p.1.2.2.2 p.1.1 p.1.2.1 ^ 2 / Real.sqrt Real.pi ^ k)
      atTop (𝓝 (Real.sqrt (p.1.2.2.1 - p.1.1) /
        ((2 : ℝ) ^ k * Real.sqrt Real.pi ^ k) *
          GreensCDRP.heat (p.1.2.2.1 - p.1.1) (p.1.2.2.2 - p.1.2.1) ^ 2)) := by
  let a := p.1.2.2.1 - p.1.1
  let d : ℕ+ → ℕ := fun N => (⌊p.1.2.2.1 * (N : ℝ)⌋ - ⌊p.1.1 * (N : ℝ)⌋).toNat
  let L : ℕ+ → ℝ := fun N => ocyBrownianCoordinate N p.1.2.2.1 p.1.2.2.2 -
    ocyBrownianCoordinate N p.1.1 p.1.2.1
  have ha : 0 < a := sub_pos.mpr p.property
  obtain ⟨hd, hL⟩ := scaling_gap_ratios p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2
  obtain ⟨hp, hdt⟩ := scaling_gaps p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.property
  have hdn : Tendsto (fun N => (d N : ℝ) / (N : ℝ)) atTop (𝓝 a) := by
    apply hd.congr'
    filter_upwards [hp] with N hN
    have he : (d N : ℝ) = ((⌊p.1.2.2.1 * (N : ℝ)⌋ - ⌊p.1.1 * (N : ℝ)⌋ : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hN.1.le
    rw [he]
  have hmax : Tendsto (fun N => ((max (d N) 1 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 a) := by
    apply hdn.congr'
    filter_upwards [hdt.eventually_ge_atTop 1] with N hN
    rw [max_eq_left hN]
  have hi : Tendsto (fun N : ℕ+ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop)
  have hf (i : Fin k) : Tendsto (fun N => L N / (2 * (d N : ℝ) + i.val + 1))
      atTop (𝓝 (1 / 2 : ℝ)) := by
    have hden : Tendsto (fun N => (2 * (d N : ℝ) + i.val + 1) / (N : ℝ))
        atTop (𝓝 (2 * a)) := by
      have h := (hdn.const_mul 2).add (hi.const_mul ((i.val : ℝ) + 1))
      simp only [mul_zero, add_zero] at h
      apply h.congr'
      exact Eventually.of_forall (fun N => by ring)
    have h := hL.div hden (by positivity : 2 * a ≠ 0)
    have he : a / (2 * a) = (1 / 2 : ℝ) := by field_simp
    rw [he] at h
    apply h.congr'
    exact Eventually.of_forall (fun N => by
      simp only [Pi.div_apply]
      dsimp only [L]
      field_simp)
  have hprod := tendsto_finsetProd (Finset.univ : Finset (Fin k)) (fun i _ => hf i)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
  have h := (((hmax.sqrt.mul (binomial_ratio_tendsto.comp hdt)).mul hprod).mul
    ((PoissonHeat.pN_tendsto_heat_impl p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.property).pow 2)).div_const
      (Real.sqrt Real.pi ^ k)
  have he : Real.sqrt a * 1 * (1 / 2 : ℝ) ^ k *
      GreensCDRP.heat (p.1.2.2.1 - p.1.1) (p.1.2.2.2 - p.1.2.1) ^ 2 /
        Real.sqrt Real.pi ^ k = Real.sqrt a / ((2 : ℝ) ^ k * Real.sqrt Real.pi ^ k) *
          GreensCDRP.heat (p.1.2.2.1 - p.1.1) (p.1.2.2.2 - p.1.2.1) ^ 2 := by
    rw [div_pow, one_pow]
    ring
  rw [he] at h
  exact h

/-- H `prelimitint`: factor the normalization into the central-binomial
correction and the k factors following the doubled-count factorial. -/
theorem mass_prefactor_factorial (k d : ℕ) (N : ℕ+) (L Q : ℝ) :
    Real.sqrt ((max d 1 : ℕ) / (N : ℝ)) * centralBinomialCorrection d *
      (∏ i : Fin k, L / (2 * (d : ℝ) + i.val + 1)) * Q ^ 2 / Real.sqrt Real.pi ^ k =
    (2 : ℝ) ^ (2 * d) * (d.factorial : ℝ) ^ 2 * L ^ k * Q ^ 2 /
      (Real.sqrt (N : ℝ) * Real.sqrt Real.pi ^ (k + 1) * ((2 * d + k).factorial : ℝ)) := by
  have hprod (j : ℕ) : (∏ i : Fin j, L / (2 * (d : ℝ) + i.val + 1)) =
      L ^ j * ((2 * d).factorial : ℝ) / ((2 * d + j).factorial : ℝ) := by
    induction j with
    | zero =>
      simp only [Fin.prod_univ_zero, pow_zero, one_mul, Nat.add_zero]
      rw [div_self (by positivity : ((2 * d).factorial : ℝ) ≠ 0)]
    | succ j ih =>
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih, show 2 * d + (j + 1) = (2 * d + j) + 1 by omega, Nat.factorial_succ, pow_succ]
      push_cast
      field_simp
  have hm : (0 : ℝ) < (max d 1 : ℕ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_right d 1))
  rw [hprod, Real.sqrt_div (by positivity), centralBinomialCorrection]
  rw [pow_succ (Real.sqrt Real.pi) k]
  field_simp

end KPZHorizon.FixedOrder

end
