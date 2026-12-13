module

public import GreensCDRP.Frozen.Assumptions.ICMM
public import GreensCDRP.Frozen.Assumptions.MeasureToMeasurePartitionFunction
public import GreensCDRP.Frozen.Assumptions.TendstoVaguely
public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Convergence.QuarticTail
import GreensCDRP.Convergence.PartitionKernel
import GreensCDRP.GaussianAdapters.HeatKernel
import GreensCDRP.MeasureTheory.VagueProduct
import GreensCDRP.MeasureTheory.WeightedVagueConvergence
import GreensCDRP.MeasureTheory.TightFiniteMeasureConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Tactic

/-!
# Fixed-gap partition convergence

The denominator step of `prop:conv:weak`, with the approved supplement D6.
Quartic growth and the higher joint moment control the complement of a full spatial box.
Compactly supported tests then identify the finite weighted-measure limit.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory Filter Set Topology
open scoped CompactlySupported ENNReal NNReal

private theorem exists_pos_le_of_eventually_le (a : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (d : ℝ) (hd : 0 < d) (he : ∀ᶠ n in atTop, d ≤ a n) :
    ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ a n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  -- Include each early positive term in the finite minimum.
  let S := insert d ((Finset.range N).image a : Set ℝ)
  have hS : IsCompact S := ((Finset.range N).image a).finite_toSet.isCompact.insert d
  obtain ⟨c, hc, hmin⟩ := hS.exists_isMinOn (insert_nonempty _ _) continuous_id.continuousOn
  have hcpos : 0 < c := by
    rcases hc with rfl | hc
    · exact hd
    · obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hc
      exact ha n
  refine ⟨c, hcpos, fun n => ?_⟩
  by_cases hn : n < N
  · exact hmin (mem_insert_of_mem _ (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩))
  · exact (hmin (mem_insert _ _)).trans (hN n (Nat.le_of_not_gt hn))

/-- `prop:rncont` and `cor:growth`: the reciprocal polynomial lower bound
makes the Green kernel strictly positive at every positive time gap. -/
theorem greenFunction_pos_of_poly_lower (z : NormalizedGreenFunction)
    (hpoly : ∀ T B : ℝ, 0 < T → 0 < B → ∃ C : ℝ, 0 < C ∧
      ∀ (s y t x β : ℝ) (h : s ≤ t), s ∈ Icc (-T) T → t ∈ Icc (-T) T →
        β ∈ Icc (-B) B → C⁻¹ * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ))⁻¹ ≤
          normalizedGreen z β s y t x h)
    (s t : ℝ) (h : s < t) (β y x : ℝ) : 0 < greenFunction z β s y t x h := by
  let T := |s| + |t| + 1
  let B := |β| + 1
  have hT : 0 < T := by dsimp only [T]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  have hs : s ∈ Icc (-T) T := by
    dsimp only [T]; constructor <;> linarith [le_abs_self s, neg_le_abs s, abs_nonneg t]
  have ht : t ∈ Icc (-T) T := by
    dsimp only [T]; constructor <;> linarith [le_abs_self t, neg_le_abs t, abs_nonneg s]
  have hb : β ∈ Icc (-B) B := abs_le.mp (by dsimp only [B]; linarith)
  obtain ⟨C, hC, hbound⟩ := hpoly T B hT hB
  exact mul_pos (HeatKernel.heat_pos (sub_pos.mpr h) _)
    (lt_of_lt_of_le (by positivity) (hbound s y t x β h.le hs ht hb))

private theorem exists_eventually_pos_square_mass
    (μn ζn : ℕ → Measure ℝ) (μ ζ : Measure ℝ)
    (hμ : TendstoVaguely μn μ) (hζ : TendstoVaguely ζn ζ) (hμ₀ : μ ≠ 0) (hζ₀ : ζ ≠ 0) :
    ∃ R d : ℝ, 0 < R ∧ 0 < d ∧ ∀ᶠ n in atTop,
      ENNReal.ofReal d ≤ ((ζn n).prod (μn n)) (Icc (-R) R ×ˢ Icc (-R) R) := by
  have := hμ.1
  have := hζ.1
  have : ∀ n, IsLocallyFiniteMeasure (μn n) := hμ.2.1
  have : ∀ n, IsLocallyFiniteMeasure (ζn n) := hζ.2.1
  let m := fun n => (ζn n).prod (μn n)
  let m₀ := ζ.prod μ
  have hm₀ : m₀ ≠ 0 := by
    intro he
    have he' := congrArg (fun ν : Measure (ℝ × ℝ) => ν univ) he
    rw [show m₀ univ = ζ univ * μ univ by rw [← univ_prod_univ, Measure.prod_prod]] at he'
    exact (mul_ne_zero (mt Measure.measure_univ_eq_zero.mp hζ₀)
      (mt Measure.measure_univ_eq_zero.mp hμ₀)) he'
  -- A nonnegative cutoff detects positive mass inside a compact square.
  obtain ⟨L, hL, hmass⟩ := MeasureTheory.Measure.InnerRegular.exists_isCompact_not_null.mpr hm₀
  obtain ⟨f, hfL, hfc, _, hf01⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    hL isOpen_univ (subset_univ L)
  let φ : C_c(ℝ × ℝ, ℝ) := ⟨f, hfc⟩
  have hφpos : 0 < ∫ q, φ q ∂m₀ := by
    apply (integral_pos_iff_support_of_nonneg (fun q => (hf01 q).1) φ.integrable).2
    exact (pos_iff_ne_zero.mpr hmass).trans_le (measure_mono (fun q hq => by
      change f q ≠ 0
      rw [hfL hq]
      exact one_ne_zero))
  let d := (∫ q, φ q ∂m₀) / 2
  have hd : 0 < d := half_pos hφpos
  have hmass_eventually : ∀ᶠ n in atTop, d ≤ ∫ q, φ q ∂m n :=
    ((tendsto_integral_prod_of_tendstoVaguely hζ hμ φ).2.2.eventually
      (eventually_gt_nhds (show d < ∫ q, φ q ∂m₀ from half_lt_self hφpos))).mono (fun _ hn => hn.le)
  obtain ⟨R, hR, hsupport⟩ := hfc.isBounded.subset_ball_lt 0 (0 : ℝ × ℝ)
  let K := Icc (-R) R ×ˢ Icc (-R) R
  have hsquare : tsupport f ⊆ K := by
    intro q hq
    have hnorm : ‖q‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hsupport hq
    exact ⟨abs_le.mp ((norm_fst_le q).trans hnorm.le),
      abs_le.mp ((norm_snd_le q).trans hnorm.le)⟩
  have hcutoff (n : ℕ) : ENNReal.ofReal (∫ q, φ q ∂m n) ≤ m n K := by
    rw [ofReal_integral_eq_lintegral_ofReal φ.integrable (ae_of_all _ (fun q => (hf01 q).1))]
    calc
      _ ≤ ∫⁻ q, K.indicator (fun _ => (1 : ℝ≥0∞)) q ∂m n := by
        apply lintegral_mono
        intro q
        change ENNReal.ofReal (f q) ≤ _
        by_cases hq : q ∈ K
        · rw [indicator_of_mem hq]
          exact ENNReal.ofReal_le_one.mpr (hf01 q).2
        · rw [indicator_of_notMem hq, image_eq_zero_of_notMem_tsupport
            (fun hq' => hq (hsquare hq')), ENNReal.ofReal_zero]
      _ = m n K := by
        rw [lintegral_indicator (measurableSet_Icc.prod measurableSet_Icc),
          lintegral_one, Measure.restrict_apply_univ]
  refine ⟨R, d, hR, hd, ?_⟩
  filter_upwards [hmass_eventually] with n hn
  exact (ENNReal.ofReal_le_ofReal hn).trans (hcutoff n)

private theorem exists_pos_le_greenFunction_on_square (z : NormalizedGreenFunction)
    (s t β : ℝ) (h : s < t) (βn : ℕ → ℝ) (hβ : Tendsto βn atTop (𝓝 β))
    (R : ℝ) (hR : 0 < R) (hkernel : ∀ β y x, 0 < greenFunction z β s y t x h) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ n q, q ∈ Icc (-R) R ×ˢ Icc (-R) R →
      κ ≤ greenFunction z (βn n) s q.2 t q.1 h := by
  let K := Icc (-R) R ×ˢ Icc (-R) R
  -- Minimize the positive Green kernel over the square and a temperature window.
  obtain ⟨b, hb⟩ := hβ.abs.bddAbove_range
  let B := |b| + 1
  have hB : 0 < B := by dsimp only [B]; positivity
  have hβbox (n : ℕ) : βn n ∈ Icc (-B) B :=
    abs_le.mp ((hb (mem_range_self n)).trans (by dsimp only [B]; linarith [le_abs_self b]))
  let F := fun q : (ℝ × ℝ) × ℝ => greenFunction z q.2 s q.1.2 t q.1.1 h
  have hF : Continuous F := by
    change Continuous (fun q : (ℝ × ℝ) × ℝ =>
      heat (t - s) (q.1.1 - q.1.2) * z (⟨(s, q.1.2, t, q.1.1), h.le⟩, q.2))
    have hcoord : Continuous (fun q : (ℝ × ℝ) × ℝ =>
        ((⟨(s, q.1.2, t, q.1.1), h.le⟩ : ↥timeOrderedQuadruples), q.2)) := by fun_prop
    exact ((HeatKernel.continuous_heat_space (t - s)).comp
      (continuous_fst.fst.sub continuous_fst.snd)).mul (z.continuous.comp hcoord)
  have hcompact : IsCompact (K ×ˢ Icc (-B) B) :=
    (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have hnonempty : (K ×ˢ Icc (-B) B).Nonempty := ⟨((0, 0), 0),
    ⟨⟨⟨by linarith, hR.le⟩, ⟨by linarith, hR.le⟩⟩, ⟨by linarith, hB.le⟩⟩⟩
  obtain ⟨q₀, _hq₀, hmin⟩ := hcompact.exists_isMinOn hnonempty hF.continuousOn
  have hminpos : 0 < F q₀ := hkernel _ _ _
  refine ⟨F q₀, hminpos, ?_⟩
  intro n q hq
  have hm : F q₀ ≤ F (q, βn n) :=
    hmin (show (q, βn n) ∈ K ×ˢ Icc (-B) B from ⟨hq, hβbox n⟩)
  exact hm

/-- `prop:conv:weak`: nonzero vague limits give positive mass on one compact
square, and the positive kernel minimum there bounds all mixture normalizers
away from zero. The finite minimum also includes every early positive term. -/
theorem exists_pos_le_measurePartition_of_tendstoVaguely (z : NormalizedGreenFunction)
    (s t β : ℝ) (h : s < t) (μn ζn : ℕ → Measure ℝ) (μ ζ : Measure ℝ)
    (βn : ℕ → ℝ) (hμ : TendstoVaguely μn μ) (hζ : TendstoVaguely ζn ζ)
    (hμ₀ : μ ≠ 0) (hζ₀ : ζ ≠ 0) (hβ : Tendsto βn atTop (𝓝 β))
    (hkernel : ∀ β y x, 0 < greenFunction z β s y t x h)
    (hpos : ∀ n, 0 < (measureToMeasurePartitionFunction z (βn n) s t h (μn n) (ζn n)).toReal) :
    ∃ c : ℝ, 0 < c ∧ ∀ n,
      c ≤ (measureToMeasurePartitionFunction z (βn n) s t h (μn n) (ζn n)).toReal := by
  have : ∀ n, IsLocallyFiniteMeasure (μn n) := hμ.2.1
  have : ∀ n, IsLocallyFiniteMeasure (ζn n) := hζ.2.1
  let m := fun n => (ζn n).prod (μn n)
  obtain ⟨R, d, hR, hd, hmass_eventually⟩ := exists_eventually_pos_square_mass μn ζn μ ζ hμ hζ hμ₀ hζ₀
  let K := Icc (-R) R ×ˢ Icc (-R) R
  obtain ⟨κ, hκ, hmin⟩ := exists_pos_le_greenFunction_on_square z s t β h βn hβ R hR hkernel
  have hlower (n : ℕ) : ENNReal.ofReal κ * m n K ≤
      measureToMeasurePartitionFunction z (βn n) s t h (μn n) (ζn n) := by
    calc
      _ = ∫⁻ q in K, ENNReal.ofReal κ ∂m n := by rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ q in K, ENNReal.ofReal (greenFunction z (βn n) s q.2 t q.1 h) ∂m n := by
        apply setLIntegral_mono' (measurableSet_Icc.prod measurableSet_Icc)
        intro q hq
        exact ENNReal.ofReal_le_ofReal (hmin n q hq)
      _ ≤ ∫⁻ q, ENNReal.ofReal (greenFunction z (βn n) s q.2 t q.1 h) ∂m n :=
        setLIntegral_le_lintegral _ _
      _ = _ := by
        exact lintegral_prod _
          (continuous_heat_mul_rnField_space z s t (βn n) h).measurable.ennreal_ofReal.aemeasurable
  -- The eventual square mass bound and the finite early minimum cover all n.
  apply exists_pos_le_of_eventually_le _ hpos (κ * d) (mul_pos hκ hd)
  filter_upwards [hmass_eventually] with n hn
  have he : ENNReal.ofReal (κ * d) ≤ measureToMeasurePartitionFunction z (βn n) s t h (μn n) (ζn n) := by
    rw [ENNReal.ofReal_mul hκ.le]
    exact (mul_le_mul_right hn _).trans (hlower n)
  have hfin : measureToMeasurePartitionFunction z (βn n) s t h (μn n) (ζn n) ≠ ∞ := by
    intro ht
    have := hpos n
    rw [ht, ENNReal.toReal_top] at this
    exact lt_irrefl _ this
  simpa only [ENNReal.toReal_ofReal (mul_pos hκ hd).le] using ENNReal.toReal_mono hfin he

private theorem fixed_gap_partition_limit (z : NormalizedGreenFunction)
    (s t β : ℝ) (h : s < t) (p : ℝ) (hp : 4 < p)
    (μn ζn : ℕ → Measure ℝ) (μ ζ : Measure ℝ) (βn : ℕ → ℝ)
    (hμ : TendstoVaguely μn μ) (hζ : TendstoVaguely ζn ζ)
    (hβ : Tendsto βn atTop (𝓝 β)) (a : ℝ) (ha : a ≤ 1 / (2 * (t - s)))
    (C : ℝ) (hC : 0 < C)
    (hpoly : ∀ n x y, z (⟨(s, y, t, x), h.le⟩, βn n) ≤
      C * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)))
    (D : ℝ≥0∞) (hD : D < ∞)
    (hw : ∀ n, (∫⁻ x : ℝ, ∫⁻ y : ℝ,
      ENNReal.ofReal ((1 + |x| ^ p + |y| ^ p) *
        Real.exp (-(a * (x - y) ^ 2))) ∂μn n ∂ζn n) ≤ D) :
    (∀ n, measureToMeasurePartitionFunction z (βn n) s t h (μn n) (ζn n) < ∞) ∧
      measureToMeasurePartitionFunction z β s t h μ ζ < ∞ ∧
      Tendsto (fun n => (measureToMeasurePartitionFunction z (βn n) s t h (μn n) (ζn n)).toReal)
        atTop (𝓝 (measureToMeasurePartitionFunction z β s t h μ ζ).toReal) := by
  have := hμ.1
  have := hζ.1
  have : ∀ n, IsLocallyFiniteMeasure (μn n) := hμ.2.1
  have : ∀ n, IsLocallyFiniteMeasure (ζn n) := hζ.2.1
  let m (n : ℕ) := (ζn n).prod (μn n)
  let m₀ := ζ.prod μ
  let w (n : ℕ) (q : ℝ × ℝ) :=
    heat (t - s) (q.1 - q.2) * z (⟨(s, q.2, t, q.1), h.le⟩, βn n)
  let w₀ (q : ℝ × ℝ) :=
    heat (t - s) (q.1 - q.2) * z (⟨(s, q.2, t, q.1), h.le⟩, β)
  let g (q : ℝ × ℝ) := (1 + |q.1| ^ p + |q.2| ^ p) *
    Real.exp (-(a * (q.1 - q.2) ^ 2))
  let H : ℝ := (Real.sqrt (2 * Real.pi * (t - s)))⁻¹
  have hH : 0 < H := by dsimp only [H]; positivity
  have hg_cont : Continuous g := by
    dsimp only [g]
    fun_prop (disch := linarith only [hp])
  have hw_cont (n : ℕ) : Continuous (w n) :=
    continuous_heat_mul_rnField_space z s t (βn n) h
  have hw₀_cont : Continuous w₀ := continuous_heat_mul_rnField_space z s t β h
  have hgD (n : ℕ) : (∫⁻ q, ENNReal.ofReal (g q) ∂m n) ≤ D := by
    rw [lintegral_prod _ hg_cont.measurable.ennreal_ofReal.aemeasurable]
    exact hw n
  -- D6: the fixed heat kernel permits the non-strict Gaussian threshold.
  have hmono (n : ℕ) (c : ℝ) (hc : 0 ≤ c) (q : ℝ × ℝ)
      (hzc : z (⟨(s, q.2, t, q.1), h.le⟩, βn n) ≤
        c * (1 + |q.1| ^ p + |q.2| ^ p)) :
      ENNReal.ofReal (w n q) ≤ ENNReal.ofReal (H * c) * ENNReal.ofReal (g q) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hheat := heat_le_gaussian_weight_of_gap (sub_pos.mpr h) le_rfl ha (q.1 - q.2)
    have hheat0 : 0 ≤ heat (t - s) (q.1 - q.2) := by
      rw [heat, indicator_of_mem (mem_Ioi.mpr (sub_pos.mpr h)), mul_one]
      positivity
    calc
      _ ≤ heat (t - s) (q.1 - q.2) * (c * (1 + |q.1| ^ p + |q.2| ^ p)) :=
        mul_le_mul_of_nonneg_left hzc hheat0
      _ ≤ (H * Real.exp (-(a * (q.1 - q.2) ^ 2))) *
          (c * (1 + |q.1| ^ p + |q.2| ^ p)) :=
        mul_le_mul_of_nonneg_right hheat (by positivity)
      _ = _ := by dsimp only [g]; ring
  -- The higher moment gives a finite uniform bound on all prelimit masses.
  let cap : ℝ≥0∞ := ENNReal.ofReal (H * (C * 3)) * D
  have hcap : cap < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hD
  have htot (n : ℕ) : (∫⁻ q, ENNReal.ofReal (w n q) ∂m n) ≤ cap := by
    calc
      _ ≤ ∫⁻ q, ENNReal.ofReal (H * (C * 3)) * ENNReal.ofReal (g q) ∂m n := by
        apply lintegral_mono
        intro q
        apply hmono n (C * 3) (by positivity) q
        calc
          _ ≤ C * (1 + |q.1| ^ (4 : ℝ) + |q.2| ^ (4 : ℝ)) := hpoly n q.1 q.2
          _ ≤ C * (3 * (1 + |q.1| ^ p + |q.2| ^ p)) :=
            mul_le_mul_of_nonneg_left (quartic_le_joint_weight p q.1 q.2 hp) hC.le
          _ = _ := by ring
      _ = ENNReal.ofReal (H * (C * 3)) * ∫⁻ q, ENNReal.ofReal (g q) ∂m n := by
        rw [lintegral_const_mul _ hg_cont.measurable.ennreal_ofReal]
      _ ≤ cap := mul_le_mul_right (hgD n) _
  let νn (n : ℕ) : FiniteMeasure (ℝ × ℝ) :=
    ⟨(m n).withDensity (fun q => ENNReal.ofReal (w n q)),
      isFiniteMeasure_withDensity ((htot n).trans_lt hcap).ne⟩
  let ν := m₀.withDensity (fun q => ENNReal.ofReal (w₀ q))
  have hnν (n : ℕ) : (νn n : Measure (ℝ × ℝ)) =
      (m n).withDensity (fun q => ENNReal.ofReal (w n q)) := rfl
  have ht_eq (n : ℕ) : (νn n : Measure (ℝ × ℝ)) univ =
      measureToMeasurePartitionFunction z (βn n) s t h (μn n) (ζn n) := by
    rw [hnν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_prod _ (hw_cont n).measurable.ennreal_ofReal.aemeasurable]
    rfl
  have hfinite (n : ℕ) : measureToMeasurePartitionFunction z (βn n) s t h (μn n) (ζn n) < ∞ :=
    ht_eq n ▸ measure_lt_top (νn n : Measure (ℝ × ℝ)) univ
  have hmass (n : ℕ) : (νn n).mass ≤ cap.toNNReal := by
    simp only [FiniteMeasure.mass, FiniteMeasure.coeFn_def, hnν]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact ENNReal.toNNReal_mono hcap.ne (htot n)
  -- D6: outside the full box the quartic-to-p ratio is O(M^(4-p)).
  have htight (ε : ℝ≥0) (hε : 0 < ε) :
      ∃ K : Set (ℝ × ℝ), IsCompact K ∧ ∀ n, νn n Kᶜ ≤ ε := by
    let η : ℝ := (ε : ℝ) / (H * D.toReal + 1)
    have hη : 0 < η := by dsimp only [η]; positivity
    have hdec : Tendsto (fun M : ℝ => C * (3 * M ^ (4 - p))) atTop (𝓝 0) := by
      have hr := tendsto_rpow_neg_atTop (show 0 < p - 4 by linarith)
      have he : -(p - 4) = 4 - p := by ring
      simpa only [he, mul_zero] using (hr.const_mul 3).const_mul C
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hdec.eventually_lt_const hη)
    let M := max M₀ 1
    have hM : 1 ≤ M := le_max_right _ _
    have hsmall : C * (3 * M ^ (4 - p)) ≤ η := (hM₀ M (le_max_left _ _)).le
    let K := Icc (-M) M ×ˢ Icc (-M) M
    refine ⟨K, isCompact_Icc.prod isCompact_Icc, fun n => ?_⟩
    have hK : MeasurableSet Kᶜ := (measurableSet_Icc.prod measurableSet_Icc).compl
    have hlarge (q : ℝ × ℝ) (hq : q ∈ Kᶜ) : M ≤ max |q.1| |q.2| := by
      by_contra hle
      have hlt := lt_of_not_ge hle
      exact hq ⟨abs_le.mp ((le_max_left _ _).trans hlt.le),
        abs_le.mp ((le_max_right _ _).trans hlt.le)⟩
    have htail : (νn n : Measure (ℝ × ℝ)) Kᶜ ≤ ENNReal.ofReal (H * η) * D := by
      rw [hnν, withDensity_apply _ hK]
      calc
        _ ≤ ∫⁻ q in Kᶜ, ENNReal.ofReal (H * η) * ENNReal.ofReal (g q) ∂m n := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem hK] with q hq
          apply hmono n η hη.le q
          calc
            _ ≤ C * (1 + |q.1| ^ (4 : ℝ) + |q.2| ^ (4 : ℝ)) := hpoly n q.1 q.2
            _ ≤ C * ((3 * M ^ (4 - p)) * (1 + |q.1| ^ p + |q.2| ^ p)) :=
              mul_le_mul_of_nonneg_left
                (quartic_le_joint_weight_on_tail p M q.1 q.2 hp hM (hlarge q hq)) hC.le
            _ = (C * (3 * M ^ (4 - p))) * (1 + |q.1| ^ p + |q.2| ^ p) := by ring
            _ ≤ η * (1 + |q.1| ^ p + |q.2| ^ p) :=
              mul_le_mul_of_nonneg_right hsmall (by positivity)
        _ = ENNReal.ofReal (H * η) * ∫⁻ q in Kᶜ, ENNReal.ofReal (g q) ∂m n := by
          rw [lintegral_const_mul _ hg_cont.measurable.ennreal_ofReal]
        _ ≤ ENNReal.ofReal (H * η) * D :=
          mul_le_mul_right ((setLIntegral_le_lintegral Kᶜ _).trans (hgD n)) _
    have hε' : ENNReal.ofReal (H * η) * D ≤ (ε : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_toReal hD.ne, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_coe_nnreal]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = η * (H * D.toReal) := by ring
        _ ≤ η * (H * D.toReal + 1) := by gcongr; linarith
        _ = (ε : ℝ) := by dsimp only [η]; field_simp
    rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact htail.trans hε'
  -- Vague product convergence and local uniform kernel convergence identify the limit.
  have : IsLocallyFiniteMeasure ν := IsLocallyFiniteMeasure.withDensity_ofReal hw₀_cont
  have hv (f : C_c(ℝ × ℝ, ℝ)) :
      Tendsto (fun n => ∫ q, f q ∂(νn n : Measure (ℝ × ℝ))) atTop (𝓝 (∫ q, f q ∂ν)) :=
    tendsto_integral_withDensity_of_locally_uniform
      (fun g => (tendsto_integral_prod_of_tendstoVaguely hζ hμ g).2.2) hw_cont hw₀_cont
      (tendstoUniformlyOn_heat_mul_rnField z s t β h (fun _ => s) (fun _ => t) βn
        (fun _ => h) tendsto_const_nhds tendsto_const_nhds hβ) f
  obtain ⟨ν₀, hν₀, hν⟩ :=
    tendsto_finiteMeasure_of_tight_of_compactlySupported cap.toNNReal hmass htight hv
  have h_eq : (ν₀ : Measure (ℝ × ℝ)) univ = measureToMeasurePartitionFunction z β s t h μ ζ := by
    rw [hν₀, show ν = m₀.withDensity (fun q => ENNReal.ofReal (w₀ q)) from rfl,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_prod _ hw₀_cont.measurable.ennreal_ofReal.aemeasurable]
    rfl
  -- Both sides are finite before passing from finite-measure mass to real partitions.
  have hfinite₀ : measureToMeasurePartitionFunction z β s t h μ ζ < ∞ :=
    h_eq ▸ measure_lt_top (ν₀ : Measure (ℝ × ℝ)) univ
  refine ⟨hfinite, hfinite₀, ?_⟩
  have hmasslim := NNReal.continuous_coe.continuousAt.tendsto.comp hν.mass
  simpa only [Function.comp_def, FiniteMeasure.mass, FiniteMeasure.coeFn_def,
    ENNReal.coe_toNNReal_eq_toReal, ht_eq, h_eq] using hmasslim

/-- `prop:conv:weak`, D6: at fixed times, the critical joint moment bound gives
convergence of the finite partition masses under vague boundary convergence. -/
theorem measurePartition_tendsto_critical (z : NormalizedGreenFunction)
    (s t β : ℝ) (h : s < t) (p : ℝ≥0) (hp : 24 < p)
    (μn ζn : ℕ → Measure ℝ) (μ ζ : Measure ℝ) (βn : ℕ → ℝ)
    (_hmem : ∀ n : ℕ, (μn n, ζn n) ∈ icmm p) (_hmem₀ : (μ, ζ) ∈ icmm p)
    (hweight : ∃ a : ℝ, a ≤ 1 / (2 * (t - s)) ∧
      (⨆ n : ℕ, ∫⁻ x : ℝ, ∫⁻ y : ℝ,
        ENNReal.ofReal ((1 + |x| ^ (p : ℝ) + |y| ^ (p : ℝ)) *
          Real.exp (-(a * (x - y) ^ 2))) ∂μn n ∂ζn n) < ∞)
    (hμ : TendstoVaguely μn μ) (hζ : TendstoVaguely ζn ζ)
    (hβ : Tendsto βn atTop (𝓝 β))
    (hquartic : ∀ T B : ℝ, 1 < T → 1 < B → ∃ C : ℝ, 0 < C ∧
      ∀ (s y t x β : ℝ) (h : s ≤ t), s ∈ Icc (-T) T → t ∈ Icc (-T) T →
        β ∈ Icc (-B) B → |normalizedGreen z β s y t x h| ≤
          C * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ))) :
    Tendsto (fun n => (measureToMeasurePartitionFunction z (βn n) s t h (μn n) (ζn n)).toReal)
      atTop (𝓝 (measureToMeasurePartitionFunction z β s t h μ ζ).toReal) := by
  -- A convergent temperature sequence lies in one bounded window.
  obtain ⟨b, hb⟩ := hβ.abs.bddAbove_range
  let T := |s| + |t| + 2
  let B := |b| + 2
  have hT : 1 < T := by dsimp only [T]; linarith [abs_nonneg s, abs_nonneg t]
  have hB : 1 < B := by dsimp only [B]; linarith [abs_nonneg b]
  have hs : s ∈ Icc (-T) T := by
    dsimp only [T]
    constructor <;> linarith [le_abs_self s, neg_le_abs s, abs_nonneg t]
  have ht : t ∈ Icc (-T) T := by
    dsimp only [T]
    constructor <;> linarith [le_abs_self t, neg_le_abs t, abs_nonneg s]
  have hβbox (n : ℕ) : βn n ∈ Icc (-B) B := by
    apply abs_le.mp
    exact (hb (mem_range_self n)).trans (by dsimp only [B]; linarith [le_abs_self b])
  obtain ⟨C, hC, hpoly⟩ := hquartic T B hT hB
  obtain ⟨a, ha, hD⟩ := hweight
  let D : ℝ≥0∞ := ⨆ n : ℕ, ∫⁻ x : ℝ, ∫⁻ y : ℝ,
    ENNReal.ofReal ((1 + |x| ^ (p : ℝ) + |y| ^ (p : ℝ)) *
      Real.exp (-(a * (x - y) ^ 2))) ∂μn n ∂ζn n
  -- Apply the fixed-gap tail argument, retaining finiteness on both sides.
  have hp' : (4 : ℝ) < p := by exact_mod_cast (show (4 : ℝ≥0) < p by linarith)
  exact (fixed_gap_partition_limit z s t β h p hp' μn ζn μ ζ βn hμ hζ hβ a ha C hC
    (fun n x y => (le_abs_self _).trans (hpoly s y t x (βn n) h.le hs ht (hβbox n)))
    D hD (fun n => le_iSup (fun k : ℕ => ∫⁻ x : ℝ, ∫⁻ y : ℝ,
      ENNReal.ofReal ((1 + |x| ^ (p : ℝ) + |y| ^ (p : ℝ)) *
        Real.exp (-(a * (x - y) ^ 2))) ∂μn k ∂ζn k) n)).2.2

end GreensCDRP
end
