module

public import GreensCDRP.Frozen.Assumptions.EndpointInverseTemperatureHolderSeminorm
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.TimeSpaceBox
public import GreensCDRP.Frozen.Assumptions.TimeSpaceGapBox
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.Continuity.RnSupMoments
import GreensCDRP.Continuity.RnSupMeasurability
import GreensCDRP.Chaos.Provider.MomentBound
import GreensCDRP.Continuity.RnFieldMomentFamily
import GreensCDRP.Probability.MomentGrowth

/-!
# `cor:growth`(iii): growth of the supremum of the field and of its reciprocal

Calibration (Run 105, audit HG) of `hg_sup_growth`, following the printed proof of
arXiv:2208.11255v3, lines 1084–1094:
* `cor:growth`(i) (own-name helper `hg_sup_moments`) at the integer windows `T = B = m + 2`,
  `K = N + 2` gives `E[sup |𝒵̃|^p] ≤ C(T,B) N^{3p}` and the same for the reciprocal, whose
  moment factor `D_{−8p,2T,2B}` is finite by `lem:mombd` (the frozen `chaos_moment_bound`,
  transferred to the field through the chaos representation of `IsNormalizedGreenField`);
* Markov at `N^4/(j+1)` (the observables are measurable: `hg_observable`) and Borel–Cantelli
  along `N`, for countably many windows `m` and thresholds `1/(j+1)`;
* monotonicity of the suprema in `T, K, B` (line 1092) and `K ≤ N + 2 ≤ 2K`.
The reciprocal is the extended weight `w(z) = |z|^{−1}` for `z > 0`, `w(z) = ∞` for `z ≤ 0`, and
`w(z)^p` is the weight of order `−p` of `cor:growth`(i).
-/

open MeasureTheory Filter
open scoped ENNReal Topology

@[expose] public section
namespace GreensCDRP
universe u

/-- The real identity behind the Markov step: `N^{3p} = N^{−p} (N^4)^p`. -/
private theorem sg_moment_identity {x A j p : ℝ} (hx : 0 < x) (hj : 0 < j) :
    A * x ^ (3 * p) = A * j ^ p * x ^ (-p) * (x ^ (4 : ℝ) / j) ^ p := by
  have hjp : 0 < j ^ p := Real.rpow_pos_of_pos hj p
  rw [Real.div_rpow (Real.rpow_nonneg hx.le _) hj.le, ← Real.rpow_mul hx.le]
  have e2 : x ^ (-p) * x ^ (4 * p) = x ^ (-p + 4 * p) := (Real.rpow_add hx _ _).symm
  have e3 : -p + 4 * p = 3 * p := by ring
  calc A * x ^ (3 * p) = A * (x ^ (-p) * x ^ (4 * p)) := by rw [e2, e3]
    _ = A * j ^ p * x ^ (-p) * (x ^ (4 * p) / j ^ p) := by
        field_simp

/-- A positive power commutes with suprema in `[0, ∞]`. -/
private theorem sg_iSup_rpow {ι : Sort*} (f : ι → ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    (⨆ i, f i) ^ p = ⨆ i, f i ^ p :=
  Monotone.map_iSup_of_continuousAt (f := fun x : ℝ≥0∞ => x ^ p)
    ENNReal.continuous_rpow_const.continuousAt (ENNReal.monotone_rpow_of_nonneg hp.le)
    (by simp [ENNReal.zero_rpow_of_pos hp])

/-- `lem:mombd` on the field: every moment factor `D_{a,H,b}` with `H ≥ 0` is finite. -/
private theorem sg_envelope_lt_top {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)) (hZ : IsNormalizedGreenField P W Z) (a H b : ℝ) (hH : 0 ≤ H) :
    (⨆ (r : ℝ) (hr : r ∈ Set.Icc 0 H), ∫⁻ ω,
      (if a = 0 then 1 else if a < 0 ∧ Z ω (⟨(0, 0, r, 0), hr.1⟩, b) ≤ 0 then ∞
        else ENNReal.ofReal |Z ω (⟨(0, 0, r, 0), hr.1⟩, b)| ^ a) ∂P) < ∞ := by
  -- Specialize the common representative family of eq:rnchaos to root points.
  obtain ⟨I, hI, V₀, hV₀, hrep⟩ := hZ.exists_chaosFamily
  let V : ℝ → ℝ → Lp ℝ 2 P := fun β r => V₀ β 0 0 r 0
  have hV : ∀ β r : ℝ, 0 ≤ r → HasChaosSeriesSum P I β
      (fun k q => rhoK k 0 0 r 0 q / heat r 0) (V β r) := fun β r hr => by
    simpa only [sub_zero] using hV₀ β 0 0 r 0 hr
  have hZV : ∀ β r : ℝ, ∀ hr : (0 : ℝ) ≤ r,
      (fun ω => Z ω (⟨(0, 0, r, 0), hr⟩, β)) =ᵐ[P] fun ω => 1 + V β r ω :=
    fun β r hr => hrep 0 0 r 0 β hr
  obtain ⟨C, -, hmb⟩ := GreensCDRP.Provider.chaos_moment_bound.{u} a
  have h := hmb Ω P W hW I hI V hV H b hH
  dsimp only at h
  refine lt_of_le_of_lt (le_of_eq ?_) h.1
  refine iSup_congr fun r => iSup_congr fun hr => ?_
  refine lintegral_congr_ae ?_
  filter_upwards [hZV b r hr.1] with ω hω
  have hω' : Z ω (⟨(0, 0, r, 0), hr.1⟩, b) = 1 + V b r ω := hω
  rw [hω']

/-- The boxes increase with `T, K, B`. -/
private theorem sg_box_mono {T K B T' K' B' : ℝ} (hT : T ≤ T') (hK : K ≤ K') (hB : B ≤ B')
    {q : (ℝ × ℝ × ℝ × ℝ) × ℝ} (hq : q ∈ timeSpaceBox T K ×ˢ Set.Icc (-B) B) :
    q ∈ timeSpaceBox T' K' ×ˢ Set.Icc (-B') B' := by
  obtain ⟨⟨h0, ⟨hs1, hs2⟩, ⟨ht1, ht2⟩, ⟨hy1, hy2⟩, ⟨hx1, hx2⟩⟩, ⟨hb1, hb2⟩⟩ := hq
  exact ⟨⟨h0, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩⟩, ⟨by linarith, by linarith⟩⟩

/-- Monotonicity of a supremum over the boxes (line 1092). -/
private theorem sg_sup_mono (z : C(↥timeOrderedQuadruples × ℝ, ℝ)) (φ : ℝ → ℝ≥0∞)
    {T K B T' K' B' : ℝ} (hT : T ≤ T') (hK : K ≤ K') (hB : B ≤ B') :
    (⨆ q : ↥(timeSpaceBox T K ×ˢ Set.Icc (-B) B), φ (z (⟨q.1.1, q.2.1.1⟩, q.1.2))) ≤
      ⨆ q : ↥(timeSpaceBox T' K' ×ˢ Set.Icc (-B') B'), φ (z (⟨q.1.1, q.2.1.1⟩, q.1.2)) :=
  iSup_le fun q => le_iSup_of_le (⟨q.1, sg_box_mono hT hK hB q.2⟩ :
    ↥(timeSpaceBox T' K' ×ˢ Set.Icc (-B') B')) le_rfl

/-- The deterministic end of the proof: from the integer bound to the limit. -/
private theorem sg_limit (Y : ℕ → ℕ → ℝ≥0∞) (G : ℝ → ℝ≥0∞) (m : ℕ)
    (hY : ∀ j : ℕ, ∀ᶠ N in atTop, Y j N < ENNReal.ofReal (((N : ℝ) + 2) ^ (4 : ℝ) / ((j : ℝ) + 1)))
    (hG : ∀ K : ℝ, (m : ℝ) + 2 ≤ K → ∀ j : ℕ, G K ≤ Y j ⌊K⌋₊) :
    Tendsto (fun K : ℝ => ENNReal.ofReal (K ^ (-4 : ℝ)) * G K) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨j, hj⟩ : ∃ j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ 4 / ((j : ℝ) + 1)) ≤ ε := by
    rcases eq_or_ne ε ∞ with hεt | hεt
    · exact ⟨0, hεt ▸ le_top⟩
    · have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
      obtain ⟨j, hj⟩ := exists_nat_gt ((2 : ℝ) ^ 4 / ε.toReal)
      refine ⟨j, (ENNReal.ofReal_le_iff_le_toReal hεt).2 ?_⟩
      have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      rw [div_le_iff₀ hj1]
      rw [div_lt_iff₀ hεr] at hj
      nlinarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hY j)
  filter_upwards [eventually_ge_atTop (max (N₀ : ℝ) ((m : ℝ) + 2))] with K hK
  have hKN₀ : (N₀ : ℝ) ≤ K := (le_max_left _ _).trans hK
  have hKm : (m : ℝ) + 2 ≤ K := (le_max_right _ _).trans hK
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hK0 : 0 < K := by linarith
  have hNN₀ : N₀ ≤ ⌊K⌋₊ := Nat.le_floor hKN₀
  have hNK : (⌊K⌋₊ : ℝ) ≤ K := Nat.floor_le hK0.le
  set x : ℝ := (⌊K⌋₊ : ℝ) + 2 with hxdef
  have hx2K : x ≤ 2 * K := by linarith
  have hx0 : 0 < x := by positivity
  have hbound : G K ≤ ENNReal.ofReal (x ^ (4 : ℝ) / ((j : ℝ) + 1)) :=
    (hG K hKm j).trans (hN₀ _ hNN₀).le
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  calc ENNReal.ofReal (K ^ (-4 : ℝ)) * G K
      ≤ ENNReal.ofReal (K ^ (-4 : ℝ)) * ENNReal.ofReal (x ^ (4 : ℝ) / ((j : ℝ) + 1)) := by
        gcongr
    _ = ENNReal.ofReal (K ^ (-4 : ℝ) * (x ^ (4 : ℝ) / ((j : ℝ) + 1))) :=
        (ENNReal.ofReal_mul (Real.rpow_nonneg hK0.le _)).symm
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ 4 / ((j : ℝ) + 1)) := by
        apply ENNReal.ofReal_le_ofReal
        have e4 : x ^ (4 : ℝ) = x ^ (4 : ℕ) := by norm_num
        have e5 : K ^ (-4 : ℝ) = (K ^ (4 : ℕ))⁻¹ := by
          rw [Real.rpow_neg hK0.le]; norm_num
        rw [e4, e5]
        have hK4 : 0 < K ^ (4 : ℕ) := by positivity
        have hx4 : x ^ (4 : ℕ) ≤ (2 * K) ^ (4 : ℕ) := pow_le_pow_left₀ hx0.le hx2K 4
        have e9 : (2 * K) ^ (4 : ℕ) = 2 ^ 4 * K ^ (4 : ℕ) := by ring
        rw [e9] at hx4
        have hlhs : (K ^ (4 : ℕ))⁻¹ * (x ^ (4 : ℕ) / ((j : ℝ) + 1)) =
            (x ^ (4 : ℕ) / K ^ (4 : ℕ)) / ((j : ℝ) + 1) := by ring
        rw [hlhs]
        apply div_le_div_of_nonneg_right _ hj1.le
        rw [div_le_iff₀ hK4]
        linarith
    _ ≤ ε := hj

/-- `cor:growth`(iii): almost surely, for all `T, B > 0`,
`K^{−4} sup_{ℝ̄⁴_↑(T,K) × [−B,B]} |𝒵̃| → 0` and `K^{−4} sup_{ℝ̄⁴_↑(T,K) × [−B,B]} w(𝒵̃) → 0`. -/
theorem isRnField_sup_growth_ae :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      let w : ℝ → ℝ≥0∞ := fun z => if z ≤ 0 then ∞ else ENNReal.ofReal |z| ^ (-1 : ℝ)
      ∀ᵐ ω ∂P, ∀ T B : ℝ, 0 < T → 0 < B →
        Tendsto (fun K : ℝ => ENNReal.ofReal (K ^ (-4 : ℝ)) *
          (⨆ q : ↥(timeSpaceBox T K ×ˢ Set.Icc (-B) B),
            ENNReal.ofReal |Z ω (⟨q.1.1, q.2.1.1⟩, q.1.2)|)) atTop (𝓝 0) ∧
        Tendsto (fun K : ℝ => ENNReal.ofReal (K ^ (-4 : ℝ)) *
          (⨆ q : ↥(timeSpaceBox T K ×ˢ Set.Icc (-B) B),
            w (Z ω (⟨q.1.1, q.2.1.1⟩, q.1.2)))) atTop (𝓝 0) := by
  intro Ω _ P _ W hW Z hZ w
  obtain ⟨p₀, -, hGM⟩ := isRnField_sup_moment_le.{u}
  set p : ℝ := max p₀ 2 with hpdef
  have hp2 : 2 ≤ p := le_max_right _ _
  have hp0 : 0 < p := by linarith
  obtain ⟨C, hC, hCm⟩ := hGM p (le_max_left _ _)
  -- the two observables on the integer windows `T = B = m + 2`, `K = N + 2`
  set Y₁ : ℕ → ℕ → Ω → ℝ≥0∞ := fun m N ω =>
    ⨆ q : ↥(timeSpaceBox ((m : ℝ) + 2) ((N : ℝ) + 2) ×ˢ
        Set.Icc (-((m : ℝ) + 2)) ((m : ℝ) + 2)),
      ENNReal.ofReal |Z ω (⟨q.1.1, q.2.1.1⟩, q.1.2)| with hY₁
  set Y₂ : ℕ → ℕ → Ω → ℝ≥0∞ := fun m N ω =>
    ⨆ q : ↥(timeSpaceBox ((m : ℝ) + 2) ((N : ℝ) + 2) ×ˢ
        Set.Icc (-((m : ℝ) + 2)) ((m : ℝ) + 2)),
      w (Z ω (⟨q.1.1, q.2.1.1⟩, q.1.2)) with hY₂
  have hm1 : ∀ m : ℕ, (1 : ℝ) < (m : ℝ) + 2 := fun m => by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  -- the moment bounds of `cor:growth`(i) at the integer windows
  have hmom : ∀ m N : ℕ,
      ∫⁻ ω, Y₁ m N ω ^ p ∂P ≤ ENNReal.ofReal (C * Real.exp (C * ((m : ℝ) + 2) ^ p *
        ((m : ℝ) + 2) ^ (p / 4)) * ((N : ℝ) + 2) ^ (3 * p)) ∧
      ∫⁻ ω, Y₂ m N ω ^ p ∂P ≤ ENNReal.ofReal (C * Real.exp (C * ((m : ℝ) + 2) ^ (2 * p) *
        ((m : ℝ) + 2) ^ (p / 2)) * ((N : ℝ) + 2) ^ (3 * p)) *
          (⨆ (r : ℝ) (hr : r ∈ Set.Icc 0 (2 * ((m : ℝ) + 2))), ∫⁻ ω,
            (if -8 * p = 0 then 1 else if -8 * p < 0 ∧ Z ω (⟨(0, 0, r, 0), hr.1⟩,
              2 * ((m : ℝ) + 2)) ≤ 0 then ∞
              else ENNReal.ofReal |Z ω (⟨(0, 0, r, 0), hr.1⟩, 2 * ((m : ℝ) + 2))| ^ (-8 * p))
                ∂P) ^ (1 / 4 : ℝ) := by
    intro m N
    have h := hCm Ω P W hW Z hZ ((m : ℝ) + 2) ((N : ℝ) + 2) ((m : ℝ) + 2) (hm1 m) (hm1 N)
      (hm1 m)
    dsimp only at h
    obtain ⟨h1, h2, -⟩ := h
    have hpne : p ≠ 0 := hp0.ne'
    have hpnlt : ¬ p < 0 := not_lt.2 hp0.le
    have hnpne : -p ≠ 0 := neg_ne_zero.2 hp0.ne'
    have hnplt : -p < 0 := neg_lt_zero.2 hp0
    refine ⟨le_trans (le_of_eq ?_) h1, le_trans (le_of_eq ?_) h2⟩
    · refine lintegral_congr fun ω => ?_
      simp only [hY₁]
      rw [sg_iSup_rpow _ hp0]
      refine iSup_congr fun q => ?_
      simp only [hpne, hpnlt, false_and, ↓reduceIte]
    · refine lintegral_congr fun ω => ?_
      simp only [hY₂]
      rw [sg_iSup_rpow _ hp0]
      refine iSup_congr fun q => ?_
      simp only [w, hnpne, hnplt, true_and, ↓reduceIte]
      split_ifs with hz
      · exact ENNReal.top_rpow_of_pos hp0
      · rw [← ENNReal.rpow_mul]
        congr 1
        ring
  -- Markov and Borel–Cantelli for each window and threshold
  have key₁ : ∀ m j : ℕ, ∀ᵐ ω ∂P, ∀ᶠ N in atTop,
      Y₁ m N ω < ENNReal.ofReal (((N : ℝ) + 2) ^ (4 : ℝ) / ((j : ℝ) + 1)) := by
    intro m j
    set A : ℝ := C * Real.exp (C * ((m : ℝ) + 2) ^ p * ((m : ℝ) + 2) ^ (p / 4)) with hA
    have hA0 : 0 ≤ A := mul_nonneg hC.le (Real.exp_pos _).le
    have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    refine ae_eventually_lt_of_summable_moment_bound (P := P) (Y := fun N ω => Y₁ m N ω) (p := p)
      (c := fun N => ((N : ℝ) + 2) ^ (4 : ℝ) / ((j : ℝ) + 1))
      (b := fun N => A * ((j : ℝ) + 1) ^ p * ((N : ℝ) + 2) ^ (-p))
      (fun N => ?_) hp0
      (fun N => div_pos (Real.rpow_pos_of_pos (by positivity) _) hj)
      (fun N => mul_nonneg (mul_nonneg hA0 (Real.rpow_nonneg hj.le _))
        (Real.rpow_nonneg (by positivity) _))
      (summable_mul_shift_rpow (by linarith) _) (fun N => ?_)
    · have hmeas := measurable_rnField_box_sup Z hZ.1 ((m : ℝ) + 2) ((N : ℝ) + 2)
        ((m : ℝ) + 2) 1
      simp only [ENNReal.rpow_one] at hmeas
      exact hmeas.aemeasurable
    · refine (hmom m N).1.trans (le_of_eq (congrArg ENNReal.ofReal ?_))
      exact sg_moment_identity (by positivity) hj
  have key₂ : ∀ m j : ℕ, ∀ᵐ ω ∂P, ∀ᶠ N in atTop,
      Y₂ m N ω < ENNReal.ofReal (((N : ℝ) + 2) ^ (4 : ℝ) / ((j : ℝ) + 1)) := by
    intro m j
    have hD := sg_envelope_lt_top P W hW Z hZ (-8 * p) (2 * ((m : ℝ) + 2))
      (2 * ((m : ℝ) + 2)) (by positivity)
    set D := (⨆ (r : ℝ) (hr : r ∈ Set.Icc 0 (2 * ((m : ℝ) + 2))), ∫⁻ ω,
      (if -8 * p = 0 then 1 else if -8 * p < 0 ∧ Z ω (⟨(0, 0, r, 0), hr.1⟩,
        2 * ((m : ℝ) + 2)) ≤ 0 then ∞
        else ENNReal.ofReal |Z ω (⟨(0, 0, r, 0), hr.1⟩, 2 * ((m : ℝ) + 2))| ^ (-8 * p))
          ∂P) with hDdef
    have hD4 : D ^ (1 / 4 : ℝ) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) hD.ne
    set A : ℝ := C * Real.exp (C * ((m : ℝ) + 2) ^ (2 * p) * ((m : ℝ) + 2) ^ (p / 2)) *
      (D ^ (1 / 4 : ℝ)).toReal with hA
    have hA0 : 0 ≤ A :=
      mul_nonneg (mul_nonneg hC.le (Real.exp_pos _).le) ENNReal.toReal_nonneg
    have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    refine ae_eventually_lt_of_summable_moment_bound (P := P) (Y := fun N ω => Y₂ m N ω) (p := p)
      (c := fun N => ((N : ℝ) + 2) ^ (4 : ℝ) / ((j : ℝ) + 1))
      (b := fun N => A * ((j : ℝ) + 1) ^ p * ((N : ℝ) + 2) ^ (-p))
      (fun N => ?_) hp0
      (fun N => div_pos (Real.rpow_pos_of_pos (by positivity) _) hj)
      (fun N => mul_nonneg (mul_nonneg hA0 (Real.rpow_nonneg hj.le _))
        (Real.rpow_nonneg (by positivity) _))
      (summable_mul_shift_rpow (by linarith) _) (fun N => ?_)
    · have hmeas := measurable_rnField_box_inv_sup Z hZ.1 ((m : ℝ) + 2) ((N : ℝ) + 2)
        ((m : ℝ) + 2) 1 one_pos
      exact hmeas.aemeasurable
    · refine (hmom m N).2.trans ?_
      rw [← ENNReal.ofReal_toReal hD4, ← ENNReal.ofReal_mul (by positivity)]
      refine le_of_eq (congrArg ENNReal.ofReal ?_)
      have hx : (0 : ℝ) < (N : ℝ) + 2 := by positivity
      have := sg_moment_identity (A := A) (p := p) hx hj
      rw [← this, hA]
      ring
  have hall : ∀ᵐ ω ∂P, ∀ m j : ℕ, (∀ᶠ N in atTop,
      Y₁ m N ω < ENNReal.ofReal (((N : ℝ) + 2) ^ (4 : ℝ) / ((j : ℝ) + 1))) ∧
      ∀ᶠ N in atTop,
        Y₂ m N ω < ENNReal.ofReal (((N : ℝ) + 2) ^ (4 : ℝ) / ((j : ℝ) + 1)) :=
    ae_all_iff.2 fun m => ae_all_iff.2 fun j => (key₁ m j).and (key₂ m j)
  filter_upwards [hall] with ω hω
  intro T B hT hB
  set m : ℕ := ⌈max T B⌉₊ with hm
  have hTm : T ≤ (m : ℝ) + 2 := by
    have := Nat.le_ceil (max T B)
    have := le_max_left T B
    linarith
  have hBm : B ≤ (m : ℝ) + 2 := by
    have := Nat.le_ceil (max T B)
    have := le_max_right T B
    linarith
  have hKx : ∀ K : ℝ, (m : ℝ) + 2 ≤ K → K ≤ (⌊K⌋₊ : ℝ) + 2 := fun K _ => by
    have := Nat.lt_floor_add_one K
    linarith
  refine ⟨sg_limit (fun j N => Y₁ m N ω) _ m (fun j => (hω m j).1) ?_,
    sg_limit (fun j N => Y₂ m N ω) _ m (fun j => (hω m j).2) ?_⟩
  · intro K hK j
    exact sg_sup_mono (Z ω) (fun z => ENNReal.ofReal |z|) hTm (hKx K hK) hBm
  · intro K hK j
    exact sg_sup_mono (Z ω) w hTm (hKx K hK) hBm

end GreensCDRP
end
