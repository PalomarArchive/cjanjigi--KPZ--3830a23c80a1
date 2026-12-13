module

public import GreensCDRP.Frozen.Assumptions.EndpointInverseTemperatureHolderSeminorm
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.TimeSpaceBox
public import GreensCDRP.Frozen.Assumptions.TimeSpaceGapBox
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.Continuity.RnFieldHolderGap
import GreensCDRP.Continuity.RnSupMeasurability
import GreensCDRP.Continuity.RnSupGrowth
import GreensCDRP.Continuity.RnGrowthGapAux
import GreensCDRP.Probability.MomentGrowth

/-!
# `cor:growth`(iv): growth of the Hölder seminorm on the gap boxes

The printed proof of arXiv:2208.11255v3, lines 1064 and 1094–1106, with L14 amended:
* `prop:rncont`(i) at gap `δ = 1/N` gives moments of order `N^{5p/2}`;
* Markov at `N^7/(j+1)` and Borel–Cantelli give the printed `o(K^7)` growth for
  the countable cofinal exponent family and integer windows;
* pairs with all coordinate differences at most one use the stronger seminorm;
  all other pairs use twice the value supremum, whose `o(K^4)` growth is already proved.
The exponent convention is the approved E11 convention: time below 1/4, space below 1/2.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

@[expose] public section
namespace GreensCDRP
universe u

/-- The gap boxes increase with `T, K, B` and as the gap decreases (lines 1096–1097). -/
private theorem gap_box_mono {T K δ B T' K' δ' B' : ℝ} (hT : T ≤ T') (hK : K ≤ K')
    (hδ : δ' ≤ δ) (hB : B ≤ B') {q : (ℝ × ℝ × ℝ × ℝ) × ℝ}
    (hq : q ∈ timeSpaceGapBox T K δ ×ˢ Set.Icc (-B) B) :
    q ∈ timeSpaceGapBox T' K' δ' ×ˢ Set.Icc (-B') B' := by
  obtain ⟨⟨h0, ⟨hs1, hs2⟩, ⟨ht1, ht2⟩, ⟨hy1, hy2⟩, ⟨hx1, hx2⟩, hg⟩, ⟨hb1, hb2⟩⟩ := hq
  exact ⟨⟨h0, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Monotonicity of the seminorm of one realization in the gap box. -/
private theorem gap_holder_mono (z : C(↥timeOrderedQuadruples × ℝ, ℝ)) (α γ η : ℝ)
    {T K δ B T' K' δ' B' : ℝ} (hT : T ≤ T') (hK : K ≤ K') (hδ : δ' ≤ δ) (hB : B ≤ B') :
    endpointInverseTemperatureHolderSeminorm α γ η (timeSpaceGapBox T K δ ×ˢ Set.Icc (-B) B)
        (fun q => z (⟨q.1.1, le_of_lt (show q.1.1.1 < q.1.1.2.2.1 from q.2.1.1)⟩, q.1.2)) ≤
      endpointInverseTemperatureHolderSeminorm α γ η (timeSpaceGapBox T' K' δ' ×ˢ Set.Icc (-B') B')
        (fun q => z (⟨q.1.1, le_of_lt (show q.1.1.1 < q.1.1.2.2.1 from q.2.1.1)⟩, q.1.2)) := by
  delta endpointInverseTemperatureHolderSeminorm
  refine iSup_le fun p => iSup_le fun q => iSup_le fun hpq => ?_
  refine le_iSup_of_le ⟨p.1, gap_box_mono hT hK hδ hB p.2⟩
    (le_iSup_of_le ⟨q.1, gap_box_mono hT hK hδ hB q.2⟩ (le_iSup_of_le ?_ le_rfl))
  intro h
  exact hpq (Subtype.ext (Subtype.mk.inj h))

/-- The real identity behind the Markov step: `N^p (1/N)^{−3p/2} = N^{−9p/2} N^{7p}`. -/
private theorem gap_moment_identity {x A j p : ℝ} (hx : 0 < x) (hj : 0 < j) :
    A * x ^ p * (1 / x) ^ (-3 * p / 2) =
      A * j ^ p * x ^ (-(9 / 2 * p)) * (x ^ (7 : ℝ) / j) ^ p := by
  have hjp : 0 < j ^ p := Real.rpow_pos_of_pos hj p
  rw [Real.div_rpow (Real.rpow_nonneg hx.le _) hj.le, ← Real.rpow_mul hx.le, one_div,
    Real.inv_rpow hx.le, ← Real.rpow_neg hx.le]
  have e1 : x ^ p * x ^ (-(-3 * p / 2)) = x ^ (p + -(-3 * p / 2)) :=
    (Real.rpow_add hx _ _).symm
  have e2 : x ^ (-(9 / 2 * p)) * x ^ (7 * p) = x ^ (-(9 / 2 * p) + 7 * p) :=
    (Real.rpow_add hx _ _).symm
  have e3 : p + -(-3 * p / 2) = -(9 / 2 * p) + 7 * p := by ring
  calc A * x ^ p * x ^ (-(-3 * p / 2)) = A * (x ^ p * x ^ (-(-3 * p / 2))) := by ring
    _ = A * x ^ (-(9 / 2 * p) + 7 * p) := by rw [e1, e3]
    _ = A * (x ^ (-(9 / 2 * p)) * x ^ (7 * p)) := by rw [e2]
    _ = A * j ^ p * x ^ (-(9 / 2 * p)) * (x ^ (7 * p) / j ^ p) := by
        field_simp

/-- The cofinal exponent family of line 1103 (with E11), indexed from `n + 1`. -/
private theorem gap_cofinal (α γ η : ℝ) (hα : α ∈ Set.Ioo 0 (1 / 4))
    (hγ : γ ∈ Set.Ioo 0 (1 / 2)) (hη : η ∈ Set.Ioo 0 1) :
    ∃ n : ℕ, α < 1 / 4 - (1 / 8 : ℝ) ^ (n + 1) ∧ γ < 1 / 2 - (1 / 4 : ℝ) ^ (n + 1) ∧
      η < 1 - (1 / 2 : ℝ) ^ (n + 1) := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (lt_min (lt_min (sub_pos.2 hα.2) (sub_pos.2 hγ.2)) (sub_pos.2 hη.2))
    (by norm_num : (1 / 2 : ℝ) < 1)
  have h8 : (1 / 8 : ℝ) ^ (n + 1) ≤ (1 / 2) ^ n :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)).trans
      (pow_le_pow_left₀ (by norm_num) (by norm_num) n)
  have h4 : (1 / 4 : ℝ) ^ (n + 1) ≤ (1 / 2) ^ n :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)).trans
      (pow_le_pow_left₀ (by norm_num) (by norm_num) n)
  have h2 : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2) ^ n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
  have m1 := min_le_left (min (1 / 4 - α) (1 / 2 - γ)) (1 - η)
  have m2 := min_le_right (min (1 / 4 - α) (1 / 2 - γ)) (1 - η)
  have m3 := min_le_left (1 / 4 - α) (1 / 2 - γ)
  have m4 := min_le_right (1 / 4 - α) (1 / 2 - γ)
  exact ⟨n, by linarith, by linarith, by linarith⟩

/-- `cor:growth`(iv), with erratum E11: almost surely, for all `T, B > 0` and all exponents
`α ∈ (0, 1/4)`, `γ ∈ (0, 1/2)`, `η ∈ (0, 1)`,
`K^{−7} |𝒵̃|_{C^{α,γ,η}(ℝ⁴_↑(T,K,1/K) × [−B,B])} → 0` as `K → ∞`. -/
theorem isRnField_gap_holder_growth_ae :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      ∀ᵐ ω ∂P, ∀ T B : ℝ, 0 < T → 0 < B →
        ∀ α γ η : ℝ, α ∈ Set.Ioo 0 (1 / 4) → γ ∈ Set.Ioo 0 (1 / 2) →
          η ∈ Set.Ioo 0 1 →
          Tendsto (fun K : ℝ => ENNReal.ofReal (K ^ (-7 : ℝ)) *
            endpointInverseTemperatureHolderSeminorm α γ η (timeSpaceGapBox T K (1 / K) ×ˢ Set.Icc (-B) B)
              (fun q => Z ω (⟨q.1.1, le_of_lt
                (show q.1.1.1 < q.1.1.2.2.1 from q.2.1.1)⟩, q.1.2)))
                  atTop (𝓝 0) := by
  intro Ω _ P _ W hW Z hZ
  -- the cofinal exponents and the moment orders
  set a : ℕ → ℝ := fun n => 1 / 4 - (1 / 8 : ℝ) ^ (n + 1) with ha
  set g : ℕ → ℝ := fun n => 1 / 2 - (1 / 4 : ℝ) ^ (n + 1) with hg
  set e : ℕ → ℝ := fun n => 1 - (1 / 2 : ℝ) ^ (n + 1) with he
  set pp : ℕ → ℝ := fun n => 71 + 10 / (1 / 8 : ℝ) ^ (n + 1) with hpp
  have h8pos : ∀ n : ℕ, 0 < (1 / 8 : ℝ) ^ (n + 1) := fun n => by positivity
  have h8le : ∀ n : ℕ, (1 / 8 : ℝ) ^ (n + 1) ≤ 1 / 8 := fun n =>
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ (Nat.zero_le n))).trans
      (by norm_num)
  have h4le : ∀ n : ℕ, (1 / 4 : ℝ) ^ (n + 1) ≤ 1 / 4 := fun n =>
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ (Nat.zero_le n))).trans
      (by norm_num)
  have h2le : ∀ n : ℕ, (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / 2 := fun n =>
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ (Nat.zero_le n))).trans
      (by norm_num)
  have h84 : ∀ n : ℕ, (1 / 8 : ℝ) ^ (n + 1) ≤ (1 / 4) ^ (n + 1) := fun n =>
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h82 : ∀ n : ℕ, (1 / 8 : ℝ) ^ (n + 1) ≤ (1 / 2) ^ (n + 1) := fun n =>
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hp70 : ∀ n, 70 < pp n := fun n => by
    have : 0 < 10 / (1 / 8 : ℝ) ^ (n + 1) := div_pos (by norm_num) (h8pos n)
    simp only [hpp]; linarith
  have h5p : ∀ n, 5 / pp n < (1 / 8 : ℝ) ^ (n + 1) := fun n => by
    have hp0 : 0 < pp n := by linarith [hp70 n]
    rw [div_lt_iff₀ hp0]
    simp only [hpp]
    rw [mul_add, mul_div_cancel₀ _ (h8pos n).ne']
    nlinarith [h8pos n]
  have haR : ∀ n, a n ∈ Set.Ioo 0 (1 / 4 - 5 / pp n) := fun n =>
    ⟨by simp only [ha]; linarith [h8le n], by simp only [ha]; linarith [h5p n]⟩
  have hgR : ∀ n, g n ∈ Set.Ioo 0 (1 / 2 - 5 / pp n) := fun n =>
    ⟨by simp only [hg]; linarith [h4le n], by simp only [hg]; linarith [h5p n, h84 n]⟩
  have heR : ∀ n, e n ∈ Set.Ioo 0 (1 - 5 / pp n) := fun n =>
    ⟨by simp only [he]; linarith [h2le n], by simp only [he]; linarith [h5p n, h82 n]⟩
  -- the seminorm at the cofinal exponents on the integer windows
  set Y : ℕ → ℕ → ℕ → Ω → ℝ≥0∞ := fun n m N ω =>
    endpointInverseTemperatureHolderSeminorm (a n) (g n) (e n)
      (timeSpaceGapBox ((m : ℝ) + 2) ((N : ℝ) + 2) (1 / ((N : ℝ) + 2)) ×ˢ
        Set.Icc (-((m : ℝ) + 2)) ((m : ℝ) + 2))
      (fun q => Z ω (⟨q.1.1, le_of_lt (show q.1.1.1 < q.1.1.2.2.1 from q.2.1.1)⟩, q.1.2))
    with hY
  -- Markov and Borel–Cantelli for each exponent index, window and threshold
  have key : ∀ n m j : ℕ, ∀ᵐ ω ∂P, ∀ᶠ N in atTop,
      Y n m N ω < ENNReal.ofReal (((N : ℝ) + 2) ^ (7 : ℝ) / ((j : ℝ) + 1)) := by
    intro n m j
    obtain ⟨C, hC, hmom⟩ := isRnField_holder_gap_moment_le (pp n) (a n) (g n) (e n) (hp70 n)
      (haR n) (hgR n) (heR n)
    have hp0 : 0 < pp n := by linarith [hp70 n]
    set A : ℝ := C * Real.exp (C * ((m : ℝ) + 2) ^ (pp n) * ((m : ℝ) + 2) ^ (pp n / 4)) with hA
    have hA0 : 0 ≤ A := mul_nonneg hC.le (Real.exp_pos _).le
    have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    refine ae_eventually_lt_of_summable_moment_bound (P := P) (Y := fun N ω => Y n m N ω) (p := pp n)
      (c := fun N => ((N : ℝ) + 2) ^ (7 : ℝ) / ((j : ℝ) + 1))
      (b := fun N => A * ((j : ℝ) + 1) ^ (pp n) * ((N : ℝ) + 2) ^ (-(9 / 2 * pp n)))
      (fun N => (measurable_rnField_gap_holder Z hZ.1 _ _ _ _ _ _ _).aemeasurable) hp0
      (fun N => div_pos (Real.rpow_pos_of_pos (by positivity) _) hj)
      (fun N => mul_nonneg (mul_nonneg hA0 (Real.rpow_nonneg hj.le _))
        (Real.rpow_nonneg (by positivity) _))
      (summable_mul_shift_rpow (by linarith [hp70 n]) _) ?_
    intro N
    have hx : (0 : ℝ) < (N : ℝ) + 2 := by positivity
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + 2 := by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have hN1 : (1 : ℝ) ≤ (N : ℝ) + 2 := by
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      linarith
    have hδ : 1 / ((N : ℝ) + 2) ∈ Set.Ioo 0 1 :=
      ⟨by positivity, (div_lt_one hx).2 (by
        have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        linarith)⟩
    have h := hmom Ω P W hW Z hZ ((m : ℝ) + 2) ((N : ℝ) + 2) ((m : ℝ) + 2)
      (1 / ((N : ℝ) + 2)) hm1 hN1 hm1 hδ
    refine h.trans (le_of_eq (congrArg ENNReal.ofReal ?_))
    exact gap_moment_identity hx hj
  have hall : ∀ᵐ ω ∂P, ∀ n m j : ℕ, ∀ᶠ N in atTop,
      Y n m N ω < ENNReal.ofReal (((N : ℝ) + 2) ^ (7 : ℝ) / ((j : ℝ) + 1)) :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun m => ae_all_iff.2 fun j => key n m j
  filter_upwards [hall, isRnField_sup_growth_ae Ω P W hW Z hZ] with ω hω hs
  intro T B hT hB α γ η hα hγ hη
  obtain ⟨n, hαn, hγn, hηn⟩ := gap_cofinal α γ η hα hγ hη
  set m : ℕ := ⌈max T B⌉₊ with hm
  have hTm : T ≤ (m : ℝ) + 2 := by
    have := Nat.le_ceil (max T B)
    have := le_max_left T B
    linarith
  have hBm : B ≤ (m : ℝ) + 2 := by
    have := Nat.le_ceil (max T B)
    have := le_max_right T B
    linarith
  -- Source 1100–1106: the cofinal seminorm has the printed o(K^7) growth.
  have hcofinal : Tendsto (fun K : ℝ => ENNReal.ofReal (K ^ (-7 : ℝ)) *
      endpointInverseTemperatureHolderSeminorm (a n) (g n) (e n) (timeSpaceGapBox T K (1 / K) ×ˢ Set.Icc (-B) B)
        (fun q => Z ω (⟨q.1.1, le_of_lt
          (show q.1.1.1 < q.1.1.2.2.1 from q.2.1.1)⟩, q.1.2))) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨j, hj⟩ : ∃ j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ 7 / ((j : ℝ) + 1)) ≤ ε := by
      rcases eq_or_ne ε ∞ with hεt | hεt
      · exact ⟨0, hεt ▸ le_top⟩
      · have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
        obtain ⟨j, hj⟩ := exists_nat_gt ((2 : ℝ) ^ 7 / ε.toReal)
        refine ⟨j, (ENNReal.ofReal_le_iff_le_toReal hεt).2 ?_⟩
        have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        rw [div_le_iff₀ hj1]
        rw [div_lt_iff₀ hεr] at hj
        nlinarith only [hj, hεr]
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hω n m j)
    filter_upwards [eventually_ge_atTop (max (N₀ : ℝ) 2)] with K hK
    have hKN₀ : (N₀ : ℝ) ≤ K := (le_max_left _ _).trans hK
    have hK2 : 2 ≤ K := (le_max_right _ _).trans hK
    have hK0 : 0 < K := by linarith only [hK2]
    set N : ℕ := ⌊K⌋₊
    have hNN₀ : N₀ ≤ N := Nat.le_floor hKN₀
    set x : ℝ := (N : ℝ) + 2
    have hNK : (N : ℝ) ≤ K := Nat.floor_le hK0.le
    have hKN : K < (N : ℝ) + 1 := Nat.lt_floor_add_one K
    have hKx : K ≤ x := by dsimp only [x]; linarith only [hKN]
    have hx2K : x ≤ 2 * K := by dsimp only [x]; linarith only [hNK, hK2]
    have hx0 : 0 < x := hK0.trans_le hKx
    have hδx : 1 / x ≤ 1 / K := one_div_le_one_div_of_le hK0 hKx
    -- Source 1094–1096: monotonicity extends the integer-window bound to real radii.
    have hmono := gap_holder_mono (Z ω) (a n) (g n) (e n) hTm hKx hδx hBm
    have hbc := hN₀ N hNN₀
    have hbound : endpointInverseTemperatureHolderSeminorm (a n) (g n) (e n)
        (timeSpaceGapBox T K (1 / K) ×ˢ Set.Icc (-B) B)
        (fun q => Z ω (⟨q.1.1, le_of_lt
          (show q.1.1.1 < q.1.1.2.2.1 from q.2.1.1)⟩, q.1.2)) ≤
        ENNReal.ofReal (x ^ (7 : ℝ) / ((j : ℝ) + 1)) := hmono.trans hbc.le
    calc ENNReal.ofReal (K ^ (-7 : ℝ)) *
          endpointInverseTemperatureHolderSeminorm (a n) (g n) (e n) (timeSpaceGapBox T K (1 / K) ×ˢ Set.Icc (-B) B)
            (fun q => Z ω (⟨q.1.1, le_of_lt
              (show q.1.1.1 < q.1.1.2.2.1 from q.2.1.1)⟩, q.1.2))
        ≤ ENNReal.ofReal (K ^ (-7 : ℝ)) *
            ENNReal.ofReal (x ^ (7 : ℝ) / ((j : ℝ) + 1)) := mul_le_mul' le_rfl hbound
      _ = ENNReal.ofReal (K ^ (-7 : ℝ) * (x ^ (7 : ℝ) / ((j : ℝ) + 1))) :=
          (ENNReal.ofReal_mul (Real.rpow_nonneg hK0.le _)).symm
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ 7 / ((j : ℝ) + 1)) := by
          apply ENNReal.ofReal_le_ofReal
          have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
          have ex7 : x ^ (7 : ℝ) = x ^ (7 : ℕ) := by norm_num
          have eK7 : K ^ (-7 : ℝ) = (K ^ (7 : ℕ))⁻¹ := by
            rw [Real.rpow_neg hK0.le]; norm_num
          rw [ex7, eK7]
          have hK7 : 0 < K ^ (7 : ℕ) := by positivity
          have hx7 : x ^ (7 : ℕ) ≤ 2 ^ 7 * K ^ (7 : ℕ) := by
            calc x ^ (7 : ℕ) ≤ (2 * K) ^ (7 : ℕ) := pow_le_pow_left₀ hx0.le hx2K 7
              _ = 2 ^ 7 * K ^ (7 : ℕ) := by ring
          have hlhs : (K ^ (7 : ℕ))⁻¹ * (x ^ (7 : ℕ) / ((j : ℝ) + 1)) =
              (x ^ (7 : ℕ) / K ^ (7 : ℕ)) / ((j : ℝ) + 1) := by ring
          rw [hlhs]
          apply div_le_div_of_nonneg_right _ hj1.le
          exact (div_le_iff₀ hK7).2 hx7
      _ ≤ ε := hj
  -- Source 1064: o(K^4) value growth also gives o(K^7) value growth.
  let S : ℝ → ℝ≥0∞ := fun K => ⨆ q : ↥(timeSpaceBox T K ×ˢ Set.Icc (-B) B),
    ENNReal.ofReal |Z ω (⟨q.1.1, q.2.1.1⟩, q.1.2)|
  have hvalue : Tendsto (fun K => ENNReal.ofReal (K ^ (-7 : ℝ)) * S K) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hs T B hT hB).1
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with K hK
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le hK (by norm_num : (-7 : ℝ) ≤ -4))) le_rfl
  have htwovalue : Tendsto (fun K => ENNReal.ofReal (K ^ (-7 : ℝ)) * (2 * S K))
      atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul hvalue (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ∞))
    simpa only [mul_zero, mul_left_comm] using h
  -- L14, source 1096–1106: the small/large split bounds the weaker seminorm by this maximum.
  have hmax := htwovalue.max hcofinal
  simp only [max_self] at hmax
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmax
    (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun K => ?_)
  have hcmp := holderSYTXB_le_max_sup
    (timeSpaceGapBox T K (1 / K) ×ˢ Set.Icc (-B) B)
    (fun q => Z ω (⟨q.1.1, le_of_lt
      (show q.1.1.1 < q.1.1.2.2.1 from q.2.1.1)⟩, q.1.2))
    hα.1 hαn.le hγ.1 hγn.le hη.1 hηn.le
  have hsup : (⨆ q : ↥(timeSpaceGapBox T K (1 / K) ×ˢ Set.Icc (-B) B),
      ENNReal.ofReal |Z ω (⟨q.1.1, le_of_lt
        (show q.1.1.1 < q.1.1.2.2.1 from q.2.1.1)⟩, q.1.2)|) ≤ S K := by
    refine iSup_le fun q => ?_
    exact le_iSup_of_le ⟨q.1, ⟨⟨le_of_lt (show q.1.1.1 < q.1.1.2.2.1 from q.2.1.1), q.2.1.2.1, q.2.1.2.2.1,
      q.2.1.2.2.2.1, q.2.1.2.2.2.2.1⟩, q.2.2⟩⟩ le_rfl
  rw [← mul_max]
  exact mul_le_mul' le_rfl (hcmp.trans (max_le_max (mul_le_mul' le_rfl hsup) le_rfl))

end GreensCDRP
end
