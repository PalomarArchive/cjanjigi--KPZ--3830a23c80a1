module

public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
import GreensCDRP.Chaos.Moment.Compact
import GreensCDRP.Continuity.KCSets
import GreensCDRP.Continuity.OrderedBoxCharts
import GreensCDRP.Continuity.TrimmedKolmogorov
import GreensCDRP.Continuity.Provider.KolmogorovChentsovVersion
import GreensCDRP.External.Provider.MultipleWienerIntegralExists
import GreensCDRP.MeasureTheory.ContinuousMapEvaluation
import GreensCDRP.MeasureTheory.MeasurableExhaustionGlue
import GreensCDRP.WalshChaos.ChaosSumConventions
import GreensCDRP.WalshChaos.PointwiseChaosSum
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Tactic

/-!
# A continuous normalized field measurable for the raw noise

Run 091 interface field_NF. Source: Run 055 route §§2–5, with the audited Run 087 compact
moment feeder. The construction proof is absent; this interface is not a proved theorem.
-/

public section

namespace GreensCDRP

open MeasureTheory

private theorem pow_le_mul_pow_six {a R : ℝ} (ha : 0 ≤ a) (haR : a ≤ R) (hR : 1 ≤ R)
    {e : ℕ} (he6 : 6 ≤ e) (he : e ≤ 84) : a ^ e ≤ R ^ 78 * a ^ 6 := by
  have h1 : a ^ e = a ^ (e - 6) * a ^ 6 := by
    rw [← pow_add, Nat.sub_add_cancel he6]
  rw [h1]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg ha 6)
  calc a ^ (e - 6) ≤ R ^ (e - 6) := pow_le_pow_left₀ ha haR _
    _ ≤ R ^ 78 := pow_le_pow_right₀ hR (by omega)

/-- On the box `|coordinate| ≤ 2ⁿ`, a Kolmogorov–Chentsov moment bound (exponent `γ > 5` in each
of the five coordinates) gives a modification with continuous paths and `m`-measurable
evaluations. -/
private theorem exists_continuous_modification_orderedBox {Ω : Type*}
    {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (hm : m ≤ mΩ) (n : ℕ)
    (X : ↥timeOrderedQuadruples × ℝ → Ω → ℝ) (hX : ∀ q, Measurable[m] (X q))
    (A γ ν : ℝ) (hA : 0 ≤ A) (hγ : 5 < γ) (hν : 0 < ν)
    (hmom : ∀ q₁ q₂ : ↥timeOrderedQuadruples × ℝ,
      |q₁.1.1.1| ≤ (2 : ℝ) ^ n → |q₁.1.1.2.1| ≤ (2 : ℝ) ^ n →
      |q₁.1.1.2.2.1| ≤ (2 : ℝ) ^ n → |q₁.1.1.2.2.2| ≤ (2 : ℝ) ^ n → |q₁.2| ≤ (2 : ℝ) ^ n →
      |q₂.1.1.1| ≤ (2 : ℝ) ^ n → |q₂.1.1.2.1| ≤ (2 : ℝ) ^ n →
      |q₂.1.1.2.2.1| ≤ (2 : ℝ) ^ n → |q₂.1.1.2.2.2| ≤ (2 : ℝ) ^ n → |q₂.2| ≤ (2 : ℝ) ^ n →
      ∫⁻ ω, ENNReal.ofReal (|X q₁ ω - X q₂ ω| ^ ν) ∂P ≤
        ENNReal.ofReal (A * (|q₁.1.1.1 - q₂.1.1.1| ^ γ + |q₁.1.1.2.1 - q₂.1.1.2.1| ^ γ +
          |q₁.1.1.2.2.1 - q₂.1.1.2.2.1| ^ γ + |q₁.1.1.2.2.2 - q₂.1.1.2.2.2| ^ γ +
          |q₁.2 - q₂.2| ^ γ))) :
    ∃ Y : Ω → C(↥{q : ↥timeOrderedQuadruples × ℝ |
          |q.1.1.1| ≤ (2 : ℝ) ^ n ∧ |q.1.1.2.1| ≤ (2 : ℝ) ^ n ∧
          |q.1.1.2.2.1| ≤ (2 : ℝ) ^ n ∧ |q.1.1.2.2.2| ≤ (2 : ℝ) ^ n ∧
          |q.2| ≤ (2 : ℝ) ^ n}, ℝ),
      (∀ q, Measurable[m] fun ω => Y ω q) ∧
      ∀ q, (fun ω => Y ω q) =ᵐ[P] X q.1 := by
  obtain ⟨e, he, -⟩ := exists_ordered_box_kc_homeomorph n
  have hR : (0 : ℝ) < 2 * (2 : ℝ) ^ n := by positivity
  have hc : ∀ r : ↥(kolmogorovChentsovIndexSet 3 0),
      (e r).1.1.1.1 = -(2 : ℝ) ^ n + 2 * (2 : ℝ) ^ n * r.1 3 ∧
      (e r).1.1.1.2.1 = -(2 : ℝ) ^ n + 2 * (2 : ℝ) ^ n * r.1 0 ∧
      (e r).1.1.1.2.2.1 = -(2 : ℝ) ^ n + 2 * (2 : ℝ) ^ n * r.1 4 ∧
      (e r).1.1.1.2.2.2 = -(2 : ℝ) ^ n + 2 * (2 : ℝ) ^ n * r.1 1 ∧
      (e r).1.2 = -(2 : ℝ) ^ n + 2 * (2 : ℝ) ^ n * r.1 2 := by
    intro r
    obtain ⟨h1, h2⟩ := he r
    rw [h1]
    exact ⟨rfl, rfl, rfl, rfl, h2⟩
  have hscale : ∀ a b : ℝ,
      |(-(2 : ℝ) ^ n + 2 * (2 : ℝ) ^ n * a) - (-(2 : ℝ) ^ n + 2 * (2 : ℝ) ^ n * b)| ^ γ =
        (2 * (2 : ℝ) ^ n) ^ γ * |a - b| ^ γ := by
    intro a b
    rw [show (-(2 : ℝ) ^ n + 2 * (2 : ℝ) ^ n * a) - (-(2 : ℝ) ^ n + 2 * (2 : ℝ) ^ n * b) =
      (2 * (2 : ℝ) ^ n) * (a - b) by ring, abs_mul, abs_of_pos hR,
      Real.mul_rpow hR.le (abs_nonneg _)]
  have hexp : (((3 + 2 : ℕ) : ℝ) + (γ - 5)) = γ := by push_cast; ring
  have hA' : 0 ≤ A * (2 * (2 : ℝ) ^ n) ^ γ := mul_nonneg hA (Real.rpow_nonneg hR.le _)
  let X' : ↥(kolmogorovChentsovIndexSet 3 0) → Ω → ℝ := fun r => X (e r).1
  have hmom' : ∀ r s : ↥(kolmogorovChentsovIndexSet 3 0),
      ∫⁻ ω, ENNReal.ofReal (dist (X' s ω) (X' r ω) ^ ν) ∂P ≤
        ENNReal.ofReal (A * (2 * (2 : ℝ) ^ n) ^ γ *
          ∑ i, |s.1 i - r.1 i| ^ (((3 + 2 : ℕ) : ℝ) + (γ - 5))) := by
    intro r s
    obtain ⟨hs1', hs2', hs3', hs4', hs5'⟩ := (e s).2
    obtain ⟨hr1', hr2', hr3', hr4', hr5'⟩ := (e r).2
    have h := hmom (e s).1 (e r).1 hs1' hs2' hs3' hs4' hs5' hr1' hr2' hr3' hr4' hr5'
    obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ := hc s
    obtain ⟨hr1, hr2, hr3, hr4, hr5⟩ := hc r
    rw [hs1, hs2, hs3, hs4, hs5, hr1, hr2, hr3, hr4, hr5, hscale, hscale, hscale, hscale,
      hscale] at h
    simp only [X', Real.dist_eq]
    refine h.trans (le_of_eq ?_)
    rw [hexp, Fin.sum_univ_five]
    ring_nf
  have hsub := kcDyadicSet_subset_kcIndexSet 3 0
  obtain ⟨Y', hY'c, hY'm, hY'eq⟩ := exists_continuous_measurable_kc_trimmed P hm 3 0
    ⟨le_rfl, by norm_num⟩ (fun r => X' ⟨r.1, hsub r.2⟩) (fun r => hX _)
    (A * (2 * (2 : ℝ) ^ n) ^ γ) (γ - 5) ν hA' (by linarith) hν
    (fun r s => hmom' ⟨r.1, hsub r.2⟩ ⟨s.1, hsub s.2⟩)
  have hver := (GreensCDRP.Provider.kolmogorov_chentsov_isModification_of_ae_eq_on_dyadics 3 0 ⟨le_rfl, by norm_num⟩ ℝ Ω P X'
    (fun r => (hX _).mono hm le_rfl) (A * (2 * (2 : ℝ) ^ n) ^ γ) (fun _ => γ - 5) ν
    hA' (fun _ => by linarith) hν hmom' Y' hY'c (fun s => (hY'm s).mono hm le_rfl)
    (fun s hs => hY'eq s hs)).1
  refine ⟨fun ω => ⟨fun q => Y' (e.symm q) ω, (hY'c ω).comp e.symm.continuous⟩,
    fun q => hY'm (e.symm q), fun q => ?_⟩
  filter_upwards [hver (e.symm q)] with ω hω
  simp only [ContinuousMap.coe_mk]
  rw [hω]
  simp only [X', Homeomorph.apply_symm_apply]

/-- The preliminary normalized process: raw-noise measurable at every point, `1 + ` the
normalized chaos sum (for one family `I`) almost surely at every strict point, one on the
diagonal, with the Kolmogorov–Chentsov bound `ν = 84`, exponent `6` on every box. -/
private theorem exists_noise_measurable_chaos_process {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) :
    ∃ I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P),
      (∀ k : ℕ, IsMultipleWienerIntegral P W k (I k)) ∧
      ∃ X : ↥timeOrderedQuadruples × ℝ → Ω → ℝ,
        (∀ q, Measurable[⨆ f : Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
          MeasurableSpace.comap (W f) inferInstance] (X q)) ∧
        (∀ (s y t x β : ℝ) (h : s < t), ∃ V : Lp ℝ 2 P,
          HasChaosSeriesSum P I β (fun k q => rhoK k s y t x q / heat (t - s) (x - y)) V ∧
          X (⟨(s, y, t, x), h.le⟩, β) =ᵐ[P] fun ω => 1 + V ω) ∧
        (∀ (t y x β : ℝ) (ω : Ω), X (⟨(t, y, t, x), le_refl t⟩, β) ω = 1) ∧
        ∀ n : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ q₁ q₂ : ↥timeOrderedQuadruples × ℝ,
          |q₁.1.1.1| ≤ (2 : ℝ) ^ n → |q₁.1.1.2.1| ≤ (2 : ℝ) ^ n →
          |q₁.1.1.2.2.1| ≤ (2 : ℝ) ^ n → |q₁.1.1.2.2.2| ≤ (2 : ℝ) ^ n → |q₁.2| ≤ (2 : ℝ) ^ n →
          |q₂.1.1.1| ≤ (2 : ℝ) ^ n → |q₂.1.1.2.1| ≤ (2 : ℝ) ^ n →
          |q₂.1.1.2.2.1| ≤ (2 : ℝ) ^ n → |q₂.1.1.2.2.2| ≤ (2 : ℝ) ^ n → |q₂.2| ≤ (2 : ℝ) ^ n →
          ∫⁻ ω, ENNReal.ofReal (|X q₁ ω - X q₂ ω| ^ (84 : ℝ)) ∂P ≤
            ENNReal.ofReal (A * (|q₁.1.1.1 - q₂.1.1.1| ^ (6 : ℝ) +
              |q₁.1.1.2.1 - q₂.1.1.2.1| ^ (6 : ℝ) +
              |q₁.1.1.2.2.1 - q₂.1.1.2.2.1| ^ (6 : ℝ) +
              |q₁.1.1.2.2.2 - q₂.1.1.2.2.2| ^ (6 : ℝ) + |q₁.2 - q₂.2| ^ (6 : ℝ))) := by
  have : IsProbabilityMeasure P := hW.2.1.isProbabilityMeasure
  choose I hI using GreensCDRP.Provider.exists_isMultipleWienerIntegral Ω P W hW
  have hpt : ∀ q : ↥timeOrderedQuadruples × ℝ, ∃ V : Lp ℝ 2 P, ∃ g : Ω → ℝ,
      HasChaosSeriesSum P I q.2 (fun k p => rhoK k q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2 p /
        heat (q.1.1.2.2.1 - q.1.1.1) (q.1.1.2.2.2 - q.1.1.2.1)) V ∧
      Measurable[⨆ f : Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
        MeasurableSpace.comap (W f) inferInstance] g ∧
      (fun ω => 1 + V ω) =ᵐ[P] g ∧ (q.1.1.1 = q.1.1.2.2.1 → ∀ ω, g ω = 1) := by
    rintro ⟨⟨⟨s, y, t, x⟩, hst⟩, β⟩
    rcases (show s ≤ t from hst).lt_or_eq with hlt | heq
    · obtain ⟨V, _, hV, _, _, g, hg, hVg⟩ :=
        exists_pointwise_normalized_chaos_noise_version P W hW I hI s y t x β hlt
      exact ⟨V, g, hV, hg, hVg, fun h => absurd h hlt.ne⟩
    · subst heq
      refine ⟨0, fun _ => 1, hasChaosSeriesSum_normalized_diagonal P I s y x β,
        measurable_const, ?_, fun _ _ => rfl⟩
      filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω
      rw [hω, Pi.zero_apply, add_zero]
  choose V g hV hg hVg hdiag using hpt
  refine ⟨I, hI, g, hg, fun s y t x β h => ⟨V (⟨(s, y, t, x), h.le⟩, β),
    hV (⟨(s, y, t, x), h.le⟩, β), (hVg (⟨(s, y, t, x), h.le⟩, β)).symm⟩,
    fun t y x β ω => hdiag (⟨(t, y, t, x), le_refl t⟩, β) rfl ω, fun n => ?_⟩
  obtain ⟨C, hC, hMF⟩ := normalized_chaos_compact_increment_moment_le.{u_1} 84 (by norm_num)
  have hR1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have h2R1 : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ n := by linarith
  have hc : 0 ≤ C * Real.exp (C * ((2 : ℝ) ^ n) ^ 4 * (2 : ℝ) ^ n) *
      ((2 : ℝ) ^ n) ^ (84 : ℕ) := by
    positivity
  refine ⟨C * Real.exp (C * ((2 : ℝ) ^ n) ^ 4 * (2 : ℝ) ^ n) * ((2 : ℝ) ^ n) ^ (84 : ℕ) *
    (2 * (2 : ℝ) ^ n) ^ 78, by positivity, ?_⟩
  intro q₁ q₂ h1s h1y h1t h1x h1b h2s h2y h2t h2x h2b
  have hbd := hMF Ω P W hW I hI ((2 : ℝ) ^ n) ((2 : ℝ) ^ n) ((2 : ℝ) ^ n)
    q₁.1.1.1 q₁.1.1.2.1 q₁.1.1.2.2.1 q₁.1.1.2.2.2 q₁.2
    q₂.1.1.1 q₂.1.1.2.1 q₂.1.1.2.2.1 q₂.1.1.2.2.2 q₂.2 (V q₁) (V q₂)
    hR1 hR1 hR1 q₁.1.2 q₂.1.2 h1s h1t h2s h2t h1y h1x h2y h2x h1b h2b (hV q₁) (hV q₂)
  have hlhs : ∫⁻ ω, ENNReal.ofReal (|g q₁ ω - g q₂ ω| ^ (84 : ℝ)) ∂P =
      ∫⁻ ω, ENNReal.ofReal |(V q₁ : Ω → ℝ) ω - (V q₂ : Ω → ℝ) ω| ^ (84 : ℝ) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hVg q₁, hVg q₂] with ω h1 h2
    rw [← h1, ← h2, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
    congr 3
    ring
  rw [hlhs]
  refine hbd.trans (ENNReal.ofReal_le_ofReal ?_)
  have hd : ∀ a b : ℝ, |a| ≤ (2 : ℝ) ^ n → |b| ≤ (2 : ℝ) ^ n →
      ∀ e : ℕ, 6 ≤ e → e ≤ 84 →
        |a - b| ^ e ≤ (2 * (2 : ℝ) ^ n) ^ 78 * |a - b| ^ 6 := by
    intro a b ha hb e he6 he
    exact pow_le_mul_pow_six (abs_nonneg _)
      ((abs_sub a b).trans (by linarith)) h2R1 he6 he
  have e6 : ∀ a : ℝ, a ^ ((84 : ℝ) / 14) = a ^ (6 : ℕ) := by
    intro a; rw [show (84 : ℝ) / 14 = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have e42 : ∀ a : ℝ, a ^ ((84 : ℝ) / 2) = a ^ (42 : ℕ) := by
    intro a; rw [show (84 : ℝ) / 2 = ((42 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have e84 : ∀ a : ℝ, a ^ (84 : ℝ) = a ^ (84 : ℕ) := by
    intro a; rw [show (84 : ℝ) = ((84 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have e6' : ∀ a : ℝ, a ^ (6 : ℝ) = a ^ (6 : ℕ) := by
    intro a; rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [e6, e6, e42, e42, e84, e84, e6', e6', e6', e6', e6']
  have k1 := hd _ _ h1s h2s 6 le_rfl (by norm_num)
  have k2 := hd _ _ h1t h2t 6 le_rfl (by norm_num)
  have k3 := hd _ _ h1y h2y 42 (by norm_num) (by norm_num)
  have k4 := hd _ _ h1x h2x 42 (by norm_num) (by norm_num)
  have k5 := hd _ _ h1b h2b 84 (by norm_num) le_rfl
  generalize C * Real.exp (C * ((2 : ℝ) ^ n) ^ 4 * (2 : ℝ) ^ n) * ((2 : ℝ) ^ n) ^ (84 : ℕ) = c
    at hc ⊢
  calc c * (|q₁.1.1.1 - q₂.1.1.1| ^ 6 + |q₁.1.1.2.2.1 - q₂.1.1.2.2.1| ^ 6 +
        |q₁.1.1.2.1 - q₂.1.1.2.1| ^ 42 + |q₁.1.1.2.2.2 - q₂.1.1.2.2.2| ^ 42 +
        |q₁.2 - q₂.2| ^ 84)
      ≤ c * ((2 * (2 : ℝ) ^ n) ^ 78 * |q₁.1.1.1 - q₂.1.1.1| ^ 6 +
          (2 * (2 : ℝ) ^ n) ^ 78 * |q₁.1.1.2.2.1 - q₂.1.1.2.2.1| ^ 6 +
          (2 * (2 : ℝ) ^ n) ^ 78 * |q₁.1.1.2.1 - q₂.1.1.2.1| ^ 6 +
          (2 * (2 : ℝ) ^ n) ^ 78 * |q₁.1.1.2.2.2 - q₂.1.1.2.2.2| ^ 6 +
          (2 * (2 : ℝ) ^ n) ^ 78 * |q₁.2 - q₂.2| ^ 6) :=
        mul_le_mul_of_nonneg_left (by linarith) hc
    _ = c * (2 * (2 : ℝ) ^ n) ^ 78 * (|q₁.1.1.1 - q₂.1.1.1| ^ 6 +
          |q₁.1.1.2.1 - q₂.1.1.2.1| ^ 6 + |q₁.1.1.2.2.1 - q₂.1.1.2.2.1| ^ 6 +
          |q₁.1.1.2.2.2 - q₂.1.1.2.2.2| ^ 6 + |q₁.2 - q₂.2| ^ 6) := by ring

/-- A white noise admits a continuous modification of its normalized chaos series, measurable
as a continuous-function-valued map for the raw sigma-algebra generated by that noise. -/
theorem exists_isRnField_noise_measurable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) :
    ∃ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ),
      IsNormalizedGreenField P W Z ∧
      Measurable[⨆ f : Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
        MeasurableSpace.comap (W f) inferInstance] Z := by
  have : IsProbabilityMeasure P := hW.2.1.isProbabilityMeasure
  have hM : (⨆ f : Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
      MeasurableSpace.comap (W f) inferInstance) ≤ ‹MeasurableSpace Ω› :=
    iSup_le fun f => (hW.1 f).comap_le
  obtain ⟨I, hI, X, hXm, hXs, hXd, hXmom⟩ := exists_noise_measurable_chaos_process P W hW
  let K : ℕ → Set (↥timeOrderedQuadruples × ℝ) := fun n => {q |
    |q.1.1.1| ≤ (2 : ℝ) ^ n ∧ |q.1.1.2.1| ≤ (2 : ℝ) ^ n ∧
    |q.1.1.2.2.1| ≤ (2 : ℝ) ^ n ∧ |q.1.1.2.2.2| ≤ (2 : ℝ) ^ n ∧ |q.2| ≤ (2 : ℝ) ^ n}
  have hYex : ∀ n : ℕ, ∃ Y : Ω → C(↥(K n), ℝ),
      (∀ q, Measurable[⨆ f : Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
        MeasurableSpace.comap (W f) inferInstance] fun ω => Y ω q) ∧
      ∀ q, (fun ω => Y ω q) =ᵐ[P] X q.1 := by
    intro n
    obtain ⟨A, hA, hmom⟩ := hXmom n
    exact exists_continuous_modification_orderedBox P hM n X hXm A 6 84 hA
      (by norm_num) (by norm_num) hmom
  choose Y hYm hYX using hYex
  have : LocallyCompactSpace ↥timeOrderedQuadruples := isClosed_orderedQuad.locallyCompactSpace
  have hKmono : Monotone K := by
    intro a b hab q hq
    have h2 : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b := pow_le_pow_right₀ (by norm_num) hab
    exact ⟨hq.1.trans h2, hq.2.1.trans h2, hq.2.2.1.trans h2, hq.2.2.2.1.trans h2,
      hq.2.2.2.2.trans h2⟩
  have hcover : ∀ q : ↥timeOrderedQuadruples × ℝ, ∃ n, q ∈ interior (K n) := by
    intro q
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt
      (|q.1.1.1| + |q.1.1.2.1| + |q.1.1.2.2.1| + |q.1.1.2.2.2| + |q.2|)
      (by norm_num : (1 : ℝ) < 2)
    refine ⟨n, mem_interior.2 ⟨{p : ↥timeOrderedQuadruples × ℝ |
      |p.1.1.1| < (2 : ℝ) ^ n ∧ |p.1.1.2.1| < (2 : ℝ) ^ n ∧
      |p.1.1.2.2.1| < (2 : ℝ) ^ n ∧ |p.1.1.2.2.2| < (2 : ℝ) ^ n ∧ |p.2| < (2 : ℝ) ^ n},
      fun p hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.1.le, hp.2.2.2.1.le, hp.2.2.2.2.le⟩, ?_, ?_⟩⟩
    · simp only [Set.ofPred_and]
      refine IsOpen.inter (isOpen_lt (by fun_prop) continuous_const)
        (IsOpen.inter (isOpen_lt (by fun_prop) continuous_const)
          (IsOpen.inter (isOpen_lt (by fun_prop) continuous_const)
            (IsOpen.inter (isOpen_lt (by fun_prop) continuous_const)
              (isOpen_lt (by fun_prop) continuous_const))))
    · have h1 := abs_nonneg q.1.1.1
      have h2 := abs_nonneg q.1.1.2.1
      have h3 := abs_nonneg q.1.1.2.2.1
      have h4 := abs_nonneg q.1.1.2.2.2
      have h5 := abs_nonneg q.2
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hne : ∀ n, Nonempty ↥(K n) := fun n =>
    ⟨⟨(⟨(0, 0, 0, 0), le_refl (0 : ℝ)⟩, 0), by
      simp only [K, Set.mem_ofPred_eq, abs_zero]
      exact ⟨by positivity, by positivity, by positivity, by positivity, by positivity⟩⟩⟩
  let D : (n : ℕ) → ℕ → ↥(K n) := fun n => TopologicalSpace.denseSeq ↥(K n)
  have hD : ∀ n, DenseRange (D n) := fun n => TopologicalSpace.denseRange_denseSeq ↥(K n)
  have heq : ∀ n j, ∀ᵐ ω ∂P,
      Y n ω (D n j) = Y (n + 1) ω ⟨(D n j).1, hKmono (Nat.le_succ n) (D n j).2⟩ := by
    intro n j
    filter_upwards [hYX n (D n j), hYX (n + 1) ⟨(D n j).1, hKmono (Nat.le_succ n) (D n j).2⟩]
      with ω h1 h2
    exact h1.trans h2.symm
  obtain ⟨Z, hZm, hZY⟩ := exists_measurable_continuous_exhaustion_glue P K hKmono hcover D hD
    Y hYm heq
  have hZX : ∀ q : ↥timeOrderedQuadruples × ℝ, (fun ω => Z ω q) =ᵐ[P] X q := by
    intro q
    obtain ⟨n, hn⟩ := hcover q
    have hqn : q ∈ K n := interior_subset hn
    filter_upwards [hZY n, hYX n ⟨q, hqn⟩] with ω h1 h2
    exact (h1 ⟨q, hqn⟩).trans h2
  refine ⟨Z, ⟨hZm.mono hM le_rfl, I, hI, fun s y t x β h => ⟨?_, ?_, ?_⟩⟩, hZm⟩
  · intro hst
    obtain ⟨V, hV, hXV⟩ := hXs s y t x β hst
    exact ⟨V, hV, (hZX _).trans hXV⟩
  · intro hst
    subst hst
    filter_upwards [hZX (⟨(s, y, s, x), h⟩, β)] with ω hω
    rw [hω]
    exact hXd s y x β ω
  · intro hβ
    subst hβ
    rcases h.lt_or_eq with hlt | hst
    · obtain ⟨V, hV, hXV⟩ := hXs s y t x 0 hlt
      have hV0 := chaosSeriesSum_eq_zero_of_beta_eq_zero P I _ V hV
      subst hV0
      filter_upwards [hZX (⟨(s, y, t, x), h⟩, 0), hXV, Lp.coeFn_zero ℝ 2 P] with ω h1 h2 h3
      rw [h1, h2, h3, Pi.zero_apply, add_zero]
    · subst hst
      filter_upwards [hZX (⟨(s, y, s, x), h⟩, 0)] with ω hω
      rw [hω]
      exact hXd s y x 0 ω

end GreensCDRP

end
