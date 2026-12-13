module
public import GreensCDRP.Chaos.Moment.EndpointFourthAux
public import GreensCDRP.Chaos.Moment.PositiveEnvelope

/-!
# CDRP coordinate endpoint bounds and field transfer

L15, amended 2026-12-08: the coordinate decomposition in `prop:nogapbd` and
`prop:rncont` uses the printed time coefficient and radius-free space and temperature bounds.
-/

open MeasureTheory
open scoped ENNReal
@[expose] public section
namespace GreensCDRP.CoordinateBounds
universe u

/-! ### Positions at a fixed temperature -/

/-- The position bounds for ordered starts `s₁ ≤ s₂`: every duration stays at most `T`. (`prop:nogapbd`, amended L15). -/
lemma pos_ordered {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ}
    {I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)}
    {V : ℝ → ℝ → ℝ → ℝ → ℝ → Lp ℝ 2 P} {p c d : ℝ}
    (hW : IsWhiteNoise P W) (hI : ∀ k, IsMultipleWienerIntegral P W k (I k))
    (hV : FamHyp P I V) (hp : 2 < p) (hc : 0 < c) (hd : 0 < d)
    (htime : TimeHyp P V p c) (hspace : SpaceHyp P V p d)
    (β T K s₁ y₁ t₁ x₁ s₂ y₂ t₂ x₂ : ℝ) (hT : 1 ≤ T) (hK : 1 ≤ K) (h₁ : s₁ ≤ t₁)
    (h₂ : s₂ ≤ t₂) (hT₁ : t₁ - s₁ ≤ T) (hT₂ : t₂ - s₂ ≤ T) (hK₁₁ : |x₁ - y₁| ≤ K)
    (hK₁₂ : |x₁ - y₂| ≤ K) (hs : s₁ ≤ s₂) :
    (∫⁻ ω, ENNReal.ofReal |V β s₁ y₁ t₁ x₁ ω - V β s₂ y₂ t₂ x₂ ω| ^ p ∂P ≤
      ENNReal.ofReal ((2 ^ p) ^ 5 * (c + d) * |β| ^ p *
        (T ^ p * K ^ p * (|s₁ - s₂| ^ (p / 14) + |t₁ - t₂| ^ (p / 14)) +
          |y₁ - y₂| ^ (p / 2) + |x₁ - x₂| ^ (p / 2))) * env P V p β T) ∧
    (∀ δ ∈ Set.Ioo (0 : ℝ) 1, δ < t₁ - s₁ → δ < t₂ - s₂ →
      ∫⁻ ω, ENNReal.ofReal |V β s₁ y₁ t₁ x₁ ω - V β s₂ y₂ t₂ x₂ ω| ^ p ∂P ≤
        ENNReal.ofReal ((2 ^ p) ^ 5 * (c + d) * |β| ^ p * δ ^ (-3 * p / 2) *
          (T ^ p * K ^ p * (|s₁ - s₂| ^ (p / 4) + |t₁ - t₂| ^ (p / 4)) +
            |y₁ - y₂| ^ (p / 2) + |x₁ - x₂| ^ (p / 2))) * env P V p β T) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hK₁₁' : |y₁ - x₁| ≤ K := by rwa [abs_sub_comm]
  -- Move the start first in `eq:H-1` so the intermediate duration stays below T.
  -- For [0, 1] and [1/2, 3/2], moving the end first would give duration 3/2 > T = 1.
  have hintermediate : t₁ - s₂ ≤ T := (sub_le_sub_left hs t₁).trans hT₁
  refine ⟨?_, fun δ hδ hδ₁ hδ₂ => ?_⟩
  · rcases lt_or_ge s₂ t₁ with hov | hdis
    · -- overlapping intervals: (s₁, t₁) → (s₂, t₁) → (s₂, t₂)
      have m1 := (start_move hW hI hV hp hc hd htime hspace β T K s₁ y₁ s₂ y₂ t₁ x₁ hT hK h₁ hov.le
        hT₁ hintermediate hK₁₁').1
      have m2 := (end_move hW hI hV hp hc hd htime hspace β T K s₂ y₂ t₁ x₁ t₂ x₂ hT hK hov.le h₂
        hintermediate hT₂ hK₁₂).1
      refine (tri_bound hp1 (aem_coe _) (aem_coe _) (by positivity) (by positivity) m1
        m2).trans (ofReal_mul_le _ ?_)
      exact overlapping_interval_coefficients_le hp1 hc.le hd.le (by positivity) (by positivity) (by positivity)
        (by positivity) (by positivity) (by positivity) (by positivity)
    · -- disjoint intervals: compare each endpoint with its diagonal value
      obtain ⟨hd1, hd2⟩ := disjoint_interval_duration_control s₁ s₂ t₁ t₂ hdis
      have o1 := (one_bound hW hI hV hp hc htime β T K s₁ y₁ t₁ x₁ hT hK h₁ hT₁).1
      have o2 := (one_bound hW hI hV hp hc htime β T K s₂ y₂ t₂ x₂ hT hK h₂ hT₂).1
      refine (tri_bound0 hp1 (aem_coe _) (by positivity) (by positivity) o1 o2).trans
        (ofReal_mul_le _ ?_)
      have hm1 : (t₁ - s₁) ^ (p / 14) ≤ |s₁ - s₂| ^ (p / 14) :=
        Real.rpow_le_rpow (by linarith) hd1 (by positivity)
      have hm2 : (t₂ - s₂) ^ (p / 14) ≤ |t₁ - t₂| ^ (p / 14) :=
        Real.rpow_le_rpow (by linarith) hd2 (by positivity)
      exact disjoint_interval_coefficients_le hp1 hc.le hd.le (by positivity) (by positivity) (by positivity)
        (by positivity) (by positivity) (Real.rpow_nonneg (by linarith) _)
        (Real.rpow_nonneg (by linarith) _) hm1 hm2
  · have hδ0 : 0 < δ := hδ.1
    have hΔ1 : 1 ≤ δ ^ (-3 * p / 2) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ0 hδ.2.le (by linarith)
    rcases lt_or_ge |s₁ - s₂| (δ / 2) with hclose | hfar
    · -- close starts: the same path keeps every duration in `[δ/2, T]`
      have hcore := common_core_gap_of_close_starts s₁ s₂ t₁ t₂ δ hδ₁ hδ₂ hclose
      rw [max_eq_right hs] at hcore
      have hc1 : δ / 2 < t₁ - s₂ := by linarith [min_le_left t₁ t₂]
      have hc2 : δ / 2 < t₂ - s₂ := by linarith [min_le_right t₁ t₂]
      have hov : s₂ ≤ t₁ := by linarith
      have m1 := (start_move hW hI hV hp hc hd htime hspace β T K s₁ y₁ s₂ y₂ t₁ x₁ hT hK h₁ hov
        hT₁ hintermediate hK₁₁').2 δ hδ (by linarith) hc1.le
      have m2 := (end_move hW hI hV hp hc hd htime hspace β T K s₂ y₂ t₁ x₁ t₂ x₂ hT hK hov h₂
        hintermediate hT₂ hK₁₂).2 δ hδ hc1.le hc2.le
      refine (tri_bound hp1 (aem_coe _) (aem_coe _) (by positivity) (by positivity) m1
        m2).trans (ofReal_mul_le _ ?_)
      exact close_start_coefficients_le hp1 hc.le hd.le (by positivity) hΔ1
        (half_gap_le hp0 hδ0) (by positivity) (by positivity) (by positivity) (by positivity)
        (by positivity) (by positivity)
    · -- far starts: compare each endpoint with its diagonal value
      have o1 := (one_bound hW hI hV hp hc htime β T K s₁ y₁ t₁ x₁ hT hK h₁ hT₁).2
      have o2 := (one_bound hW hI hV hp hc htime β T K s₂ y₂ t₂ x₂ hT hK h₂ hT₂).2
      refine (tri_bound0 hp1 (aem_coe _) (by positivity) (by positivity) o1 o2).trans
        (ofReal_mul_le _ ?_)
      exact far_start_coefficients_le hp1 hc.le hd.le (by positivity) (by positivity) (by positivity)
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (far_real hp0 hδ0 hδ.2 hfar)

/-- The position bounds in general, by symmetry. (`prop:nogapbd`, amended L15). -/
lemma pos_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ}
    {I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)}
    {V : ℝ → ℝ → ℝ → ℝ → ℝ → Lp ℝ 2 P} {p c d : ℝ}
    (hW : IsWhiteNoise P W) (hI : ∀ k, IsMultipleWienerIntegral P W k (I k))
    (hV : FamHyp P I V) (hp : 2 < p) (hc : 0 < c) (hd : 0 < d)
    (htime : TimeHyp P V p c) (hspace : SpaceHyp P V p d)
    (β T K s₁ y₁ t₁ x₁ s₂ y₂ t₂ x₂ : ℝ) (hT : 1 ≤ T) (hK : 1 ≤ K) (h₁ : s₁ ≤ t₁)
    (h₂ : s₂ ≤ t₂) (hT₁ : t₁ - s₁ ≤ T) (hT₂ : t₂ - s₂ ≤ T) (hK₁₁ : |x₁ - y₁| ≤ K)
    (hK₁₂ : |x₁ - y₂| ≤ K) (hK₂₁ : |x₂ - y₁| ≤ K) (hK₂₂ : |x₂ - y₂| ≤ K) :
    (∫⁻ ω, ENNReal.ofReal |V β s₁ y₁ t₁ x₁ ω - V β s₂ y₂ t₂ x₂ ω| ^ p ∂P ≤
      ENNReal.ofReal ((2 ^ p) ^ 5 * (c + d) * |β| ^ p *
        (T ^ p * K ^ p * (|s₁ - s₂| ^ (p / 14) + |t₁ - t₂| ^ (p / 14)) +
          |y₁ - y₂| ^ (p / 2) + |x₁ - x₂| ^ (p / 2))) * env P V p β T) ∧
    (∀ δ ∈ Set.Ioo (0 : ℝ) 1, δ < t₁ - s₁ → δ < t₂ - s₂ →
      ∫⁻ ω, ENNReal.ofReal |V β s₁ y₁ t₁ x₁ ω - V β s₂ y₂ t₂ x₂ ω| ^ p ∂P ≤
        ENNReal.ofReal ((2 ^ p) ^ 5 * (c + d) * |β| ^ p * δ ^ (-3 * p / 2) *
          (T ^ p * K ^ p * (|s₁ - s₂| ^ (p / 4) + |t₁ - t₂| ^ (p / 4)) +
            |y₁ - y₂| ^ (p / 2) + |x₁ - x₂| ^ (p / 2))) * env P V p β T) := by
  rcases le_total s₁ s₂ with hs | hs
  · exact pos_ordered hW hI hV hp hc hd htime hspace β T K s₁ y₁ t₁ x₁ s₂ y₂ t₂ x₂ hT hK h₁ h₂ hT₁
      hT₂ hK₁₁ hK₁₂ hs
  · obtain ⟨k1, k2⟩ := pos_ordered hW hI hV hp hc hd htime hspace β T K s₂ y₂ t₂ x₂ s₁ y₁ t₁ x₁ hT
      hK h₂ h₁ hT₂ hT₁ hK₂₂ hK₂₁ hs
    rw [abs_sub_comm y₂ y₁, abs_sub_comm x₂ x₁, abs_sub_comm t₂ t₁, abs_sub_comm s₂ s₁]
      at k1 k2
    exact ⟨(lintegral_abs_sub_comm _ _ _ _).trans_le k1,
      fun δ hδ hδ₁ hδ₂ => (lintegral_abs_sub_comm _ _ _ _).trans_le (k2 δ hδ hδ₂ hδ₁)⟩

/-! ### The temperature move -/

/-- The temperature change at one endpoint: `normalized_chaos_pair_root_identDistrib`
transfers the pair to the root, `normalized_chaos_temperature_increment_fourth_le` bounds
its increment, while `normalized_chaos_envelope_mono_temperature` and `env_mono`
enlarge the temperature and horizon (`prop:nogapbd`, `lem:betamoment`,
amended L15). -/
lemma temp_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ}
    {I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)}
    {V : ℝ → ℝ → ℝ → ℝ → ℝ → Lp ℝ 2 P} {p c : ℝ}
    (hW : IsWhiteNoise P W) (hI : ∀ k, IsMultipleWienerIntegral P W k (I k))
    (hV : FamHyp P I V) (hp : 2 < p) (hc : 0 < c)
    (htemperature : ∀ β₁ β₂ t : ℝ, 0 ≤ t →
      ∫⁻ ω, ENNReal.ofReal |V β₁ 0 0 t 0 ω - V β₂ 0 0 t 0 ω| ^ p ∂P ≤
        ENNReal.ofReal (c * t ^ (p / 4) * |β₁ - β₂| ^ p * Real.exp (c * β₁ ^ 4 * t)) *
          env P V p β₂ t)
    (hmono : ∀ β B H : ℝ, 0 ≤ H → |β| ≤ B → env P V p β H ≤ env P V p B H)
    (β₁ β₂ B T s y t x : ℝ) (hst : s ≤ t) (hT : t - s ≤ T) (hβ₁ : |β₁| ≤ B)
    (hβ₂ : |β₂| ≤ B) :
    ∫⁻ ω, ENNReal.ofReal |V β₁ s y t x ω - V β₂ s y t x ω| ^ p ∂P ≤
      ENNReal.ofReal (c * T ^ (p / 4) * |β₁ - β₂| ^ p * Real.exp (c * B ^ 4 * T)) *
        env P V p B T := by
  have hp0 : 0 < p := by linarith
  rcases eq_or_lt_of_le hst with rfl | hlt
  · rw [lintegral_diag_left hV p β₁ s y x, lintegral_diag_zero hV hp0]
    exact zero_le
  have h01 : HasChaosSeriesSum P I β₁ (fun k q => rhoK k 0 0 (t - s) 0 q / heat (t - s) 0)
      (V β₁ 0 0 (t - s) 0) := by
    simpa only [sub_zero] using hV β₁ 0 0 (t - s) 0 (by linarith)
  have h02 : HasChaosSeriesSum P I β₂ (fun k q => rhoK k 0 0 (t - s) 0 q / heat (t - s) 0)
      (V β₂ 0 0 (t - s) 0) := by
    simpa only [sub_zero] using hV β₂ 0 0 (t - s) 0 (by linarith)
  have hpair := (normalized_chaos_pair_root_identDistrib P W I s y t x ![β₁, β₂]
    ![V β₁ s y t x, V β₂ s y t x] ![V β₁ 0 0 (t - s) 0, V β₂ 0 0 (t - s) 0] hW
    (fun k _ => hI k) hlt (Fin.forall_fin_two.mpr ⟨hV β₁ s y t x hst, hV β₂ s y t x hst⟩)
    (Fin.forall_fin_two.mpr ⟨h01, h02⟩)).2
  have hu : Measurable fun z : ℝ => ENNReal.ofReal |z| ^ p :=
    (ENNReal.measurable_ofReal.comp continuous_abs.measurable).pow_const p
  have h := (hpair.comp hu).lintegral_eq
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [h]
  refine (htemperature β₁ β₂ (t - s) (by linarith)).trans ?_
  have hT0 : 0 ≤ T := by linarith
  have hB0 : 0 ≤ B := (abs_nonneg β₁).trans hβ₁
  have e1 : (t - s) ^ (p / 4) ≤ T ^ (p / 4) := Real.rpow_le_rpow (by linarith) hT (by positivity)
  have e2 : β₁ ^ 4 ≤ B ^ 4 := by
    have hh := pow_le_pow_left₀ (abs_nonneg β₁) hβ₁ 4
    rwa [Even.pow_abs (by decide : Even 4)] at hh
  have e3 : c * β₁ ^ 4 * (t - s) ≤ c * B ^ 4 * T := by
    have : β₁ ^ 4 * (t - s) ≤ B ^ 4 * T := mul_le_mul e2 hT (by linarith) (by positivity)
    calc c * β₁ ^ 4 * (t - s) = c * (β₁ ^ 4 * (t - s)) := by ring
      _ ≤ c * (B ^ 4 * T) := mul_le_mul_of_nonneg_left this hc.le
      _ = c * B ^ 4 * T := by ring
  have e4 : Real.exp (c * β₁ ^ 4 * (t - s)) ≤ Real.exp (c * B ^ 4 * T) := Real.exp_le_exp.mpr e3
  have e5 : env P V p β₂ (t - s) ≤ env P V p B T :=
    (env_mono P V p β₂ hT).trans (hmono β₂ B T hT0 hβ₂)
  gcongr

/-! ### Transfer to a continuous modification -/

/-- A continuous CDRP field has a five-variable family of centered normalized chaos sums
that represents it pointwise almost surely (`eq:rnchaos`, `prop:rncont`). -/
lemma field_family {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ}
    {Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)} (hZ : IsNormalizedGreenField P W Z) :
    ∃ I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P),
      (∀ k, IsMultipleWienerIntegral P W k (I k)) ∧
      ∃ V : ℝ → ℝ → ℝ → ℝ → ℝ → Lp ℝ 2 P, FamHyp P I V ∧
        ∀ (s y t x β : ℝ) (h : s ≤ t),
          (fun ω => Z ω (⟨(s, y, t, x), h⟩, β)) =ᵐ[P] fun ω => 1 + V β s y t x ω := by
  classical
  obtain ⟨-, I, hI, hpt⟩ := hZ
  have hex : ∀ (b s y t x : ℝ) (h : s ≤ t), ∃ V : Lp ℝ 2 P,
      HasChaosSeriesSum P I b (fun k q => rhoK k s y t x q / heat (t - s) (x - y)) V ∧
        (fun ω => Z ω (⟨(s, y, t, x), h⟩, b)) =ᵐ[P] fun ω => 1 + V ω := by
    intro b s y t x h
    obtain ⟨hlt, heq, -⟩ := hpt s y t x b h
    rcases h.lt_or_eq with hst | hst
    · exact hlt hst
    · refine ⟨0, ?_, ?_⟩
      · subst hst
        exact hasChaosSeriesSum_normalized_diagonal P I s y x b
      · filter_upwards [heq hst, Lp.coeFn_zero ℝ 2 P] with ω hω h0
        rw [hω, h0, Pi.zero_apply, add_zero]
  let V : ℝ → ℝ → ℝ → ℝ → ℝ → Lp ℝ 2 P := fun b s y t x =>
    if h : s ≤ t then Classical.choose (hex b s y t x h) else 0
  refine ⟨I, hI, V, ?_, ?_⟩
  · intro b s y t x h
    simp only [V, h, ↓reduceDIte]
    exact (Classical.choose_spec (hex b s y t x h)).1
  · intro s y t x b h
    simp only [V, h, ↓reduceDIte]
    exact (Classical.choose_spec (hex b s y t x h)).2

/-- The moment envelope of the field is that of its chaos representative. (`prop:nogapbd`, amended L15). -/
lemma env_field {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)} {V : ℝ → ℝ → ℝ → ℝ → ℝ → Lp ℝ 2 P}
    (hrep : ∀ (s y t x β : ℝ) (h : s ≤ t),
      (fun ω => Z ω (⟨(s, y, t, x), h⟩, β)) =ᵐ[P] fun ω => 1 + V β s y t x ω)
    (p β H : ℝ) :
    (⨆ (r : ℝ) (hr : r ∈ Set.Icc 0 H),
      ∫⁻ ω, ENNReal.ofReal |Z ω (⟨(0, 0, r, 0), hr.1⟩, β)| ^ p ∂P) = env P V p β H := by
  unfold env
  refine iSup_congr fun r => iSup_congr fun hr => lintegral_congr_ae ?_
  filter_upwards [hrep 0 0 r 0 β hr.1] with ω h
  rw [h]

/-- Increments of the field are increments of its chaos representative. (`prop:nogapbd`, amended L15). -/
lemma pair_field {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)} {V : ℝ → ℝ → ℝ → ℝ → ℝ → Lp ℝ 2 P}
    (hrep : ∀ (s y t x β : ℝ) (h : s ≤ t),
      (fun ω => Z ω (⟨(s, y, t, x), h⟩, β)) =ᵐ[P] fun ω => 1 + V β s y t x ω)
    (p s₁ y₁ t₁ x₁ β₁ s₂ y₂ t₂ x₂ β₂ : ℝ) (h₁ : s₁ ≤ t₁) (h₂ : s₂ ≤ t₂) :
    ∫⁻ ω, ENNReal.ofReal
        |Z ω (⟨(s₁, y₁, t₁, x₁), h₁⟩, β₁) - Z ω (⟨(s₂, y₂, t₂, x₂), h₂⟩, β₂)| ^ p ∂P =
      ∫⁻ ω, ENNReal.ofReal |V β₁ s₁ y₁ t₁ x₁ ω - V β₂ s₂ y₂ t₂ x₂ ω| ^ p ∂P := by
  refine lintegral_congr_ae ?_
  filter_upwards [hrep s₁ y₁ t₁ x₁ β₁ h₁, hrep s₂ y₂ t₂ x₂ β₂ h₂] with ω e₁ e₂
  rw [e₁, e₂, add_sub_add_left_eq_sub]

/-- On the box `|s|, |t| ≤ T`, `|y|, |x| ≤ K`, durations are at most `2T` and the spatial
displacements at most `2K`. (`prop:nogapbd`, amended L15). -/
lemma box_bounds {T K s₁ y₁ t₁ x₁ s₂ y₂ t₂ x₂ : ℝ} (hs₁ : |s₁| ≤ T) (ht₁ : |t₁| ≤ T)
    (hs₂ : |s₂| ≤ T) (ht₂ : |t₂| ≤ T) (hy₁ : |y₁| ≤ K) (hx₁ : |x₁| ≤ K) (hy₂ : |y₂| ≤ K)
    (hx₂ : |x₂| ≤ K) :
    t₁ - s₁ ≤ 2 * T ∧ t₂ - s₂ ≤ 2 * T ∧ |x₁ - y₁| ≤ 2 * K ∧ |x₁ - y₂| ≤ 2 * K ∧
      |x₂ - y₁| ≤ 2 * K ∧ |x₂ - y₂| ≤ 2 * K := by
  obtain ⟨a1, a2⟩ := abs_le.mp hs₁
  obtain ⟨b1, b2⟩ := abs_le.mp ht₁
  obtain ⟨c1, c2⟩ := abs_le.mp hs₂
  obtain ⟨d1, d2⟩ := abs_le.mp ht₂
  obtain ⟨e1, e2⟩ := abs_le.mp hy₁
  obtain ⟨f1, f2⟩ := abs_le.mp hx₁
  obtain ⟨g1, g2⟩ := abs_le.mp hy₂
  obtain ⟨k1, k2⟩ := abs_le.mp hx₂
  refine ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- The scale factors of the doubled box: `(2T)^p (2K)^p = 2^p 2^p T^p K^p`. (`prop:nogapbd`, amended L15). -/
lemma doubled_scale {p T K : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K) :
    (2 * T) ^ p * (2 * K) ^ p =
      (2 ^ p * 2 ^ p) * (T ^ p * K ^ p) := by
  rw [Real.mul_rpow (by norm_num) hT, Real.mul_rpow (by norm_num) hK]
  ring

/-- The fixed-temperature form on the doubled box. (`prop:nogapbd`, amended L15). -/
lemma fixed_real {κ b F Q R Y X : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hF : 1 ≤ F)
    (hY : 0 ≤ Y) (hX : 0 ≤ X) :
    κ * b * (F * Q * R + Y + X) ≤ κ * F * b * (Q * R + Y + X) := by
  have hFY : Y + X ≤ F * (Y + X) := le_mul_of_one_le_left (by positivity) hF
  have h := mul_le_mul_of_nonneg_left hFY (mul_nonneg hκ hb)
  calc κ * b * (F * Q * R + Y + X) = κ * b * (F * (Q * R)) + κ * b * (Y + X) := by ring
    _ ≤ κ * b * (F * (Q * R)) + κ * b * (F * (Y + X)) := by linarith
    _ = κ * F * b * (Q * R + Y + X) := by ring

/-- A real power of `L ≥ 1` is at most a factorial times `exp L`. (`prop:nogapbd`, amended L15). -/
lemma rpow_le_factorial_mul_exp (L a : ℝ) (hL : 1 ≤ L) :
    L ^ a ≤ ((Nat.ceil a).factorial : ℝ) * Real.exp L := by
  have h1 : L ^ a ≤ L ^ ((Nat.ceil a : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL (Nat.le_ceil a)
  rw [Real.rpow_natCast] at h1
  have h2 := Real.pow_div_factorial_le_exp L (by linarith) (Nat.ceil a)
  have hf : (0 : ℝ) < ((Nat.ceil a).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [div_le_iff₀ hf] at h2
  linarith

/-- The final absorption of the joint estimate into `C e^{C B⁴ T}`. (`prop:nogapbd`, amended L15). -/
lemma joint_real {p W₁ W₂ M c₆ L a b E Q Δβ : ℝ} (hW₁ : 0 ≤ W₁) (hW₂ : 0 ≤ W₂)
    (hM : 0 ≤ M) (hc₆ : 0 ≤ c₆) (hL : 0 ≤ L) (hQ : 0 ≤ Q) (hΔ : 0 ≤ Δβ) (hE0 : 0 ≤ E)
    (ha : a ≤ W₁ * Real.exp ((1 + 2 * c₆) * L) * Δβ)
    (hb : b ≤ W₂ * Real.exp ((1 + 2 * c₆) * L) * Q)
    (hE : E ≤ M * Real.exp (2 * M * L)) :
    2 ^ (p - 1) * (a + b) * E ≤
      (2 ^ (p - 1) * (W₁ + W₂) * M + 1 + 2 * c₆ + 2 * M) *
        Real.exp ((2 ^ (p - 1) * (W₁ + W₂) * M + 1 + 2 * c₆ + 2 * M) * L) * (Q + Δβ) := by
  set e := Real.exp ((1 + 2 * c₆) * L) with he
  have he0 : 0 ≤ e := Real.exp_nonneg _
  have h1 : W₁ * e * Δβ ≤ W₁ * e * (Q + Δβ) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : W₂ * e * Q ≤ W₂ * e * (Q + Δβ) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hab : a + b ≤ (W₁ + W₂) * e * (Q + Δβ) := by nlinarith
  have s1 : 2 ^ (p - 1) * (a + b) ≤ 2 ^ (p - 1) * ((W₁ + W₂) * e * (Q + Δβ)) :=
    mul_le_mul_of_nonneg_left hab (by positivity)
  have s2 := mul_le_mul s1 hE hE0 (by positivity)
  have hexp : e * Real.exp (2 * M * L) = Real.exp ((1 + 2 * c₆ + 2 * M) * L) := by
    rw [he, ← Real.exp_add]; ring_nf
  set C₀ := 2 ^ (p - 1) * (W₁ + W₂) * M + 1 + 2 * c₆ + 2 * M with hC₀
  have hk1 : 2 ^ (p - 1) * (W₁ + W₂) * M ≤ C₀ := by rw [hC₀]; linarith
  have hk2 : Real.exp ((1 + 2 * c₆ + 2 * M) * L) ≤ Real.exp (C₀ * L) := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ hL
    have : 0 ≤ 2 ^ (p - 1) * (W₁ + W₂) * M := by positivity
    rw [hC₀]; linarith
  calc 2 ^ (p - 1) * (a + b) * E
      ≤ 2 ^ (p - 1) * ((W₁ + W₂) * e * (Q + Δβ)) * (M * Real.exp (2 * M * L)) := s2
    _ = 2 ^ (p - 1) * (W₁ + W₂) * M * (e * Real.exp (2 * M * L)) * (Q + Δβ) := by ring
    _ = 2 ^ (p - 1) * (W₁ + W₂) * M * Real.exp ((1 + 2 * c₆ + 2 * M) * L) * (Q + Δβ) := by
        rw [hexp]
    _ ≤ C₀ * Real.exp (C₀ * L) * (Q + Δβ) := by gcongr

/-- The scaling variable `L = B⁴ T` controls every polynomial factor. (`prop:nogapbd`, amended L15). -/
lemma scale_bounds {p T B : ℝ} (hp : 0 < p) (hT : 1 ≤ T) (hB : 1 ≤ B) :
    let L := B ^ 4 * T
    1 ≤ L ∧ T ^ (p / 4) ≤ L ^ (3 * p) ∧ B ^ p * T ^ p ≤ L ^ (3 * p) ∧
      B ^ p ≤ L ^ (3 * p) := by
  intro L
  have hB4 : 1 ≤ B ^ 4 := one_le_pow₀ hB
  have hL1 : 1 ≤ L := one_le_mul_of_one_le_of_one_le hB4 hT
  have hTL : T ≤ L := le_mul_of_one_le_left (by linarith) hB4
  have hBL : B ≤ L := (le_self_pow₀ hB (by norm_num)).trans (le_mul_of_one_le_right
    (by positivity) hT)
  have hL0 : 0 ≤ L := by linarith
  have mono : ∀ x y : ℝ, x ≤ y → L ^ x ≤ L ^ y := fun x y h =>
    Real.rpow_le_rpow_of_exponent_le hL1 h
  refine ⟨hL1, ?_, ?_, ?_⟩
  · exact (Real.rpow_le_rpow (by linarith) hTL (by positivity)).trans (mono _ _ (by linarith))
  · calc B ^ p * T ^ p ≤ L ^ p * L ^ p :=
          mul_le_mul (Real.rpow_le_rpow (by linarith) hBL hp.le)
            (Real.rpow_le_rpow (by linarith) hTL (by positivity)) (by positivity) (by positivity)
      _ = L ^ (p + p) := (Real.rpow_add (by linarith) _ _).symm
      _ ≤ L ^ (3 * p) := mono _ _ (by linarith)
  · exact (Real.rpow_le_rpow (by linarith) hBL hp.le).trans (mono _ _ (by linarith))


/-- The approved full-increment interface follows by enlarging the final coordinate coefficient
(`prop:nogapbd`, amended L15). -/
lemma combined_pos_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ}
    {I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)}
    {V : ℝ → ℝ → ℝ → ℝ → ℝ → Lp ℝ 2 P} {p c d : ℝ}
    (hW : IsWhiteNoise P W) (hI : ∀ k, IsMultipleWienerIntegral P W k (I k))
    (hV : FamHyp P I V) (hp : 2 < p) (hc : 0 < c) (hd : 0 < d)
    (htime : TimeHyp P V p c) (hspace : SpaceHyp P V p d)
    (β T K s₁ y₁ t₁ x₁ s₂ y₂ t₂ x₂ : ℝ) (hT : 1 ≤ T) (hK : 1 ≤ K) (h₁ : s₁ ≤ t₁)
    (h₂ : s₂ ≤ t₂) (hT₁ : t₁ - s₁ ≤ T) (hT₂ : t₂ - s₂ ≤ T) (hK₁₁ : |x₁ - y₁| ≤ K)
    (hK₁₂ : |x₁ - y₂| ≤ K) (hK₂₁ : |x₂ - y₁| ≤ K) (hK₂₂ : |x₂ - y₂| ≤ K) :
    (∫⁻ ω, ENNReal.ofReal |V β s₁ y₁ t₁ x₁ ω - V β s₂ y₂ t₂ x₂ ω| ^ p ∂P ≤
      ENNReal.ofReal ((2 ^ p) ^ 5 * (c + d) * |β| ^ p * T ^ (2 * p) * K ^ p *
        (|y₁ - y₂| ^ (p / 2) + |x₁ - x₂| ^ (p / 2) + |t₁ - t₂| ^ (p / 14) +
          |s₁ - s₂| ^ (p / 14))) * env P V p β T) ∧
    (∀ δ ∈ Set.Ioo (0 : ℝ) 1, δ < t₁ - s₁ → δ < t₂ - s₂ →
      ∫⁻ ω, ENNReal.ofReal |V β s₁ y₁ t₁ x₁ ω - V β s₂ y₂ t₂ x₂ ω| ^ p ∂P ≤
        ENNReal.ofReal ((2 ^ p) ^ 5 * (c + d) * |β| ^ p * T ^ (2 * p) * K ^ p *
          δ ^ (-3 * p / 2) * (|y₁ - y₂| ^ (p / 2) + |x₁ - x₂| ^ (p / 2) +
            |t₁ - t₂| ^ (p / 4) + |s₁ - s₂| ^ (p / 4))) * env P V p β T) := by
  obtain ⟨h₁', h₂'⟩ := pos_bound hW hI hV hp hc hd htime hspace β T K s₁ y₁ t₁ x₁ s₂ y₂ t₂ x₂
    hT hK h₁ h₂ hT₁ hT₂ hK₁₁ hK₁₂ hK₂₁ hK₂₂
  have hp0 : 0 < p := by linarith
  have hG : 1 ≤ T ^ (2 * p) * K ^ p := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow hT (by positivity)) (Real.one_le_rpow hK hp0.le)
  have hGG : T ^ p * K ^ p ≤ T ^ (2 * p) * K ^ p := by
    gcongr
    linarith
  refine ⟨h₁'.trans (ofReal_mul_le _ ?_), fun δ hδ hδ₁ hδ₂ =>
    (h₂' δ hδ hδ₁ hδ₂).trans (ofReal_mul_le _ ?_)⟩
  · have key := position_enlarge (M := (2 ^ p) ^ 5 * (c + d)) (b := |β| ^ p)
      (S := |s₁ - s₂| ^ (p / 14)) (U := |t₁ - t₂| ^ (p / 14))
      (Y := |y₁ - y₂| ^ (p / 2)) (X := |x₁ - x₂| ^ (p / 2))
      (by positivity) (by positivity) hGG hG (by positivity) (by positivity) (by positivity)
      (by positivity)
    nlinarith only [key]
  · have hδ0 : 0 < δ := hδ.1
    have key := position_enlarge (M := (2 ^ p) ^ 5 * (c + d)) (b := |β| ^ p * δ ^ (-3 * p / 2))
      (S := |s₁ - s₂| ^ (p / 4)) (U := |t₁ - t₂| ^ (p / 4))
      (Y := |y₁ - y₂| ^ (p / 2)) (X := |x₁ - x₂| ^ (p / 2))
      (by positivity) (by positivity) hGG hG (by positivity) (by positivity) (by positivity)
      (by positivity)
    nlinarith only [key]

end GreensCDRP.CoordinateBounds
