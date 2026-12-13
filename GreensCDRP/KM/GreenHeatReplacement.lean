module

public import GreensCDRP.KM.GreenHeatReplacementAux2

@[expose] public section

/-! # Heat replacement of Green partitions

Lane B, step 2, of `lm:Z-grid`, including arbitrary positive durations.
The physical log partition is integrable, and all concentration estimates
here are centred at its expectation.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal

namespace GreensCDRP

/-- Past noise up to a slab's right boundary is contained in the join
of the previous past and the new slab. Split each L2 test at the left
boundary and use white-noise linearity; `lm:Z-grid`, lane B. -/
theorem noiseSigma_past_le_sup {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (a b : ℝ) (hab : a < b) :
    noiseSigma P W ⊥ (b : EReal) (EReal.bot_lt_coe b) ≤
      noiseSigma P W ⊥ (a : EReal) (EReal.bot_lt_coe a) ⊔
        noiseSigma P W (a : EReal) (b : EReal) (EReal.coe_lt_coe_iff.mpr hab) := by
  have hnull : nullSigmaAlgebra P ≤
      noiseSigma P W ⊥ (a : EReal) (EReal.bot_lt_coe a) ⊔
        noiseSigma P W (a : EReal) (b : EReal) (EReal.coe_lt_coe_iff.mpr hab) :=
    (nullSigmaAlgebra_le_noiseSigma P W _ _ _).trans le_sup_left
  let S : Set (ℝ × ℝ) := {q | q.1 ≤ a}
  have hS : MeasurableSet S := measurableSet_le measurable_fst measurable_const
  -- The two indicator restrictions are L2 and sum to the original test.
  have hsplit (f : Lp ℝ 2 (volume : Measure (ℝ × ℝ)))
      (hf : f ∈ timeBandL2 ⊥ (b : EReal) (EReal.bot_lt_coe b)) :
      ∃ f₁ f₂ : Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
        f₁ ∈ timeBandL2 ⊥ (a : EReal) (EReal.bot_lt_coe a) ∧
        f₂ ∈ timeBandL2 (a : EReal) (b : EReal) (EReal.coe_lt_coe_iff.mpr hab) ∧
        f = (1 : ℝ) • f₁ + (1 : ℝ) • f₂ := by
    let g₁ := ((Lp.memLp f).indicator hS).toLp (S.indicator (f : ℝ × ℝ → ℝ))
    let g₂ := ((Lp.memLp f).indicator hS.compl).toLp (Sᶜ.indicator (f : ℝ × ℝ → ℝ))
    have he₁ : (g₁ : ℝ × ℝ → ℝ) =ᵐ[volume] S.indicator (f : ℝ × ℝ → ℝ) :=
      ((Lp.memLp f).indicator hS).coeFn_toLp
    have he₂ : (g₂ : ℝ × ℝ → ℝ) =ᵐ[volume] Sᶜ.indicator (f : ℝ × ℝ → ℝ) :=
      ((Lp.memLp f).indicator hS.compl).coeFn_toLp
    refine ⟨g₁, g₂, ?_, ?_, ?_⟩
    · simp only [timeBandL2, Set.mem_ofPred_eq]
      filter_upwards [he₁] with q hq hout
      rw [hq]
      apply Set.indicator_of_notMem
      intro hqa
      exact hout ⟨bot_le, EReal.coe_le_coe_iff.mpr hqa⟩
    · simp only [timeBandL2, Set.mem_ofPred_eq] at hf ⊢
      filter_upwards [he₂, hf] with q hq hfq hout
      rw [hq]
      by_cases hqa : q.1 ≤ a
      · exact Set.indicator_of_notMem (fun hn => (hn : q ∉ S) hqa) _
      · rw [Set.indicator_of_mem hqa]
        exact hfq fun hmem => hout ⟨EReal.coe_le_coe_iff.mpr (le_of_not_ge hqa), hmem.2⟩
    · apply Lp.ext
      filter_upwards [Lp.coeFn_add ((1 : ℝ) • g₁) ((1 : ℝ) • g₂),
        Lp.coeFn_smul (1 : ℝ) g₁, Lp.coeFn_smul (1 : ℝ) g₂, he₁, he₂]
        with q ha hs₁ hs₂ h₁ h₂
      rw [ha, Pi.add_apply, hs₁, hs₂, Pi.smul_apply, Pi.smul_apply, h₁, h₂,
        one_smul, one_smul, Set.indicator_self_add_compl_apply]
  unfold noiseSigma
  refine sup_le (iSup₂_le fun f hf => ?_) hnull
  rw [← measurable_iff_comap_le]
  obtain ⟨f₁, f₂, h₁, h₂, hsum⟩ := hsplit f hf
  have he : W f =ᵐ[P] fun ω => W f₁ ω + W f₂ ω := by
    filter_upwards [hW.2.2.2.1 1 1 f₁ f₂] with ω hω
    rw [hsum, hω, one_mul, one_mul]
  apply measurable_of_ae_eq_of_nullSigmaAlgebra_le P hnull _ (hW.1 f) he
  exact ((measurable_noiseSigma_of_mem_timeBandL2 P W _ _ _ f₁ h₁).mono le_sup_left le_rfl).add
    ((measurable_noiseSigma_of_mem_timeBandL2 P W _ _ _ f₂ h₂).mono le_sup_right le_rfl)

/-- A heat replacement measurable in the exterior bands has the same
conditional mean at the two ends of the removed slab; `lm:Z-grid`, lane B. -/
theorem condExp_past_heat_replacement {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : SpaceTimeNoise Ω)
    (hW : IsWhiteNoise P W) (a b : ℝ) (hab : a < b) {H : Ω → ℝ}
    (hi : Integrable H P)
    (hm : Measurable[noiseSigma P W ⊥ (a : EReal) (EReal.bot_lt_coe a) ⊔
      noiseSigma P W (b : EReal) ⊤ (EReal.coe_lt_top b)] H) :
    P[H | noiseSigma P W ⊥ (b : EReal) (EReal.bot_lt_coe b)] =ᵐ[P]
      P[H | noiseSigma P W ⊥ (a : EReal) (EReal.bot_lt_coe a)] := by
  let A := noiseSigma P W ⊥ (a : EReal) (EReal.bot_lt_coe a)
  let B := @noiseSigma Ω mΩ P W a b (EReal.coe_lt_coe_iff.mpr hab)
  let M := A ⊔ @noiseSigma Ω mΩ P W b ⊤ (EReal.coe_lt_top b)
  let T := @noiseSigma Ω mΩ P W ⊥ b (EReal.bot_lt_coe b)
  let : MeasurableSpace Ω := mΩ
  have hA : A ≤ mΩ := noiseSigma_le P W hW.1 _ _ _
  have hB : B ≤ mΩ := noiseSigma_le P W hW.1 _ _ _
  have hM : M ≤ mΩ := sup_le hA (noiseSigma_le P W hW.1 _ _ _)
  have hT : T ≤ mΩ := noiseSigma_le P W hW.1 _ _ _
  have he := condExp_sup_eq_of_indep P (show A ≤ M from le_sup_left) hM hB
    (indep_noiseSigma_exterior P W hW a b hab).symm hi hm
  have hAT : A ≤ T := noiseSigma_mono P W _ _ le_rfl (EReal.coe_le_coe_iff.mpr hab.le)
  have hTsup : T ≤ A ⊔ B := noiseSigma_past_le_sup P W hW a b hab
  have ht := condExp_condExp_of_le (μ := P) (f := H) hTsup (sup_le hA hB)
  have hmeas : StronglyMeasurable[T] (P[H | A]) := stronglyMeasurable_condExp.mono hAT
  exact ht.symm.trans ((condExp_congr_ae he).trans
    (ae_of_all _ fun ω => congrFun (condExp_of_stronglyMeasurable hT hmeas integrable_condExp) ω))

/-- A positive duration admits exactly its natural ceiling many positive
slabs of length at most one; `lm:Z-grid`, lane B, step 2. -/
theorem exists_unit_slab_grid (s t : ℝ) (hst : s < t) :
    ∃ τ : ℕ → ℝ, τ 0 = s ∧ τ ⌈t - s⌉₊ = t ∧ StrictMono τ ∧
      ∀ i : ℕ, τ (i + 1) - τ i ≤ 1 := by
  let k := ⌈t - s⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (sub_pos.mpr hst)
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let h := (t - s) / k
  have hh : 0 < h := div_pos (sub_pos.mpr hst) hk'
  have hh1 : h ≤ 1 := (div_le_one hk').mpr (Nat.le_ceil (t - s))
  refine ⟨fun i => s + (i : ℝ) * h, by simp only [Nat.cast_zero, zero_mul, add_zero], ?_, ?_, ?_⟩
  · dsimp only [h]
    rw [mul_div_cancel₀ _ hk'.ne']
    exact add_sub_cancel _ _
  · intro i j hij
    exact add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hh) s
  · intro i
    simp only [Nat.cast_add, Nat.cast_one]
    linarith only [hh1]

/-- With a single slab the heat-replaced partition is deterministic.
Its conditional means therefore cancel, and the short-slab moment bound
gives mean-centred concentration; `lm:Z-grid`, lane B, step 2. -/
theorem green_log_short_slab_concentration {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : SpaceTimeNoise Ω)
    (hW : IsWhiteNoise P W) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P W Z) :
    ∃ c : ℝ, 0 < c ∧ ∀ p : ↥strictTimeOrderedQuadruples,
      p.1.2.2.1 - p.1.1 ≤ 1 →
      ∃ m : ℝ, green_log_mean_value P Z p m ∧ ∀ u : ℝ, 0 < u →
        P {ω | 0 < greenFunction (Z ω) 1 p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2 ∧
          u < |Real.log (greenFunction (Z ω) 1
            p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2) - m|} ≤
          ENNReal.ofReal (2 * Real.exp (-c *
            min (u ^ 2 / (⌈p.1.2.2.1 - p.1.1⌉₊ : ℝ)) u)) := by
  obtain ⟨K, _, hK⟩ := green_heat_replacement_one_slab P W hW Z hZ
  let c : ℝ := min ((1 / 2 : ℝ) ^ 2 / (32 * max K 1)) ((1 / 2 : ℝ) / 4)
  refine ⟨c, PathLaws.conditional_bernstein_constant_pos (by norm_num), ?_⟩
  intro p hshort
  let L : Ω → ℝ := fun ω => Real.log
    (greenFunction (Z ω) 1 p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2)
  let H : Fin 1 → Ω → ℝ := fun _ _ =>
    Real.log (heat (p.1.2.2.1 - p.1.1) (p.1.2.2.2 - p.1.2.1))
  have hm := green_log_mean_value_integral P W hW Z hZ p
  refine ⟨∫ ω, L ω ∂P, hm, ?_⟩
  intro u hu
  -- Reveal the only slab between the trivial and the ambient sigma-algebras.
  let F : Filtration ℕ mΩ := {
    seq := fun i => if i = 0 then ⊥ else mΩ
    mono' := by
      intro i j hij
      change (if i = 0 then ⊥ else mΩ) ≤ (if j = 0 then ⊥ else mΩ)
      by_cases hi : i = 0
      · rw [ite_eq_left hi]
        exact bot_le
      · have hj : j ≠ 0 := fun hj => hi (Nat.eq_zero_of_le_zero (hj ▸ hij))
        rw [ite_eq_right hi, ite_eq_right hj]
    le' := fun i => by
      split_ifs
      · exact bot_le
      · exact le_rfl }
  have hstart : F 0 = ⊥ := by
    change (if (0 : ℕ) = 0 then ⊥ else mΩ) = ⊥
    exact ite_eq_left rfl
  have hfinish : F 1 = mΩ := by
    change (if (1 : ℕ) = 0 then ⊥ else mΩ) = mΩ
    exact ite_eq_right (by decide)
  have hmeas : Measurable L := by
    let q : ↥timeOrderedQuadruples :=
      ⟨p.1, (show p.1.1 ≤ p.1.2.2.1 from le_of_lt p.2)⟩
    have heval := (ContinuousMap.measurable_eval (q, (1 : ℝ))).comp hZ.1
    exact (heval.const_mul _).log
  have hmeasF : Measurable[F 1] L := by rw [hfinish]; exact hmeas
  have hcancel (i : Fin 1) :
      P[H i | F (i.1 + 1)] =ᵐ[P] P[H i | F i.1] := by
    rw [condExp_const (F.le _), condExp_const (F.le _)]
  obtain ⟨_, he, hb⟩ := hK p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2 hshort
  have hbound (i : Fin 1) :
      ∀ᵐ ω ∂P, P[fun ω => Real.exp |L ω - H i ω| | F i.1] ω ≤ K := by
    have hi0 : i.1 = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.2)
    change ∀ᵐ ω ∂P, P[fun ω => Real.exp |L ω - H i ω| | F i.1] ω ≤ K
    rw [hi0]
    rw [hstart, condExp_bot]
    exact ae_of_all _ fun _ => hb
  have htail := doob_concentration_of_replacement_errors P F L 1 K (by decide)
    hm.2.1 (by rw [hstart, condExp_bot]) hmeasF H (fun _ => integrable_const _)
    hcancel (fun _ => he) hbound hu.le
  have hceil : ⌈p.1.2.2.1 - p.1.1⌉₊ = 1 := by
    apply Nat.le_antisymm ((Nat.ceil_le).mpr (by exact_mod_cast hshort))
    exact (Nat.ceil_pos.mpr (sub_pos.mpr p.2))
  rw [hceil, Nat.cast_one, div_one]
  have hmono : P {ω | 0 < greenFunction (Z ω) 1
      p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2 ∧ u < |L ω - ∫ η, L η ∂P|} ≤
      P {ω | u ≤ |L ω - ∫ η, L η ∂P|} :=
    measure_mono fun _ hω => hω.2.le
  exact hmono.trans (by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (by simpa only [Nat.cast_one, div_one] using htail))

/-- Time-slab concentration for the CDRP log Green value, centred at its
mean. Heat replacement controls the Doob differences for exactly the natural
ceiling of the duration many slabs; `lm:Z-grid`, lane B, step 2. -/
theorem green_log_slab_concentration_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z) :
    ∃ c : ℝ, 0 < c ∧ ∀ p : ↥strictTimeOrderedQuadruples,
      ∃ m : ℝ, green_log_mean_value P Z p m ∧ ∀ u : ℝ, 0 < u →
        P {ω | 0 < greenFunction (Z ω) 1 p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2 ∧
          u < |Real.log (greenFunction (Z ω) 1
            p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2) - m|} ≤
          ENNReal.ofReal (2 * Real.exp (-c *
            min (u ^ 2 / (⌈p.1.2.2.1 - p.1.1⌉₊ : ℝ)) u)) := by
  classical
  obtain ⟨K, _, hreplacement⟩ := green_heat_replacement_slab P W hW Z hZ
  let c : ℝ := min ((1 / 2 : ℝ) ^ 2 / (32 * max K 1)) ((1 / 2 : ℝ) / 4)
  refine ⟨c, PathLaws.conditional_bernstein_constant_pos (by norm_num), ?_⟩
  rintro ⟨⟨s, y, t, x⟩, hst⟩
  change s < t at hst
  let p : ↥strictTimeOrderedQuadruples := ⟨(s, y, t, x), hst⟩
  let L : Ω → ℝ := fun ω => Real.log (greenFunction (Z ω) 1 s y t x hst)
  have hmean := green_log_mean_value_integral P W hW Z hZ p
  refine ⟨∫ ω, L ω ∂P, hmean, ?_⟩
  intro u hu
  let k := ⌈t - s⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (sub_pos.mpr hst)
  obtain ⟨τ, hτ0, hτk, hτmono, hτshort⟩ := exists_unit_slab_grid s t hst
  -- Reveal past noise at the slab boundaries. Initial past noise is independent of L.
  let F : Filtration ℕ (inferInstance : MeasurableSpace Ω) := {
    seq := fun i => noiseSigma P W ⊥ (τ i : EReal) (EReal.bot_lt_coe _)
    mono' := fun _ _ hij => noiseSigma_mono P W _ _ le_rfl
      (EReal.coe_le_coe_iff.mpr (hτmono.monotone hij))
    le' := fun _ => noiseSigma_le P W hW.1 _ _ _ }
  have hmL : Measurable[noiseSigma P W s t (EReal.coe_lt_coe_iff.mpr hst)] L := by
    exact ((measurable_noiseSigma_rnField_apply P W Z hZ s y t x 1 hst).const_mul
      (heat (t - s) (x - y))).log
  have hfinish : Measurable[F k] L := by
    change Measurable[noiseSigma P W ⊥ (τ k : EReal) (EReal.bot_lt_coe _)] L
    rw [hτk]
    exact hmL.mono (noiseSigma_mono P W _ _ bot_le le_rfl) le_rfl
  have hstart : P[L | F 0] =ᵐ[P] fun _ => ∫ ω, L ω ∂P := by
    change P[L | noiseSigma P W ⊥ (τ 0 : EReal) (EReal.bot_lt_coe _)] =ᵐ[P] _
    rw [hτ0]
    apply condExp_indep_eq (noiseSigma_le P W hW.1 s ⊤ (EReal.coe_lt_top s))
      (noiseSigma_le P W hW.1 ⊥ s (EReal.bot_lt_coe s))
    · exact (hmL.mono (noiseSigma_mono P W _ (EReal.coe_lt_top s) le_rfl le_top) le_rfl).stronglyMeasurable
    · exact (indep_noiseSigma_noiseSigma_top P W hW ⊥ s (EReal.bot_lt_coe s)).symm
  -- Each heat-replaced partition is positive, exterior-measurable and has an integrable log.
  have hsa (i : Fin k) : s ≤ τ i := by
    rw [← hτ0]
    exact hτmono.monotone (Nat.zero_le _)
  have hab (i : Fin k) : τ i < τ (i.1 + 1) := hτmono (Nat.lt_succ_self _)
  have hbt (i : Fin k) : τ (i.1 + 1) ≤ t := by
    rw [← hτk]
    exact hτmono.monotone (Nat.succ_le_of_lt i.2)
  have hHi (i : Fin k) := hreplacement s y (τ i) (τ (i.1 + 1)) t x
    (hsa i) (hab i) (hbt i) (hτshort i)
  choose H hmH hposH hiH heH hbH using hHi
  let Q : Fin k → Ω → ℝ := fun i ω => Real.log (H i ω)
  have hiQ (i : Fin k) : Integrable (Q i) P := hiH i
  have hcancel (i : Fin k) : P[Q i | F (i.1 + 1)] =ᵐ[P] P[Q i | F i.1] := by
    exact condExp_past_heat_replacement P W hW (τ i) (τ (i.1 + 1)) (hab i)
      (hiH i) (hmH i).log
  have heQ (i : Fin k) : Integrable (fun ω => Real.exp |L ω - Q i ω|) P := heH i
  have hbQ (i : Fin k) :
      ∀ᵐ ω ∂P, P[fun η => Real.exp |L η - Q i η| | F i.1] ω ≤ K := by
    exact condExp_le_const_of_le P le_sup_left
      (sup_le (noiseSigma_le P W hW.1 _ _ _) (noiseSigma_le P W hW.1 _ _ _)) (hbH i)
  -- Telescope the mean-centred Doob sum and apply conditional Bernstein to both tails.
  have htail := doob_concentration_of_replacement_errors P F L k K hk hmean.2.1
    hstart hfinish Q hiQ hcancel heQ hbQ hu.le
  have hmono : P {ω | 0 < greenFunction (Z ω) 1 s y t x hst ∧ u < |L ω - ∫ η, L η ∂P|} ≤
      P {ω | u ≤ |L ω - ∫ η, L η ∂P|} := measure_mono fun _ hω => hω.2.le
  exact hmono.trans (by rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal htail)

end GreensCDRP

end
