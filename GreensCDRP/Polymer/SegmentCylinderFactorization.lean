module

public import GreensCDRP.Polymer.SegmentCylinderFactorizationAux
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Bounded cylinder tests for the segment calculation in `prop:polyexist(iii)`. -/

@[expose] public section

namespace GreensCDRP

open MeasureTheory Set
open scoped BigOperators ENNReal

/-- For `prop:polyexist(iii)`, cylinder indicators and their endpoint predictions
are integrable under the supplied path probabilities. -/
theorem segment_cylinder_integrability
    (s u v t : ℝ) (hsu : s ≤ u) (hvt : v ≤ t)
    (huv : u ≤ v) (Q : PathLaw s t) (Qseg : ℝ → ℝ → PathLaw u v)
    (hk : ∀ A : Set (Path u v), MeasurableSet A →
      Measurable (fun p : ℝ × ℝ => (Qseg p.1 p.2).toMeasure A))
    (F : Path u v → ℝ)
    (hF : ∃ (n : ℕ) (τ : Fin n → ↥(Icc u v)) (B : Set (Fin n → ℝ)),
      MeasurableSet B ∧ F = fun X => B.indicator (fun _ => (1 : ℝ)) (fun i => X (τ i))) :
    (∀ a b, Integrable F (Qseg a b).toMeasure) ∧
      Integrable (fun X => F (restrictPath hsu hvt X)) Q.toMeasure ∧
      Integrable (fun X : Path s t => ∫ Y, F Y ∂(Qseg
        (X ⟨u, hsu, huv.trans hvt⟩) (X ⟨v, hsu.trans huv, hvt⟩)).toMeasure)
        Q.toMeasure := by
  obtain ⟨n, τ, B, hB, rfl⟩ := hF
  let A : Set (Path u v) := (fun X => fun i => X (τ i)) ⁻¹' B
  have hA : MeasurableSet A :=
    hB.preimage (Measurable.of_eval fun _ => ContinuousMap.measurable_eval _)
  have hindicator : (fun X : Path u v =>
      B.indicator (fun _ => (1 : ℝ)) (fun i => X (τ i))) =
      A.indicator (fun _ => (1 : ℝ)) := by
    funext X
    exact (Set.indicator_comp_right (fun X : Path u v => fun i => X (τ i))).symm
  rw [hindicator]
  -- Cylinder indicators are bounded and measurable on either path space.
  have hrestrict : Measurable (restrictPath (v := v) hsu hvt) :=
    ContinuousMap.measurable_iff_eval.2 fun r =>
      ContinuousMap.measurable_eval
        (⟨r.1, hsu.trans r.2.1, r.2.2.trans hvt⟩ : ↥(Icc s t))
  have htest : (fun X : Path s t => A.indicator (fun _ => (1 : ℝ))
      (restrictPath hsu hvt X)) =
      ((restrictPath hsu hvt) ⁻¹' A).indicator (fun _ => (1 : ℝ)) := by
    funext X
    exact (Set.indicator_comp_right (restrictPath hsu hvt)).symm
  refine ⟨fun a b => (integrable_const (1 : ℝ)).indicator hA, ?_, ?_⟩
  · rw [htest]
    exact (integrable_const (1 : ℝ)).indicator (hA.preimage hrestrict)
  -- A predicted indicator is the real-valued probability of its cylinder event.
  have hpred (X : Path s t) :
      (∫ Y, A.indicator (fun _ => (1 : ℝ)) Y ∂(Qseg
        (X ⟨u, hsu, huv.trans hvt⟩) (X ⟨v, hsu.trans huv, hvt⟩)).toMeasure) =
      ((Qseg (X ⟨u, hsu, huv.trans hvt⟩)
        (X ⟨v, hsu.trans huv, hvt⟩)).toMeasure A).toReal := by
    exact integral_indicator_one hA
  simp_rw [hpred]
  have hends : Measurable (fun X : Path s t =>
      (X ⟨u, hsu, huv.trans hvt⟩, X ⟨v, hsu.trans huv, hvt⟩)) :=
    (ContinuousMap.measurable_eval _).prodMk (ContinuousMap.measurable_eval _)
  have hmeas := ((hk A hA).comp hends).ennreal_toReal
  apply (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun X => by
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact (measureReal_le_one : ((Qseg _ _).toMeasure A).toReal ≤ 1)

/-- The actual Green density in `prop:polyexist(iii)` (L20) factors on each
middle-coordinate fiber into its outside coefficient and the supplied segment law. -/
theorem p2p_segment_grid_lintegral
    (z : NormalizedGreenFunction) (β s y u v t x : ℝ) (hsu : s < u) (huv : u < v) (hvt : v < t)
    (Q : PathLaw s t) (Qseg : ℝ → ℝ → PathLaw u v)
    (hQ : IsP2PPolymer z β s y t x (hsu.trans (huv.trans hvt)) Q)
    (hpins : Q.toMeasure {X | X ⟨s, le_rfl, (hsu.trans (huv.trans hvt)).le⟩ = y} = 1 ∧
      Q.toMeasure {X | X ⟨t, (hsu.trans (huv.trans hvt)).le, le_rfl⟩ = x} = 1)
    (hseg : ∀ a b, IsP2PPolymer z β u a v b huv (Qseg a b) ∧
      ((Qseg a b).toMeasure {X | X ⟨u, le_rfl, huv.le⟩ = a} = 1 ∧
       (Qseg a b).toMeasure {X | X ⟨v, huv.le, le_rfl⟩ = b} = 1))
    (hk : ∀ A : Set (Path u v), MeasurableSet A →
      Measurable (fun p : ℝ × ℝ => (Qseg p.1 p.2).toMeasure A))
    {k m : ℕ} (i : ℕ) (hj : i + m + 1 < k + 1)
    (τ : Fin (k + 2) → ↥(Icc s t)) (hτ : StrictMono τ)
    (hl : τ 0 = ⟨s, le_rfl, (hsu.trans (huv.trans hvt)).le⟩)
    (hr : τ (Fin.last (k + 1)) = ⟨t, (hsu.trans (huv.trans hvt)).le, le_rfl⟩)
    (σ : Fin (m + 2) → ↥(Icc u v)) (hσ : StrictMono σ)
    (hσl : σ 0 = ⟨u, le_rfl, huv.le⟩) (hσr : σ (Fin.last (m + 1)) = ⟨v, huv.le, le_rfl⟩)
    (hστ : ∀ a, (σ a).1 = (τ ⟨i + a.1, by omega⟩).1)
    (B : Set (Fin (m + 2) → ℝ)) (C : Set (Fin (k + 2) → ℝ))
    (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hCout : ∀ q q' : Fin (k + 2) → ℝ,
      (∀ r, r.1 ≤ i ∨ i + m + 1 ≤ r.1 → q r = q' r) → (q ∈ C ↔ q' ∈ C)) :
    (∫⁻ X, C.indicator 1 (pathGrid τ X) * B.indicator 1
      (fun a => X (τ ⟨i + a.1, by omega⟩)) ∂Q.toMeasure) =
      ∫⁻ X, C.indicator 1 (pathGrid τ X) *
        (Qseg (X (τ ⟨i, by omega⟩)) (X (τ ⟨i + m + 1, by omega⟩))).toMeasure
          ((pathGrid σ) ⁻¹' B) ∂Q.toMeasure := by
  classical
  let I : Fin (k + 2) := ⟨i, by omega⟩
  let J : Fin (k + 2) := ⟨i + m + 1, by omega⟩
  let sh : Fin (m + 2) → Fin (k + 2) := fun a => ⟨i + a.1, by omega⟩
  let ed : Fin (m + 1) → Fin (k + 1) := fun a => ⟨i + a.1, by omega⟩
  let e : Fin m → Fin k := fun a => ⟨i + a.1, by omega⟩
  let S := Finset.univ.image ed
  let T := Finset.univ.image e
  let q : (Fin k → ℝ) → Fin (k + 2) → ℝ := fun w => Fin.cons y (Fin.snoc w x)
  let K (r : Fin (k + 1)) (a b : ℝ) :=
    greenFunction z β (τ r.castSucc).1 a (τ r.succ).1 b (hτ Fin.castSucc_lt_succ)
  let den := greenFunction z β (τ 0).1 y (τ (Fin.last (k + 1))).1 x
    (hτ (show (0 : Fin (k + 2)) < Fin.last (k + 1) by
      simp only [Fin.lt_def, Fin.val_zero, Fin.val_last]; omega))
  let M (q : Fin (k + 2) → ℝ) := greenFunction z β u (q I) v (q J) huv
  let out (q : Fin (k + 2) → ℝ) := ∏ r ∈ Sᶜ, K r (q r.castSucc) (q r.succ)
  let ρ (w : Fin k → ℝ) := ENNReal.ofReal ((∏ r, K r (q w r.castSucc) (q w r.succ)) / den)
  let pad (a b : ℝ) (w : Fin m → ℝ) : Fin (m + 2) → ℝ := Fin.cons a (Fin.snoc w b)
  let R (a b : ℝ) (w : Fin m → ℝ) := ENNReal.ofReal
    ((∏ r : Fin (m + 1), greenFunction z β (σ r.castSucc).1 (pad a b w r.castSucc)
      (σ r.succ).1 (pad a b w r.succ) (hσ Fin.castSucc_lt_succ)) /
      greenFunction z β u a v b huv)
  let A := (pathGrid σ) ⁻¹' B
  let D : (Fin (k + 2) → ℝ) → ℝ≥0∞ := C.indicator 1
  let H : (Fin (k + 2) → ℝ) → ℝ≥0∞ := fun q => B.indicator 1 (q ∘ sh)
  let P : (Fin (k + 2) → ℝ) → ℝ≥0∞ := fun q => (Qseg (q I) (q J)).toMeasure A
  have hq : Measurable q := measurable_segment_pad y x
  have hA : MeasurableSet A := hB.preimage
    (Measurable.of_eval fun _ => ContinuousMap.measurable_eval _)
  have hD : Measurable D := measurable_const.indicator hC
  have hH : Measurable H := (measurable_const.indicator hB).comp
    (Measurable.of_eval fun _ => measurable_pi_apply _)
  have hP : Measurable P := by
    have he : Measurable (fun q : Fin (k + 2) → ℝ => (q I, q J)) :=
      (measurable_pi_apply I).prodMk (measurable_pi_apply J)
    simpa only [P, Function.comp_def] using (hk A hA).comp he
  have hK (r : Fin (k + 1)) : Measurable (fun w => K r (q w r.castSucc) (q w r.succ)) :=
    measurable_segment_green z β _ _ _ _ _
      ((measurable_pi_apply _).comp hq) ((measurable_pi_apply _).comp hq)
  have hρ : Measurable ρ := ((Finset.measurable_prod _ (fun r _ => hK r)).div
    measurable_const).ennreal_ofReal
  have hR (a b : ℝ) : Measurable (R a b) :=
    ((Finset.measurable_prod _ (fun r _ => measurable_segment_green z β _ _ _ _ _
      ((measurable_pi_apply _).comp (measurable_segment_pad a b))
      ((measurable_pi_apply _).comp (measurable_segment_pad a b)))).div
      measurable_const).ennreal_ofReal
  have he : Function.Injective e := by
    intro a b hab
    apply Fin.ext
    have := congrArg Fin.val hab
    dsimp [e] at this
    omega
  have hden : 0 < den := by
    obtain ⟨hd, _, _⟩ := hQ k τ hτ (congrArg Subtype.val hl) (congrArg Subtype.val hr)
    exact segment_green_pos z β _ _ _ _ _ hd
  have hpos (w : Fin k → ℝ) (r : Fin (k + 1)) : 0 ≤ K r (q w r.castSucc) (q w r.succ) := by
    obtain ⟨_, hs, _⟩ := hQ k τ hτ (congrArg Subtype.val hl) (congrArg Subtype.val hr)
    exact (segment_green_pos z β _ _ _ _ _ (hs w r)).le
  have hM (a b : ℝ) : 0 < greenFunction z β u a v b huv := by
    obtain ⟨hd, _, _⟩ := (hseg a b).1 m σ hσ
      (congrArg Subtype.val hσl) (congrArg Subtype.val hσr)
    apply segment_green_pos z β u a v b huv
    simpa only [hσl, hσr, normalizedGreen] using hd
  -- The middle density and its tests are exactly the supplied segment law.
  have hint (a b : ℝ) (L : (Fin (m + 2) → ℝ) → ℝ≥0∞) (hL : Measurable L) :
      (∫⁻ Y, L (pathGrid σ Y) ∂(Qseg a b).toMeasure) =
      ∫⁻ w, R a b w * L (pad a b w) := by
    simpa only [hσl, hσr] using
      p2p_grid_lintegral_local z β u a v b huv (Qseg a b) (hseg a b).1 (hseg a b).2
        σ hσ hσl hσr L hL
  have hmass (a b : ℝ) : (∫⁻ w, R a b w) = 1 := by
    have hh := hint a b (fun _ => 1) measurable_const
    simpa only [lintegral_const, measure_univ, one_mul, mul_one] using hh.symm
  have hpred (q' : Fin (k + 2) → ℝ) :
      P q' = ∫⁻ w, R (q' I) (q' J) w * B.indicator 1 (pad (q' I) (q' J) w) := by
    have hh := hint (q' I) (q' J) (B.indicator 1) (measurable_const.indicator hB)
    rw [← hh]
    calc
      P q' = ∫⁻ Y, A.indicator 1 Y ∂(Qseg (q' I) (q' J)).toMeasure :=
        (lintegral_indicator_one hA).symm
      _ = _ := lintegral_congr fun Y => by
        by_cases hy : pathGrid σ Y ∈ B
        · simp only [Set.indicator_of_mem (show Y ∈ A from hy),
            Set.indicator_of_mem hy, Pi.one_apply]
        · simp only [Set.indicator_of_notMem (show Y ∉ A from hy),
            Set.indicator_of_notMem hy]
  have hS : S = Finset.univ.filter (fun r : Fin (k + 1) => I ≤ r.castSucc ∧ r.castSucc < J) := by
    ext r
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨a, rfl⟩
      change i ≤ i + a.1 ∧ i + a.1 < i + m + 1
      omega
    · intro hh
      have hb : i ≤ r.1 ∧ r.1 < i + m + 1 := hh
      refine ⟨⟨r.1 - i, by omega⟩, ?_⟩
      apply Fin.ext
      dsimp [ed]
      omega
  -- A fixed outside fiber keeps both boundary values and every outside edge fixed.
  have hfix (w w' : Fin k → ℝ) (hw : ∀ r ∉ T, w' r = w r) :
      ∀ r, r.1 ≤ i ∨ i + m + 1 ≤ r.1 → q w' r = q w r := by
    intro r
    refine Fin.cases ?_ (fun b => ?_) r
    · intro _; rfl
    · refine Fin.lastCases ?_ (fun b => ?_) b
      · intro _; simp only [q, Fin.cons_succ, Fin.snoc_last]
      · intro hr'
        simp only [q, Fin.cons_succ, Fin.snoc_castSucc]
        apply hw
        rintro hmem
        obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hmem
        have hv := congrArg Fin.val ha
        dsimp [e] at hv
        simp only [Fin.val_succ, Fin.val_castSucc] at hr'
        omega
  have htuple (w w' : Fin k → ℝ) (hw : ∀ r ∉ T, w' r = w r) :
      (q w' ∘ sh) = pad (q w I) (q w J) (w' ∘ e) := by
    have hb := hfix w w' hw
    have hh := segment_grid_pad_eq i (show i + m + 1 < k + 2 by omega) (q w')
    rw [hb I (Or.inl le_rfl), hb J (Or.inr le_rfl)] at hh
    simp only [Function.comp_def]
    rw [← hh]
    dsimp only [pad]
    apply congrArg (fun a : Fin (m + 1) → ℝ => (Fin.cons (q w I) a : Fin (m + 2) → ℝ))
    apply congrArg (fun a : Fin m → ℝ => (Fin.snoc a (q w J) : Fin (m + 1) → ℝ))
    funext a
    have heq : (⟨i + a.1 + 1, by omega⟩ : Fin (k + 2)) = (e a).succ.castSucc := by
      apply Fin.ext
      rfl
    rw [heq]
    simp only [q, Fin.castSucc_succ, Fin.cons_succ, Fin.snoc_castSucc]
  -- Apply the path marginal once, then integrate out the actual middle density.
  have hraw (L : (Fin (k + 2) → ℝ) → ℝ≥0∞) (hL : Measurable L) :
      (∫⁻ X, L (pathGrid τ X) ∂Q.toMeasure) = ∫⁻ w, ρ w * L (q w) :=
    p2p_grid_lintegral_local z β s y t x _ Q hQ hpins τ hτ hl hr L hL
  change (∫⁻ X, (D (pathGrid τ X) * H (pathGrid τ X)) ∂Q.toMeasure) =
    ∫⁻ X, (D (pathGrid τ X) * P (pathGrid τ X)) ∂Q.toMeasure
  rw [hraw (fun q => D q * H q) (hD.mul hH), hraw (fun q => D q * P q) (hD.mul hP)]
  rw [volume_pi]
  apply lintegral_eq_of_lmarginal_eq T (hρ.mul ((hD.mul hH).comp hq))
    (hρ.mul ((hD.mul hP).comp hq))
  funext w
  let c := ENNReal.ofReal ((out (q w) * M (q w)) / den)
  have hfactor (w' : Fin k → ℝ) (hw : ∀ r ∉ T, w' r = w r) :
      ρ w' = c * R (q w I) (q w J) (w' ∘ e) := by
    have hb := hfix w w' hw
    have ho : out (q w') = out (q w) := by
      dsimp [out]
      rw [hS]
      exact outside_grid_product_congr I J K _ _ (fun r hh => hb r hh)
    have ht := htuple w w' hw
    have hp := segment_grid_product_reindex i (show i + m + 1 < k + 2 by omega) K (q w')
    have hmid : (∏ r ∈ S, K r (q w' r.castSucc) (q w' r.succ)) =
        ∏ r : Fin (m + 1), greenFunction z β (σ r.castSucc).1
          (pad (q w I) (q w J) (w' ∘ e) r.castSucc) (σ r.succ).1
          (pad (q w I) (q w J) (w' ∘ e) r.succ) (hσ Fin.castSucc_lt_succ) := by
      rw [hp]
      apply Finset.prod_congr rfl
      intro r _
      have hv (a : Fin (m + 2)) : q w' (sh a) =
          pad (q w I) (q w J) (w' ∘ e) a := by
        simpa only [Function.comp_apply] using congrFun ht a
      have heL : (ed r).castSucc = sh r.castSucc := rfl
      have heR : (ed r).succ = sh r.succ := by
        apply Fin.ext
        simp only [ed, sh, Fin.val_succ]
        exact Nat.add_assoc i r.1 1
      have hs0 : (τ (ed r).castSucc).1 = (σ r.castSucc).1 :=
        (congrArg (fun a => (τ a).1) heL).trans (hστ r.castSucc).symm
      have hs1 : (τ (ed r).succ).1 = (σ r.succ).1 :=
        (congrArg (fun a => (τ a).1) heR).trans (hστ r.succ).symm
      exact segment_green_congr z β hs0 (hv r.castSucc) hs1 (hv r.succ)
    have hh := p2p_grid_density_cancel S
      (fun r => K r (q w' r.castSucc) (q w' r.succ)) den (M (q w'))
      (hpos w') hden (hM _ _)
    dsimp only [ρ]
    rw [hh]
    change ENNReal.ofReal (out (q w') * M (q w') / den) *
      ENNReal.ofReal ((∏ r ∈ S, K r (q w' r.castSucc) (q w' r.succ)) / M (q w')) = _
    rw [ho, hmid]
    simp only [M, hb I (Or.inl le_rfl), hb J (Or.inr le_rfl)]
    rfl
  have htests (w' : Fin k → ℝ) (hw : ∀ r ∉ T, w' r = w r) :
      D (q w') = D (q w) ∧ H (q w') = B.indicator 1 (pad (q w I) (q w J) (w' ∘ e)) ∧
      P (q w') = P (q w) := by
    have hb := hfix w w' hw
    refine ⟨?_, ?_, ?_⟩
    · simp only [D, Set.indicator_apply, hCout _ _ hb, Pi.one_apply]
    · exact congrArg (B.indicator 1) (htuple w w' hw)
    · dsimp [P]
      rw [hb I (Or.inl le_rfl), hb J (Or.inr le_rfl)]
  have hg : Measurable (fun b => R (q w I) (q w J) b *
      B.indicator 1 (pad (q w I) (q w J) b)) :=
    (hR _ _).mul ((measurable_const.indicator hB).comp (measurable_segment_pad _ _))
  calc
    _ = ∫⁻ b, (c * D (q w)) * (R (q w I) (q w J) b *
        B.indicator 1 (pad (q w I) (q w J) b)) := by
      apply lmarginal_grid_fiber e he w _ _ (measurable_const.mul hg)
      intro w' hw
      simp only [Pi.mul_apply, Function.comp_apply]
      rw [hfactor w' hw, (htests w' hw).1, (htests w' hw).2.1]
      ac_rfl
    _ = (c * D (q w)) * P (q w) := by rw [lintegral_const_mul _ hg, ← hpred]
    _ = ∫⁻ b, (c * D (q w) * P (q w)) * R (q w I) (q w J) b := by
      rw [lintegral_const_mul _ (hR _ _), hmass, mul_one]
    _ = _ := by
      symm
      apply lmarginal_grid_fiber e he w _ _ (measurable_const.mul (hR _ _))
      intro w' hw
      simp only [Pi.mul_apply, Function.comp_apply]
      rw [hfactor w' hw, (htests w' hw).1, (htests w' hw).2.2]
      ac_rfl

/-- `prop:polyexist(iii)` and L20: the actual polymer density gives the
tested conditional segment identity for segment and outside cylinders. -/
theorem p2p_segment_setIntegral_cylinders : ∀ (z : NormalizedGreenFunction) (β s y u v t x : ℝ) (hsu : s < u) (huv : u < v) (hvt : v < t)
    (Q : PathLaw s t) (Qseg : ℝ → ℝ → PathLaw u v),
    IsP2PPolymer z β s y t x (hsu.trans (huv.trans hvt)) Q →
    (Q.toMeasure {X | X ⟨s, le_rfl, (hsu.trans (huv.trans hvt)).le⟩ = y} = 1 ∧ Q.toMeasure {X | X ⟨t, (hsu.trans (huv.trans hvt)).le, le_rfl⟩ = x} = 1) →
    (∀ a b, IsP2PPolymer z β u a v b huv (Qseg a b) ∧
      ((Qseg a b).toMeasure {X | X ⟨u, le_rfl, huv.le⟩ = a} = 1 ∧
       (Qseg a b).toMeasure {X | X ⟨v, huv.le, le_rfl⟩ = b} = 1)) →
    (∀ A : Set (Path u v), MeasurableSet A → Measurable (fun p : ℝ × ℝ => (Qseg p.1 p.2).toMeasure A)) →
    ∀ (F : Path u v → ℝ) (E : Set (Path s t)),
    (∃ (n : ℕ) (τ : Fin n → ↥(Icc u v)) (B : Set (Fin n → ℝ)),
      MeasurableSet B ∧ F = fun X => B.indicator (fun _ => (1 : ℝ)) (fun i => X (τ i))) →
    (∃ (n : ℕ) (τ : Fin n → ↥(Icc s t)) (B : Set (Fin n → ℝ)),
      (∀ i, (τ i).1 ≤ u ∨ v ≤ (τ i).1) ∧ MeasurableSet B ∧
        E = (fun X : Path s t => fun i => X (τ i)) ⁻¹' B) →
    let test := fun X => F (restrictPath hsu.le hvt.le X)
    let pred := fun X : Path s t => ∫ Y, F Y ∂(Qseg
      (X ⟨u, hsu.le, (huv.trans hvt).le⟩) (X ⟨v, (hsu.trans huv).le, hvt.le⟩)).toMeasure
    (∀ a b, Integrable F (Qseg a b).toMeasure) ∧ Integrable test Q.toMeasure ∧
      Integrable pred Q.toMeasure ∧
      (∫ X in E, test X ∂Q.toMeasure) = ∫ X in E, pred X ∂Q.toMeasure := by
  classical
  intro z β s y u v t x hsu huv hvt Q Qseg hQ hpins hseg hk F E hF hE
  have hInt := segment_cylinder_integrability s u v t hsu.le hvt.le huv.le Q Qseg hk F hF
  refine ⟨hInt.1, hInt.2.1, hInt.2.2, ?_⟩
  obtain ⟨nF, τF, BF, hBF, hFeq⟩ := hF
  obtain ⟨nE, τE, BE, hout, hBE, hEeq⟩ := hE
  obtain ⟨k, τ, hτ, hl, hr, I, J, ιF, ιE, _, hIJ, hJ, hU, hV, hιF, hιE⟩ :=
    exists_sorted_segment_grid s u v t hsu huv hvt τF τE hout
  let m := J.1 - I.1 - 1
  have hm : J.1 = I.1 + m + 1 := by
    have hh := Fin.lt_def.mp hIJ
    dsimp [m]
    omega
  have hlast : I.1 + m + 1 < k + 1 := by
    have hh := Fin.lt_def.mp hJ
    simpa only [Fin.val_last, hm] using hh
  have hbound (a : Fin (m + 2)) : I.1 + a.1 < k + 2 := by
    have ha : I.1 + a.1 ≤ I.1 + m + 1 := by
      simpa only [Nat.add_assoc] using Nat.add_le_add_left (Nat.le_of_lt_succ a.isLt) I.1
    exact lt_of_le_of_lt ha (hlast.trans (Nat.lt_succ_self (k + 1)))
  have hshift (a : Fin (m + 2)) : I ≤ (⟨I.1 + a.1, hbound a⟩ : Fin (k + 2)) ∧
      (⟨I.1 + a.1, hbound a⟩ : Fin (k + 2)) ≤ J := by
    refine ⟨Fin.le_def.mpr (Nat.le_add_right I.1 a.1), Fin.le_def.mpr ?_⟩
    have ha : I.1 + a.1 ≤ I.1 + m + 1 := by
      simpa only [Nat.add_assoc] using Nat.add_le_add_left (Nat.le_of_lt_succ a.isLt) I.1
    exact ha.trans_eq hm.symm
  let σ : Fin (m + 2) → ↥(Icc u v) := fun a =>
    ⟨(τ ⟨I.1 + a.1, hbound a⟩).1,
      by rw [← hU]; exact Subtype.coe_le_coe.mpr (hτ.monotone (hshift a).1),
      by rw [← hV]; exact Subtype.coe_le_coe.mpr (hτ.monotone (hshift a).2)⟩
  have hσ : StrictMono σ := by
    intro a b hab
    apply Subtype.coe_lt_coe.mp
    apply Subtype.coe_lt_coe.mpr
    apply hτ
    apply Fin.lt_def.mpr
    have hh := Fin.lt_def.mp hab
    dsimp
    omega
  have hσl : σ 0 = ⟨u, le_rfl, huv.le⟩ := by
    apply Subtype.ext
    simpa only [σ, Fin.val_zero, Nat.add_zero] using hU
  have hσr : σ (Fin.last (m + 1)) = ⟨v, huv.le, le_rfl⟩ := by
    apply Subtype.ext
    change (τ ⟨I.1 + (m + 1), by omega⟩).1 = v
    have hh : (⟨I.1 + (m + 1), by omega⟩ : Fin (k + 2)) = J :=
      Fin.ext (by simpa only [Nat.add_assoc] using hm.symm)
    rw [hh, hV]
  let jF : Fin nF → Fin (m + 2) := fun a => ⟨(ιF a).1 - I.1, by
    have ha := Fin.le_def.mp (hιF a).2.1
    have hb := Fin.le_def.mp (hιF a).2.2
    omega⟩
  have hjF (a : Fin nF) : σ (jF a) = τF a := by
    apply Subtype.ext
    change (τ ⟨I.1 + ((ιF a).1 - I.1), by omega⟩).1 = (τF a).1
    have hh : (⟨I.1 + ((ιF a).1 - I.1), by omega⟩ : Fin (k + 2)) = ιF a :=
      Fin.ext (Nat.add_sub_of_le (Fin.le_def.mp (hιF a).2.1))
    rw [hh]
    exact (hιF a).1
  let B : Set (Fin (m + 2) → ℝ) := (fun q => q ∘ jF) ⁻¹' BF
  let C : Set (Fin (k + 2) → ℝ) := (fun q => q ∘ ιE) ⁻¹' BE
  have hB : MeasurableSet B := hBF.preimage (Measurable.of_eval fun _ => measurable_pi_apply _)
  have hC : MeasurableSet C := hBE.preimage (Measurable.of_eval fun _ => measurable_pi_apply _)
  have hCout (q q' : Fin (k + 2) → ℝ)
      (hq : ∀ r, r.1 ≤ I.1 ∨ I.1 + m + 1 ≤ r.1 → q r = q' r) : q ∈ C ↔ q' ∈ C := by
    have hh : q ∘ ιE = q' ∘ ιE := by
      funext a
      apply hq
      rcases (hιE a).2 with ha | ha
      · exact Or.inl (Fin.le_def.mp ha)
      · exact Or.inr (by rw [← hm]; exact Fin.le_def.mp ha)
    exact Iff.of_eq (congrArg (fun w => w ∈ BE) hh)
  have hNN := p2p_segment_grid_lintegral z β s y u v t x hsu huv hvt Q Qseg hQ hpins hseg hk
    I.1 hlast τ hτ hl hr σ hσ hσl hσr (fun _ => rfl) B C hB hC hCout
  let A : Set (Path u v) := (fun Y => fun a => Y (τF a)) ⁻¹' BF
  have hA : MeasurableSet A := hBF.preimage
    (Measurable.of_eval fun _ => ContinuousMap.measurable_eval _)
  have hAA : (pathGrid σ) ⁻¹' B = A := by
    ext Y
    change (fun a => Y (σ (jF a))) ∈ BF ↔ (fun a => Y (τF a)) ∈ BF
    simp_rw [hjF]
  have hEu : τ (⟨I.1, by omega⟩ : Fin (k + 2)) =
      ⟨u, hsu.le, (huv.trans hvt).le⟩ := Subtype.ext hU
  have hEv : τ (⟨I.1 + m + 1, by omega⟩ : Fin (k + 2)) =
      ⟨v, (hsu.trans huv).le, hvt.le⟩ := by
    have hh : (⟨I.1 + m + 1, by omega⟩ : Fin (k + 2)) = J := Fin.ext hm.symm
    rw [hh]
    exact Subtype.ext hV
  have hDE (X : Path s t) : C.indicator (1 : (Fin (k + 2) → ℝ) → ℝ≥0∞)
      (pathGrid τ X) = E.indicator 1 X := by
    have hh : (pathGrid τ X) ∘ ιE = fun a => X (τE a) := by
      funext a
      exact congrArg X (hιE a).1
    calc
      _ = BE.indicator 1 ((pathGrid τ X) ∘ ιE) := Set.indicator_comp_right (fun q => q ∘ ιE)
      _ = BE.indicator 1 (fun a => X (τE a)) := congrArg (BE.indicator 1) hh
      _ = _ := by
        rw [hEeq]
        exact (Set.indicator_comp_right (fun X : Path s t => fun a => X (τE a))).symm
  have hHF (X : Path s t) : B.indicator (1 : (Fin (m + 2) → ℝ) → ℝ≥0∞)
      (fun a => X (τ ⟨I.1 + a.1, by omega⟩)) =
      A.indicator 1 (restrictPath hsu.le hvt.le X) := by
    calc
      _ = BF.indicator 1 ((fun a => X (τ ⟨I.1 + a.1, by omega⟩)) ∘ jF) :=
        Set.indicator_comp_right (fun q => q ∘ jF)
      _ = BF.indicator 1 (fun a => (restrictPath hsu.le hvt.le X) (τF a)) := by
        apply congrArg (BF.indicator 1)
        funext a
        change X (τ ⟨I.1 + (jF a).1, by omega⟩) =
          X ⟨(τF a).1, hsu.le.trans (τF a).2.1, (τF a).2.2.trans hvt.le⟩
        have hh := congrArg (fun r : ↥(Icc u v) => r.1) (hjF a)
        exact congrArg X (Subtype.ext hh)
      _ = _ := (Set.indicator_comp_right (fun Y : Path u v => fun a => Y (τF a))).symm
  let p : Path s t → ℝ≥0∞ := fun X => (Qseg
    (X ⟨u, hsu.le, (huv.trans hvt).le⟩) (X ⟨v, (hsu.trans huv).le, hvt.le⟩)).toMeasure A
  let H : Path s t → ℝ≥0∞ := fun X => A.indicator 1 (restrictPath hsu.le hvt.le X)
  have hNN' : (∫⁻ X, E.indicator 1 X * H X ∂Q.toMeasure) =
      ∫⁻ X, E.indicator 1 X * p X ∂Q.toMeasure := by
    calc
      _ = _ := (lintegral_congr fun X => congrArg₂ (fun a b : ℝ≥0∞ => a * b)
        (hDE X) (hHF X)).symm
      _ = _ := hNN
      _ = _ := by
        apply lintegral_congr
        intro X
        apply congrArg₂ (fun a b : ℝ≥0∞ => a * b) (hDE X)
        rw [hAA]
        exact congrArg₂ (fun a b => (Qseg a b).toMeasure A)
          (congrArg X hEu) (congrArg X hEv)
  have hEmeas : MeasurableSet E := by
    rw [hEeq]
    exact hBE.preimage (Measurable.of_eval fun _ => ContinuousMap.measurable_eval _)
  have hmul (f : Path s t → ℝ≥0∞) : (fun X => E.indicator 1 X * f X) = E.indicator f := by
    funext X
    by_cases hh : X ∈ E
    · simp only [Set.indicator_of_mem hh, Pi.one_apply, one_mul]
    · simp only [Set.indicator_of_notMem hh, zero_mul]
  rw [hmul H, hmul p, lintegral_indicator hEmeas, lintegral_indicator hEmeas] at hNN'
  have hFid : F = A.indicator (fun _ => (1 : ℝ)) := by
    rw [hFeq]
    funext Y
    exact (Set.indicator_comp_right (fun Y : Path u v => fun a => Y (τF a))).symm
  have hFr (Y : Path u v) : F Y = (A.indicator (1 : Path u v → ℝ≥0∞) Y).toReal := by
    rw [hFid]
    by_cases hh : Y ∈ A
    · simp only [Set.indicator_of_mem hh, Pi.one_apply, ENNReal.toReal_one]
    · simp only [Set.indicator_of_notMem hh, ENNReal.toReal_zero]
  have hpr (X : Path s t) :
      (∫ Y, F Y ∂(Qseg (X ⟨u, hsu.le, (huv.trans hvt).le⟩)
        (X ⟨v, (hsu.trans huv).le, hvt.le⟩)).toMeasure) = (p X).toReal := by
    rw [hFid]
    exact integral_indicator_one hA
  have hres : Measurable (restrictPath (v := v) hsu.le hvt.le) :=
    ContinuousMap.measurable_iff_eval.2 fun r => ContinuousMap.measurable_eval
      (⟨r.1, hsu.le.trans r.2.1, r.2.2.trans hvt.le⟩ : ↥(Icc s t))
  have hHm : Measurable H := (measurable_const.indicator hA).comp hres
  have hends : Measurable (fun X : Path s t =>
      (X ⟨u, hsu.le, (huv.trans hvt).le⟩, X ⟨v, (hsu.trans huv).le, hvt.le⟩)) :=
    (ContinuousMap.measurable_eval _).prodMk (ContinuousMap.measurable_eval _)
  have hpm : Measurable p := by
    simpa only [p, Function.comp_def] using (hk A hA).comp hends
  have hHfin (X : Path s t) : H X < ∞ := by
    by_cases hh : restrictPath hsu.le hvt.le X ∈ A
    · simpa only [H, Set.indicator_of_mem hh, Pi.one_apply] using ENNReal.one_lt_top
    · simpa only [H, Set.indicator_of_notMem hh] using ENNReal.zero_lt_top
  have hpfin (X : Path s t) : p X < ∞ := lt_of_le_of_lt prob_le_one ENNReal.one_lt_top
  -- Return from the nonnegative fiber calculation to the real set integrals.
  calc
    _ = ∫ X in E, (H X).toReal ∂Q.toMeasure :=
      integral_congr_ae (Filter.Eventually.of_forall fun X => hFr (restrictPath hsu.le hvt.le X))
    _ = (∫⁻ X in E, H X ∂Q.toMeasure).toReal :=
      integral_toReal hHm.aemeasurable (Filter.Eventually.of_forall hHfin)
    _ = (∫⁻ X in E, p X ∂Q.toMeasure).toReal := congrArg ENNReal.toReal hNN'
    _ = ∫ X in E, (p X).toReal ∂Q.toMeasure :=
      (integral_toReal hpm.aemeasurable (Filter.Eventually.of_forall hpfin)).symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun X => (hpr X).symm)

end GreensCDRP

end
