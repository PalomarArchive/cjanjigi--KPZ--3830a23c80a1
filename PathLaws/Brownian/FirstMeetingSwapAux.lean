module

public import PathLaws.Brownian.ProductStrongMarkov
public import PathLaws.Markov.ClosedSetHit
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic

/-! # Path-law helpers for the first-meeting exchange in [BI-4.1] -/
@[expose] public section
namespace PathLaws.FirstMeetingSwapAux
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- Coordinate evaluations are measurable in the vector natural filtration,
as needed for the stopped past in [BI-4.1]. -/
theorem measurable_eval_past (i : Fin 2) (u t : ℝ≥0) (hut : u ≤ t) :
    Measurable[brownianVectorNaturalFiltration (ι := Fin 2) t]
      (fun w : Fin 2 → C(ℝ≥0, ℝ) => w i u) := by
  have hv : Measurable[brownianVectorNaturalFiltration (ι := Fin 2) t]
      (brownianVectorEval (ι := Fin 2) u) := by
    apply measurable_iff_comap_le.mpr
    exact le_iSup₂_of_le u hut le_rfl
  exact ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (Fin 2 → ℝ))).comp hv

/-- A centered Brownian vector path of length `T` is invariant under exchanging
its two coordinates, the future symmetry used in [BI-4.1]. -/
theorem map_exchange
    (T : ℝ≥0) (P : Measure (Fin 2 → C(ℝ≥0, ℝ)))
    (hB : IsBrownianVectorOn (brownianVectorNaturalFiltration (ι := Fin 2))
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (T + T)
      (fun u w => brownianVectorEval u.1 w) P) :
    P.map (fun w i => brownianVectorPathOn T w (Equiv.swap (0 : Fin 2) 1 i)) =
      P.map (brownianVectorPathOn T) := by
  classical
  let L : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  have hL : L * (1 : Matrix (Fin 2) (Fin 2) ℝ) * L.transpose = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [L, Matrix.mul_apply, Fin.sum_univ_two]
  have hmul (v : EuclideanSpace ℝ (Fin 2)) :
      L.mulVec (fun i => v i) = fun i => v (Equiv.swap (0 : Fin 2) 1 i) := by
    funext i
    fin_cases i
    · change L.mulVec (fun j => v j) 0 = v ((Equiv.swap (0 : Fin 2) 1) 0)
      rw [Equiv.swap_apply_left]
      norm_num [L, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]
      rfl
    · change L.mulVec (fun j => v j) 1 = v ((Equiv.swap (0 : Fin 2) 1) 1)
      rw [Equiv.swap_apply_right]
      norm_num [L, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]
  have hY := hB.linear_image_provider L
  rw [hL] at hY
  let F : Filtration (Set.Iic T) (inferInstance : MeasurableSpace (Fin 2 → C(ℝ≥0, ℝ))) :=
    ⟨fun u => brownianVectorNaturalFiltration u.1,
      fun _ _ h => brownianVectorNaturalFiltration.mono h,
      fun u => brownianVectorNaturalFiltration.le u.1⟩
  let X (u : Set.Iic T) (w : Fin 2 → C(ℝ≥0, ℝ)) := brownianVectorEval u.1 w
  let Y (u : Set.Iic T) (w : Fin 2 → C(ℝ≥0, ℝ)) :=
    WithLp.toLp 2 (L.mulVec (fun i => brownianVectorEval u.1 w i))
  let : IsProbabilityMeasure P := hB.probability
  have hfin (I : Finset (Set.Iic T)) :
      IdentDistrib (fun w (u : I) => X u w) (fun w (u : I) => Y u w) P P := by
    apply ProductStrongMarkovAux.identDistrib_finite P F F X Y
    · exact fun u => hB.adapted ⟨u.1, u.2.trans (show T ≤ T + T from le_self_add)⟩
    · exact fun u => hY.adapted ⟨u.1, u.2.trans (show T ≤ T + T from le_self_add)⟩
    · exact hB.zero
    · exact hY.zero
    · exact fun s t hst => hB.indep_past
        ⟨s.1, s.2.trans (show T ≤ T + T from le_self_add)⟩ ⟨t.1, t.2.trans (show T ≤ T + T from le_self_add)⟩ hst
    · exact fun s t hst => hY.indep_past
        ⟨s.1, s.2.trans (show T ≤ T + T from le_self_add)⟩ ⟨t.1, t.2.trans (show T ≤ T + T from le_self_add)⟩ hst
    · intro s t hst
      exact (hB.hasLaw_sub ⟨s.1, s.2.trans (show T ≤ T + T from le_self_add)⟩
        ⟨t.1, t.2.trans (show T ≤ T + T from le_self_add)⟩ hst).identDistrib
        (hY.hasLaw_sub ⟨s.1, s.2.trans (show T ≤ T + T from le_self_add)⟩
          ⟨t.1, t.2.trans (show T ≤ T + T from le_self_add)⟩ hst)
  have hmX : Measurable (fun w u => X u w) :=
    Measurable.of_eval fun u => (hB.adapted ⟨u.1, u.2.trans (show T ≤ T + T from le_self_add)⟩).mono
      (brownianVectorNaturalFiltration.le _) le_rfl
  have hmY : Measurable (fun w u => Y u w) :=
    Measurable.of_eval fun u => (hY.adapted ⟨u.1, u.2.trans (show T ≤ T + T from le_self_add)⟩).mono
      (brownianVectorNaturalFiltration.le _) le_rfl
  have hraw := (identDistrib_iff_forall_finset_identDistrib hmX.aemeasurable hmY.aemeasurable).mpr hfin
  let e : (Fin 2 → C(Set.Iic T, ℝ)) → Set.Iic T → EuclideanSpace ℝ (Fin 2) :=
    fun z u => WithLp.toLp 2 (fun i => z i u)
  have he : Measurable e := Measurable.of_eval fun u =>
    (WithLp.measurable_toLp _ _).comp (Measurable.of_eval fun i =>
      (ContinuousMap.measurable_eval u).comp (measurable_pi_apply i))
  have hc : MeasurableSpace.comap e inferInstance =
      (inferInstance : MeasurableSpace (Fin 2 → C(Set.Iic T, ℝ))) := by
    let : LocallyCompactSpace (Set.Iic T) := isClosed_Iic.locallyCompactSpace
    apply le_antisymm he.comap_le
    have hid : @Measurable _ _ (.comap e inferInstance) inferInstance id := by
      let : MeasurableSpace (Fin 2 → C(Set.Iic T, ℝ)) := .comap e inferInstance
      apply Measurable.of_eval
      intro i
      apply ContinuousMap.measurable_iff_eval.mpr
      intro u
      exact ((measurable_pi_apply i).comp (WithLp.measurable_ofLp _ _)).comp
        ((measurable_pi_apply u).comp (comap_measurable e))
    simpa only [MeasurableSpace.comap_id] using hid.comap_le
  have hm (σ : Fin 2 → Fin 2) : Measurable (fun w i =>
      brownianVectorPathOn T w (σ i)) := by
    let : LocallyCompactSpace (Set.Iic T) := isClosed_Iic.locallyCompactSpace
    exact Measurable.of_eval fun i => ContinuousMap.measurable_iff_eval.mpr fun u =>
      (ContinuousMap.measurable_eval u.1).comp (measurable_pi_apply _)
  apply Measure.ext
  intro A hA
  have hAc : MeasurableSet[MeasurableSpace.comap e inferInstance] A := hc ▸ hA
  obtain ⟨S, hS, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hAc
  rw [Measure.map_apply (hm (Equiv.swap (0 : Fin 2) 1)) (he hS), Measure.map_apply (show Measurable (brownianVectorPathOn (ι := Fin 2) T) from hm id) (he hS)]
  have heq := congrArg (fun μ => μ S) hraw.map_eq
  rw [Measure.map_apply hmX hS, Measure.map_apply hmY hS] at heq
  have hfun : (fun w => e (fun i => brownianVectorPathOn T w (Equiv.swap (0 : Fin 2) 1 i))) =
      (fun w u => Y u w) := by
    funext w u
    dsimp only [e, Y]
    rw [hmul]
    rfl
  change P ((fun w => e (fun i => brownianVectorPathOn T w (Equiv.swap (0 : Fin 2) 1 i))) ⁻¹' S) = _
  rw [hfun]
  exact heq.symm

/-- The path stopped at a bounded stop is measurable in its stopped past.
This retains all prefixes for the reconstruction in [BI-4.1]. -/
theorem measurable_stopped_past
    (τ : (Fin 2 → C(ℝ≥0, ℝ)) → ℝ≥0)
    (hτ : IsStoppingTime (brownianVectorNaturalFiltration (ι := Fin 2))
      (fun w => (τ w : WithTop ℝ≥0))) (T : ℝ≥0) :
    Measurable[hτ.measurableSpace]
      (fun w => (τ w, fun (i : Fin 2) (u : Set.Iic T) => w i (min u.1 (τ w)))) := by
  have ht : Measurable[hτ.measurableSpace] τ := by
    simpa only [WithTop.untopD_coe] using hτ.measurable.untopD 0
  apply ht.prodMk
  let : MeasurableSpace (Fin 2 → C(ℝ≥0, ℝ)) := hτ.measurableSpace
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro u
  let Z (t : ℝ≥0) (w : Fin 2 → C(ℝ≥0, ℝ)) := w i (min u.1 t)
  have ha : StronglyAdapted brownianVectorNaturalFiltration Z := by
    intro t
    exact (measurable_eval_past i _ t (min_le_right _ _)).stronglyMeasurable
  have hc (w : Fin 2 → C(ℝ≥0, ℝ)) : Continuous (fun t => Z t w) :=
    (w i).continuous.comp (continuous_const.min continuous_id)
  have hm := measurable_stoppedValue (ha.isStronglyProgressive_of_continuous hc) hτ
  dsimp only [inferInstance, stoppedValue, WithTop.untopA_eq_untop WithTop.coe_ne_top,
    WithTop.untop_coe, Z] at hm
  exact hm

/-- Replacing an independent future by an identically distributed future
preserves its joint law with the stopped past, as used in [BI-4.1]. -/
theorem map_past_future_exchange
    (T : ℝ≥0) (P : Measure (Fin 2 → C(ℝ≥0, ℝ)))
    (hB : IsBrownianVectorOn (brownianVectorNaturalFiltration (ι := Fin 2))
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (T + T)
      (fun u w => brownianVectorEval u.1 w) P)
    (τ : (Fin 2 → C(ℝ≥0, ℝ)) → ℝ≥0)
    (hτ : IsStoppingTime (brownianVectorNaturalFiltration (ι := Fin 2))
      (fun w => (τ w : WithTop ℝ≥0))) (hcap : ∀ w, τ w ≤ T) :
    P.map (fun w =>
      ((τ w, fun (i : Fin 2) (u : Set.Iic T) => w i (min u.1 (τ w))),
        fun i => brownianVectorIncrementPathOn T (τ w) w (Equiv.swap (0 : Fin 2) 1 i))) =
    P.map (fun w =>
      ((τ w, fun (i : Fin 2) (u : Set.Iic T) => w i (min u.1 (τ w))),
        brownianVectorIncrementPathOn T (τ w) w)) := by
  classical
  let : IsProbabilityMeasure P := hB.probability
  let X := fun w => (τ w, fun (i : Fin 2) (u : Set.Iic T) => w i (min u.1 (τ w)))
  let D := fun w => brownianVectorIncrementPathOn T (τ w) w
  let S := fun z : Fin 2 → C(Set.Iic T, ℝ) => fun i => z (Equiv.swap (0 : Fin 2) 1 i)
  have hS : Measurable S := Measurable.of_eval fun i => measurable_pi_apply _
  have hXstop : Measurable[hτ.measurableSpace] X := measurable_stopped_past τ hτ T
  have hX : Measurable X := hXstop.mono hτ.measurableSpace_le le_rfl
  obtain ⟨hD, hi⟩ := brownianVector_strongMarkov_provider P 1 T T hB τ hτ hcap
  have hXD : IndepFun X D P := (IndepFun_iff_Indep X D P).mpr
    (indep_of_indep_of_le_left hi hXstop.comap_le)
  have hDS : (P.map D).map S = P.map D := by
    rw [hD.map_eq, Measure.map_map hS]
    · exact map_exchange T P hB
    · let : LocallyCompactSpace (Set.Iic T) := isClosed_Iic.locallyCompactSpace
      exact Measurable.of_eval fun i => ContinuousMap.measurable_iff_eval.mpr fun u =>
        (ContinuousMap.measurable_eval u.1).comp (measurable_pi_apply i)
  have hjoint : IdentDistrib (fun w => (X w, S (D w))) (fun w => (X w, D w)) P P :=
    (IdentDistrib.refl hX.aemeasurable).prodMk
      ⟨hS.aemeasurable.comp_aemeasurable hD.aemeasurable, hD.aemeasurable,
        (Measure.map_map hS
          (measurable_brownianVectorIncrementPathOn_stopping_provider T τ hτ)).symm.trans hDS⟩
      (hXD.comp measurable_id hS) hXD
  exact hjoint.map_eq


/-- Evaluation determines the measure on continuous path pairs. This passes the
reconstructed laws back to continuous paths in [BI-4.1]. -/
theorem measure_eq_of_eval_map_eq (T : ℝ≥0)
    (μ ν : Measure (Fin 2 → C(Set.Iic T, ℝ)))
    (h : μ.map (fun z (i : Fin 2) (u : Set.Iic T) => z i u) =
      ν.map (fun z (i : Fin 2) (u : Set.Iic T) => z i u)) : μ = ν := by
  let e := fun (z : Fin 2 → C(Set.Iic T, ℝ)) (i : Fin 2) (u : Set.Iic T) => z i u
  have he : Measurable e := Measurable.of_eval fun i =>
    Measurable.of_eval fun u => (ContinuousMap.measurable_eval u).comp (measurable_pi_apply i)
  have hc : MeasurableSpace.comap e inferInstance =
      (inferInstance : MeasurableSpace (Fin 2 → C(Set.Iic T, ℝ))) := by
    let : LocallyCompactSpace (Set.Iic T) := isClosed_Iic.locallyCompactSpace
    apply le_antisymm he.comap_le
    have hid : @Measurable _ _ (.comap e inferInstance) inferInstance id := by
      let : MeasurableSpace (Fin 2 → C(Set.Iic T, ℝ)) := .comap e inferInstance
      apply Measurable.of_eval
      intro i
      apply ContinuousMap.measurable_iff_eval.mpr
      intro u
      exact (measurable_pi_apply u).comp
        ((measurable_pi_apply i).comp (comap_measurable e))
    simpa only [MeasurableSpace.comap_id] using hid.comap_le
  apply Measure.ext
  intro A hA
  have hAc : MeasurableSet[MeasurableSpace.comap e inferInstance] A := hc ▸ hA
  obtain ⟨S, hS, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hAc
  rw [← Measure.map_apply he hS, ← Measure.map_apply he hS, h]

/-- Reattach an independent future to a stopped prefix. Exchanging that future
preserves the reconstructed raw path law, as in [BI-4.1]. -/
theorem map_reconstruct_exchange
    (T : ℝ≥0) (P : Measure (Fin 2 → C(ℝ≥0, ℝ)))
    (hB : IsBrownianVectorOn (brownianVectorNaturalFiltration (ι := Fin 2))
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (T + T)
      (fun u w => brownianVectorEval u.1 w) P)
    (τ : (Fin 2 → C(ℝ≥0, ℝ)) → ℝ≥0)
    (hτ : IsStoppingTime (brownianVectorNaturalFiltration (ι := Fin 2))
      (fun w => (τ w : WithTop ℝ≥0))) (hcap : ∀ w, τ w ≤ T)
    (x : Fin 2 → ℝ) :
    P.map (fun w (i : Fin 2) (u : Set.Iic T) =>
      x i + w i (min u.1 (τ w)) +
        brownianVectorIncrementPathOn T (τ w) w (Equiv.swap (0 : Fin 2) 1 i)
          ⟨min (u.1 - τ w) T, min_le_right _ _⟩) =
    P.map (fun w (i : Fin 2) (u : Set.Iic T) => x i + w i u.1) := by
  let X := fun w => (τ w, fun (i : Fin 2) (u : Set.Iic T) => w i (min u.1 (τ w)))
  let D := fun w => brownianVectorIncrementPathOn T (τ w) w
  let R (q : (ℝ≥0 × (Fin 2 → Set.Iic T → ℝ)) × (Fin 2 → C(Set.Iic T, ℝ)))
      (i : Fin 2) (u : Set.Iic T) :=
    x i + q.1.2 i u + q.2 i ⟨min (u.1 - q.1.1) T, min_le_right _ _⟩
  have hR : Measurable R := by
    let : LocallyCompactSpace (Set.Iic T) := isClosed_Iic.locallyCompactSpace
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro u
    have ht : Measurable (fun q : (ℝ≥0 × (Fin 2 → Set.Iic T → ℝ)) ×
        (Fin 2 → C(Set.Iic T, ℝ)) =>
        (⟨min (u.1 - q.1.1) T, min_le_right _ _⟩ : Set.Iic T)) :=
      ((measurable_const.sub measurable_fst.fst).min measurable_const).subtype_mk
    exact (measurable_const.add ((measurable_pi_apply u).comp
      ((measurable_pi_apply i).comp measurable_fst.snd))).add
      (continuous_eval.measurable.comp (((measurable_pi_apply i).comp measurable_snd).prodMk ht))
  have hmX : Measurable X := (measurable_stopped_past τ hτ T).mono hτ.measurableSpace_le le_rfl
  have hmD : Measurable D := measurable_brownianVectorIncrementPathOn_stopping_provider T τ hτ
  have hS : Measurable (fun z : Fin 2 → C(Set.Iic T, ℝ) =>
      fun i => z (Equiv.swap (0 : Fin 2) 1 i)) := Measurable.of_eval fun i => measurable_pi_apply _
  have hj := congrArg (fun μ => μ.map R) (map_past_future_exchange T P hB τ hτ hcap)
  change (P.map (fun w => (X w, (fun z : Fin 2 → C(Set.Iic T, ℝ) =>
    fun i => z (Equiv.swap (0 : Fin 2) 1 i)) (D w)))).map R =
    (P.map (fun w => (X w, D w))).map R at hj
  rw [Measure.map_map (f := fun w => (X w, fun i => D w (Equiv.swap (0 : Fin 2) 1 i)))
      hR (by exact hmX.prodMk (hS.comp hmD)),
    Measure.map_map hR (hmX.prodMk hmD)] at hj
  have hrestore : (R ∘ fun w => (X w, D w)) =
      (fun w (i : Fin 2) (u : Set.Iic T) => x i + w i u.1) := by
    funext w i u
    change x i + w i (min u.1 (τ w)) +
      (w i (τ w + min (u.1 - τ w) T) - w i (τ w)) = x i + w i u.1
    rw [min_eq_left ((tsub_le_self : u.1 - τ w ≤ u.1).trans u.2)]
    by_cases hu : u.1 ≤ τ w
    · rw [min_eq_left hu, tsub_eq_zero_of_le hu, add_zero, sub_self, add_zero]
    · have htu := le_of_not_ge hu
      rw [min_eq_right htu, add_tsub_cancel_of_le htu]
      ring
  rw [hrestore] at hj
  exact hj

end PathLaws.FirstMeetingSwapAux
end
