module

public import KPZErgodicity.Main.Busemann.CesaroSignedArbitraryTiltLaw

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

local instance (T : ℝ) : LocallyCompactSpace (Set.Ici T) := isClosed_Ici.locallyCompactSpace

/-- The common signed spatial profile has the Brownian increment law at a
fixed tilt and time, using `exists_enlarged_slope_window_limit`,
`identDistrib_of_projected_sandwich`, and `blam-dist`. -/
theorem cesaro_signed_arbitrary_tilt_spatial_law
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) (hD : D.Countable) (hdense : Dense D) (lam t : ℝ)
    (U : BrownianStartFamily HermiteSobolev.HDual)
    (hU : ∀ S l : ℝ, ∀ᵐ p ∂P.1.prod BM,
      is_brownian_start_solution (Z p.1) p.2 l S (U (S, l) p))
    (hreadout : ∀ R : Set.Iic t, AEMeasurable (finiteStartLawReadout D t U R) (P.1.prod BM))
    (hkernel : Measurable (fun R => finiteStartLaw P.1 BM D t U R (hreadout R)))
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D)) [IsProbabilityMeasure ν]
    (S : ℕ → ℝ) (hS : Tendsto S atTop atBot)
    (hweak : cesaro_weak_convergence P.1 BM D t U hreadout hkernel ν S)
    (F G : ExtendedSpace HermiteSobolev.HDual D → C(ℝ, ℝ))
    (hprofiles : ∀ᵐ p ∂ν, ∀ x y : ℝ,
      dense_signed_limit D (extendedBusemann p) lam .minus ((t,x),(t,y)) (F p y - F p x) ∧
      dense_signed_limit D (extendedBusemann p) lam .plus ((t,x),(t,y)) (G p y - G p x) ∧
      F p y - F p x = G p y - G p x) :
    @IdentDistrib (ExtendedSpace HermiteSobolev.HDual D) C(ℝ, ℝ) C(ℝ × ℝ, ℝ)
      (extendedSigma ν) inferInstance inferInstance
      (fun p => ⟨fun q => F p q.2 - F p q.1, by fun_prop⟩)
      (fun B => brownianSpatialIncrements B lam) (extendedProbability ν) BM := by
  classical
  let : Countable D := hD.to_subtype
  let : Countable ↥(insert lam D) := (hD.insert lam).to_subtype
  let : IsProbabilityMeasure P.1 := P.2.1
  let : PolishSpace HermiteSobolev.HDual := HermiteSobolev.polishSpace_HDual
  let : PolishSpace (FiniteStartLawSpace HermiteSobolev.HDual (insert lam D) t) := ⟨⟩
  -- Enlarge only the fixed future window while preserving the original projection.
  obtain ⟨hE, kE, s, φ, Q, _, _, hQ, hproj⟩ :=
    exists_enlarged_slope_window_limit ι P W hW Z hZ BM hBM D hD hdense lam t U hU
      hreadout hkernel ν S hS hweak
  obtain ⟨l, r, _, _, hlr, hl, hr⟩ := exists_dense_slope_strict_approaches D hdense lam
  let j : ↥(insert lam D) := ⟨lam, Set.mem_insert lam D⟩
  let f := extendedFutureRestriction (Ω := HermiteSobolev.HDual) D t
  let g := finiteStartSlopeProjection (Ω := HermiteSobolev.HDual) D (insert lam D) (subset_insert lam D) t
  have hf : Measurable f := (continuous_extendedFutureRestriction D t).measurable
  have hg : Measurable g := measurable_finiteStartSlopeProjection D (insert lam D) (subset_insert lam D) t
  -- The inserted coordinate has the Brownian spatial marginal.
  have hBrown := cesaro_window_subsequence_spatial_brownian_law ι P W hW Z hZ BM hBM
    (insert lam D) t U hU hE kE (s ∘ φ) Q hQ j
  let H : FiniteStartLawSpace HermiteSobolev.HDual (insert lam D) t → C(ℝ × ℝ, ℝ) := fun p =>
    ⟨fun q => p.2 j ((⟨t, le_rfl⟩,q.1),(⟨t, le_rfl⟩,q.2)), by fun_prop⟩
  let V : ExtendedSpace HermiteSobolev.HDual D → C(ℝ × ℝ, ℝ) := fun p =>
    ⟨fun q => F p q.2 - F p q.1, by fun_prop⟩
  have hfinite (n : ℕ) (x : Fin n → ℝ × ℝ) :
      IdentDistrib (fun p i => V p (x i)) (fun p i => H p (x i)) ν Q := by
    let a : ℕ → FiniteStartLawSpace HermiteSobolev.HDual D t → Fin n → ℝ := fun k p i =>
      p.2 (l k) ((⟨t, le_rfl⟩,(x i).1),(⟨t, le_rfl⟩,(x i).2))
    let b : ℕ → FiniteStartLawSpace HermiteSobolev.HDual D t → Fin n → ℝ := fun k p i =>
      p.2 (r k) ((⟨t, le_rfl⟩,(x i).1),(⟨t, le_rfl⟩,(x i).2))
    have ha : ∀ k i, Measurable (fun p => a k p i) := by intro k i; dsimp [a]; fun_prop
    have hb : ∀ k i, Measurable (fun p => b k p i) := by intro k i; dsimp [b]; fun_prop
    -- Both approaches have the same literal original-profile limit.
    have hlim : ∀ᵐ p ∂ν, ∀ i,
        Tendsto (fun k => a k (f p) i) atTop (𝓝 (V p (x i))) ∧
        Tendsto (fun k => b k (f p) i) atTop (𝓝 (V p (x i))) := by
      filter_upwards [hprofiles] with p hp
      intro i
      have hh := hp (x i).1 (x i).2
      constructor
      · exact hh.1.comp hl
      · change Tendsto (fun k => b k (f p) i) atTop (𝓝 (F p (x i).2 - F p (x i).1))
        rw [hh.2.2]
        exact hh.2.1.comp hr
    -- Order and antisymmetry give the sandwich in either endpoint orientation.
    have hsand : ∀ᵐ p ∂(Q : Measure (FiniteStartLawSpace HermiteSobolev.HDual (insert lam D) t)), ∀ i,
        (∀ k, a k (g p) i ≤ H p (x i) ∧ H p (x i) ≤ b k (g p) i) ∨
        (∀ k, b k (g p) i ≤ H p (x i) ∧ H p (x i) ≤ a k (g p) i) := by
      apply ae_all_iff.mpr
      intro i
      by_cases hxy : (x i).1 ≤ (x i).2
      · filter_upwards [cesaro_window_inserted_slope_sandwich ι P W hW Z hZ BM hBM D lam t
          U hU hE kE (s ∘ φ) Q hQ l r (fun k => ⟨le_of_lt (hlr k).1, le_of_lt (hlr k).2⟩)
          (x i).1 (x i).2 hxy] with p hp
        exact Or.inl hp
      · have hyx : (x i).2 ≤ (x i).1 := le_of_not_ge hxy
        have hs := cesaro_window_inserted_slope_sandwich ι P W hW Z hZ BM hBM D lam t
          U hU hE kE (s ∘ φ) Q hQ l r (fun k => ⟨le_of_lt (hlr k).1, le_of_lt (hlr k).2⟩)
          (x i).2 (x i).1 hyx
        have ha' : ∀ᵐ p ∂(Q : Measure (FiniteStartLawSpace HermiteSobolev.HDual (insert lam D) t)), ∀ k,
            p.2 ⟨l k, Set.subset_insert lam D (l k).2⟩ ((⟨t, le_rfl⟩,(x i).1),(⟨t, le_rfl⟩,(x i).2)) =
              -p.2 ⟨l k, Set.subset_insert lam D (l k).2⟩ ((⟨t, le_rfl⟩,(x i).2),(⟨t, le_rfl⟩,(x i).1)) := by
          apply ae_all_iff.mpr; intro k
          exact cesaro_window_subsequence_antisymm ι P BM (insert lam D) t U hE kE (s ∘ φ) Q hQ _ _ _
        have hb' : ∀ᵐ p ∂(Q : Measure (FiniteStartLawSpace HermiteSobolev.HDual (insert lam D) t)), ∀ k,
            p.2 ⟨r k, Set.subset_insert lam D (r k).2⟩ ((⟨t, le_rfl⟩,(x i).1),(⟨t, le_rfl⟩,(x i).2)) =
              -p.2 ⟨r k, Set.subset_insert lam D (r k).2⟩ ((⟨t, le_rfl⟩,(x i).2),(⟨t, le_rfl⟩,(x i).1)) := by
          apply ae_all_iff.mpr; intro k
          exact cesaro_window_subsequence_antisymm ι P BM (insert lam D) t U hE kE (s ∘ φ) Q hQ _ _ _
        have hj := cesaro_window_subsequence_antisymm ι P BM (insert lam D) t U hE kE (s ∘ φ) Q hQ j
          (⟨t, le_rfl⟩,(x i).1) (⟨t, le_rfl⟩,(x i).2)
        filter_upwards [hs, ha', hb', hj] with p hp hp₁ hp₂ hp₃
        right
        intro k
        dsimp [a, b, g, finiteStartSlopeProjection, H]
        rw [hp₁ k, hp₂ k, hp₃]
        exact ⟨neg_le_neg (hp k).2, neg_le_neg (hp k).1⟩
    exact identDistrib_of_projected_sandwich ν Q f g hf hg hproj.symm n a b ha hb
      (fun p i => V p (x i)) (fun p i => H p (x i)) hlim hsand
  -- Finite evaluations identify the full continuous spatial law.
  have hV : AEMeasurable V ν := by
    apply PathLaws.aemeasurable_continuousMap_of_eval
    intro x
    have h := (hfinite 1 (fun _ => x)).aemeasurable_fst
    exact (measurable_pi_apply (0 : Fin 1)).comp_aemeasurable h
  have hH : AEMeasurable H Q := hBrown.aemeasurable_fst
  have hlaw : IdentDistrib V H ν Q := by
    apply identDistrib_continuous_of_dense_fin_eval Set.univ dense_univ hV hH
    intro n x
    exact hfinite n (fun i => (x i).1)
  have hraw : IdentDistrib V (fun B => brownianSpatialIncrements B lam) ν BM := hlaw.trans hBrown
  -- Completion preserves the original profile law.
  have hc := identDistrib_completion_source ν (IdentDistrib.refl hraw.aemeasurable_fst)
  refine @IdentDistrib.mk (NullMeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) ν) _ _ _ _ _ _ _ _ _
    hc.aemeasurable_fst hraw.aemeasurable_snd ?_
  exact (map_completion_of_aemeasurable ν hraw.aemeasurable_fst).trans hraw.map_eq


/-- The right spatial profile has the same Brownian increment law as the left
profile, by `cesaro_signed_arbitrary_tilt_spatial_law` and the common-side event. -/
theorem cesaro_signed_arbitrary_tilt_spatial_law_right
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) (hD : D.Countable) (hdense : Dense D) (lam t : ℝ)
    (U : BrownianStartFamily HermiteSobolev.HDual)
    (hU : ∀ S l : ℝ, ∀ᵐ p ∂P.1.prod BM,
      is_brownian_start_solution (Z p.1) p.2 l S (U (S, l) p))
    (hreadout : ∀ R : Set.Iic t, AEMeasurable (finiteStartLawReadout D t U R) (P.1.prod BM))
    (hkernel : Measurable (fun R => finiteStartLaw P.1 BM D t U R (hreadout R)))
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D)) [IsProbabilityMeasure ν]
    (S : ℕ → ℝ) (hS : Tendsto S atTop atBot)
    (hweak : cesaro_weak_convergence P.1 BM D t U hreadout hkernel ν S)
    (F G : ExtendedSpace HermiteSobolev.HDual D → C(ℝ, ℝ))
    (hprofiles : ∀ᵐ p ∂ν, ∀ x y : ℝ,
      dense_signed_limit D (extendedBusemann p) lam .minus ((t,x),(t,y)) (F p y - F p x) ∧
      dense_signed_limit D (extendedBusemann p) lam .plus ((t,x),(t,y)) (G p y - G p x) ∧
      F p y - F p x = G p y - G p x) :
    @IdentDistrib (ExtendedSpace HermiteSobolev.HDual D) C(ℝ, ℝ) C(ℝ × ℝ, ℝ)
      (extendedSigma ν) inferInstance inferInstance
      (fun p => ⟨fun q => G p q.2 - G p q.1, by fun_prop⟩)
      (fun B => brownianSpatialIncrements B lam) (extendedProbability ν) BM := by
  have hleft := cesaro_signed_arbitrary_tilt_spatial_law ι P W hW Z hZ BM hBM D hD hdense lam t
    U hU hreadout hkernel ν S hS hweak F G hprofiles
  -- Equality of increments holds on the completed original law as well.
  have heqraw : ∀ᵐ p ∂ν,
      (⟨fun q : ℝ × ℝ => F p q.2 - F p q.1, by fun_prop⟩ : C(ℝ × ℝ, ℝ)) =
        ⟨fun q : ℝ × ℝ => G p q.2 - G p q.1, by fun_prop⟩ := by
    filter_upwards [hprofiles] with p hp
    ext q
    exact (hp q.1 q.2).2.2
  -- Transfer the left law along this almost-sure equality.
  have heq := (Measure.ae_completion ν).symm ▸ heqraw
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  exact (IdentDistrib.of_ae_eq hleft.aemeasurable_fst heq).symm.trans hleft

end KPZErgodicity
end
