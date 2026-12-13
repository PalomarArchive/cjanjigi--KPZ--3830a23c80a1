module

public import KPZErgodicity.Main.GreenReconstruction.GreenFactorization
public import KPZErgodicity.Frozen.Main.ExtendedPointLimit.RatioEndpointBox
public import KPZErgodicity.Frozen.Main.ExtendedPointLimit.ExtendedExceptionalSlopes
public import KPZErgodicity.Frozen.Main.SignedCocycle.UnsignedBusemann
public import KPZErgodicity.Frozen.Main.CocycleDrift.IsDenseSignedExtension
public import KPZErgodicity.Frozen.Main.ExtendedSpace.ExtendedBase
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedSpatialIncrements
public import KPZErgodicity.Frozen.Main.BrownianRestart.BrownianSpatialIncrements
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- An almost everywhere property of an extended law has a witness in almost every
original-noise fiber. This is the raw conditional-law transfer used in
`cor:what->w`; no measurability of the predicate is needed. -/
theorem exists_fiber_witness_ae
    {D : Set ℝ} [Countable D]
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D)) [IsProbabilityMeasure ν]
    (P : Measure HermiteSobolev.HDual)
    (hbase : ν.map extendedBase = P)
    (p : ExtendedSpace HermiteSobolev.HDual D → Prop)
    (hp : ∀ᵐ x ∂extendedProbability ν, p x) :
    ∀ᵐ ω ∂HermiteSobolev.completedMeasure P,
      ∃ c : DenseSlopeIndex D → ContinuousCocycle, p (ω, c) := by
  classical
  -- The countable family of compact-open cocycle carriers has its product Borel structure.
  let : ∀ d : DenseSlopeIndex D, BorelSpace ContinuousCocycle := fun _ => inferInstance
  let : BorelSpace (DenseSlopeIndex D → ContinuousCocycle) := Pi.borelSpace
  -- Each cocycle carrier is Polish in the compact-open topology, and countable products preserve it.
  let : PolishSpace (DenseSlopeIndex D → ContinuousCocycle) :=
    { toSecondCountableTopology := inferInstanceAs
        (SecondCountableTopology (DenseSlopeIndex D → ContinuousCocycle))
      toIsCompletelyMetrizableSpace := inferInstanceAs
        (TopologicalSpace.IsCompletelyMetrizableSpace
          (DenseSlopeIndex D → ContinuousCocycle)) }
  -- Completion changes no almost-everywhere statements, so use the raw law for disintegration.
  have hpraw : ∀ᵐ x ∂ν, p x := by
    exact (Measure.ae_completion ν) ▸ hp
  -- The conditional law of the second coordinate reconstructs the extended joint law.
  let K := condDistrib Prod.snd Prod.fst ν
  have hMarkov : IsMarkovKernel K := by
    dsimp [K]
    infer_instance
  have hFiberProb (ω : HermiteSobolev.HDual) : IsProbabilityMeasure (K ω) :=
    hMarkov.isProbabilityMeasure ω
  have hjoint : P ⊗ₘ K = ν := by
    rw [← hbase]
    change (ν.map Prod.fst) ⊗ₘ condDistrib Prod.snd Prod.fst ν = ν
    rw [ProbabilityTheory.compProd_map_condDistrib
      (μ := ν) (X := Prod.fst) (Y := Prod.snd)
      measurable_fst.aemeasurable measurable_snd.aemeasurable]
    change Measure.map id ν = ν
    exact Measure.map_id
  -- Fubini transfers the arbitrary predicate to almost every fiber.
  have hpFiber : ∀ᵐ ω ∂P, ∀ᵐ c ∂K ω, p (ω, c) := by
    have hSfiniteP : SFinite P := by
      rw [← hbase]
      infer_instance
    have hSfiniteK : IsSFiniteKernel K := by
      dsimp [K]
      infer_instance
    have hpjoint : ∀ᵐ x ∂P ⊗ₘ K, p x := by
      rw [hjoint]
      exact hpraw
    exact @Measure.ae_ae_of_ae_compProd _ _ _ _ P K hSfiniteP hSfiniteK
      (fun x => p x) hpjoint
  -- Every conditional law is a probability, so its almost-everywhere set is inhabited.
  have hwitness : ∀ᵐ ω ∂P, ∃ c : DenseSlopeIndex D → ContinuousCocycle, p (ω, c) := by
    filter_upwards [hpFiber] with ω hω
    exact @Filter.Eventually.exists _ (fun c => p (ω, c)) (ae (K ω))
      (hFiberProb ω).ae_neBot hω
  -- Transfer the raw base-law conclusion to the completed original-noise law.
  have hwitnessCompleted : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P,
      ∃ c : DenseSlopeIndex D → ContinuousCocycle, p (ω, c) := by
    let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P
    exact (Measure.ae_completion P).symm ▸ hwitness
  exact hwitnessCompleted

/-- The uniform point-source conclusion of `pr:buslim` gives the rational
ratio limit in `eq:buslimhat`. -/
theorem dense_green_ratio_limit_of_uniform_point_source
    (z : GreensCDRP.NormalizedGreenFunction) (b : SignedCocycle) (lam : ℚ)
    (hlam : (lam : ℝ) ∈ equalSignDomain b)
    (h : ∀ C eps : ℝ, 0 < C → 0 < eps →
      ∃ R delta : ℝ, R < 0 ∧ 0 < delta ∧
        ∀ r : ℝ, r ≤ R → ∀ w : ℝ, |w / r + (lam : ℝ)| < delta →
          ∀ q ∈ ratioEndpointBox C, ∃ ratio : ℝ,
            is_point_source_ratio z r w q.1.1 q.1.2 q.2.1 q.2.2 ratio ∧
            |ratio - Real.exp (unsignedBusemann b ⟨(lam : ℝ), hlam⟩ q)| < eps) :
    is_dense_green_ratio_limit z lam (b (lam : ℝ) .minus) := by
  classical
  intro q
  let Q := rationalCocycleEndpoint q
  let C : ℝ := |Q.1.1| + |Q.1.2| + |Q.2.1| + |Q.2.2| + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hQ : Q ∈ ratioEndpointBox C := by
    dsimp [ratioEndpointBox, C]
    have := abs_nonneg Q.1.1
    have := abs_nonneg Q.1.2
    have := abs_nonneg Q.2.1
    have := abs_nonneg Q.2.2
    constructor <;> first | linarith | (constructor <;> first | linarith | (constructor <;> linarith))
  -- The selected ray eventually lies in every source region and has zero slope error.
  have happrox : ∀ eps : ℝ, 0 < eps → ∀ᶠ n : ℕ in atTop,
      ∃ v : ℝ, is_point_source_ratio z (-((n : ℝ) + 1))
        ((lam : ℝ) * ((n : ℝ) + 1)) Q.1.1 Q.1.2 Q.2.1 Q.2.2 v ∧
        |v - Real.exp (unsignedBusemann b ⟨(lam : ℝ), hlam⟩ Q)| < eps := by
    intro eps heps
    obtain ⟨R, δ, hR, hδ, hbound⟩ := h C eps hC heps
    obtain ⟨N, hN⟩ := exists_nat_gt (-R)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    have hr : -((n : ℝ) + 1) ≤ R := by linarith
    have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hs : ((lam : ℝ) * ((n : ℝ) + 1)) / (-((n : ℝ) + 1)) + (lam : ℝ) = 0 := by
      field_simp [hne]
      ring
    apply hbound _ hr _
    · rw [hs, abs_zero]; exact hδ
    · exact hQ
  -- Choose a literal ratio eventually, and compare it with each epsilon witness.
  have hex := happrox 1 zero_lt_one
  let v : ℕ → ℝ := fun n => if hn : ∃ x : ℝ, is_point_source_ratio z (-((n : ℝ) + 1))
      ((lam : ℝ) * ((n : ℝ) + 1)) Q.1.1 Q.1.2 Q.2.1 Q.2.2 x then Classical.choose hn else 0
  have hv : ∀ᶠ n : ℕ in atTop, is_point_source_ratio z (-((n : ℝ) + 1))
      ((lam : ℝ) * ((n : ℝ) + 1)) Q.1.1 Q.1.2 Q.2.1 Q.2.2 (v n) := by
    filter_upwards [hex] with n hn
    have he : ∃ x : ℝ, is_point_source_ratio z (-((n : ℝ) + 1))
      ((lam : ℝ) * ((n : ℝ) + 1)) Q.1.1 Q.1.2 Q.2.1 Q.2.2 x := ⟨hn.choose, hn.choose_spec.1⟩
    dsimp only [v]
    rw [dite_eq_left he]
    exact Classical.choose_spec he
  refine ⟨v, hv, ?_⟩
  apply Metric.tendsto_atTop.mpr
  intro eps heps
  apply eventually_atTop.mp
  filter_upwards [hv, happrox eps heps] with n hn hε
  obtain ⟨w, hw, hwε⟩ := hε
  obtain ⟨_, _, _, hv_eq⟩ := hn
  obtain ⟨_, _, _, hw_eq⟩ := hw
  have hvw : v n = w := hv_eq.trans hw_eq.symm
  simpa only [Real.dist_eq, hvw, unsignedBusemann, Q] using hwε


/-- The extended and original fields agree in the descent of `cor:what->w`,
under the point-source certificate of `pr:buslim`. -/
theorem extended_busemann_eq_original_ae
    (P : Measure HermiteSobolev.HDual)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (B : HermiteSobolev.HDual → SignedCocycle) (hB : is_original_noise_busemann P W Z B)
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual rationalBusemannSlopes))
    [IsProbabilityMeasure ν]
    (hbase : @MeasurePreserving _ _ (extendedSigma ν) (HermiteSobolev.completedSigma P)
      extendedBase (extendedProbability ν) (HermiteSobolev.completedMeasure P))
    (F : ExtendedSpace HermiteSobolev.HDual rationalBusemannSlopes → SignedCocycle)
    (hF : is_dense_signed_extension ν F)
    (hag : ∀ a : DenseSlopeIndex rationalBusemannSlopes, ∀ᵐ p ∂extendedProbability ν,
      F p a.1 .minus = extendedBusemann p a ∧
      F p a.1 .plus = extendedBusemann p a)
    (hequal : ∀ a : ℚ, ∀ᵐ p ∂extendedProbability ν,
      (a : ℝ) ∈ equalSignDomain (F p))
    (hpoint : ∃ E : Set (ExtendedSpace HermiteSobolev.HDual rationalBusemannSlopes),
      @MeasurableSet _ (extendedSigma ν) E ∧ extendedProbability ν E = 1 ∧
      ∀ p ∈ E, ∀ a : ℝ,
      a ∉ extendedExceptionalSlopes (F p) →
      ∃ ha : a ∈ equalSignDomain (F p),
        ∀ C eps : ℝ, 0 < C → 0 < eps →
          ∃ R delta : ℝ, R < 0 ∧ 0 < delta ∧
            ∀ r : ℝ, r ≤ R → ∀ w : ℝ, |w / r + a| < delta →
              ∀ q ∈ ratioEndpointBox C, ∃ ratio : ℝ,
                is_point_source_ratio (Z p.1) r w q.1.1 q.1.2 q.2.1 q.2.2 ratio ∧
                |ratio - Real.exp (unsignedBusemann (F p) ⟨a, ha⟩ q)| < eps) :
    ∀ᵐ p ∂extendedProbability ν, F p = B (extendedBase p) := by
  -- Pull the original reconstruction event back along the completed projection.
  have hborig := by
    let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual rationalBusemannSlopes) := extendedSigma ν
    let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P
    exact hbase.quasiMeasurePreserving.ae hB.2.2.2
  have hag' : ∀ᵐ p ∂extendedProbability ν, ∀ a : ℚ,
      F p (a : ℝ) .minus = extendedBusemann p ⟨(a : ℝ), ⟨a, rfl⟩⟩ :=
    ae_all_iff.mpr (fun a => (hag ⟨(a : ℝ), ⟨a, rfl⟩⟩).mono (fun _ h => h.1))
  have hequal' : ∀ᵐ p ∂extendedProbability ν, ∀ a : ℚ,
      (a : ℝ) ∈ equalSignDomain (F p) := ae_all_iff.mpr hequal
  obtain ⟨E, hE, hEone, hpoint⟩ := hpoint
  have hEae : ∀ᵐ p ∂extendedProbability ν, p ∈ E := by
    let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual rationalBusemannSlopes) := extendedSigma ν
    let : IsProbabilityMeasure (extendedProbability ν) :=
      ⟨(Measure.completion_apply ν Set.univ).trans measure_univ⟩
    exact (mem_ae_iff_prob_eq_one hE).2 hEone
  filter_upwards [hborig, hF, hag', hequal', hEae] with p hp hf ha hs hpE
  have hpt := hpoint p hpE
  -- Both fields have the same rational Green limits and dense signed limits.
  apply greenFactor_witness_unique (Z p.1) (F p) (B p.1)
  · intro a
    have hn : (a : ℝ) ∉ extendedExceptionalSlopes (F p) := by
      intro hex
      obtain ⟨s, x, t, y, hne⟩ := hex
      exact hne (congrArg (fun c : ContinuousCocycle => c ((s,x),(t,y))) (hs a))
    obtain ⟨hsgn, h⟩ := hpt (a : ℝ) hn
    exact dense_green_ratio_limit_of_uniform_point_source (Z p.1) (F p) a hsgn h
  · intro lam sig q
    have he : (fun mu : rationalBusemannSlopes => F p mu.1 .minus) = extendedBusemann p := by
      funext mu
      obtain ⟨a, hae⟩ := mu.2
      have hm : (⟨(a : ℝ), ⟨a, rfl⟩⟩ : rationalBusemannSlopes) = mu := Subtype.ext hae
      simpa only [hm, hae] using ha a
    rw [he]
    exact hf lam sig q
  · exact hp.1
  · exact hp.2


/-- The spatial law in the signed extension descends along the completed base
projection, using the field equality from `cor:what->w`. -/
theorem original_spatial_law_of_extended
    (P : Measure HermiteSobolev.HDual)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (B : HermiteSobolev.HDual → SignedCocycle) (hB : is_original_noise_busemann P W Z B)
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual rationalBusemannSlopes))
    (hbase : @MeasurePreserving _ _ (extendedSigma ν) (HermiteSobolev.completedSigma P)
      extendedBase (extendedProbability ν) (HermiteSobolev.completedMeasure P))
    (F : ExtendedSpace HermiteSobolev.HDual rationalBusemannSlopes → SignedCocycle)
    (heq : ∀ᵐ p ∂extendedProbability ν, F p = B (extendedBase p))
    (BM : Measure C(ℝ, ℝ)) (t lam : ℝ) (sig : BusemannSign)
    (hlaw : @ProbabilityTheory.IdentDistrib _ _ _ (extendedSigma ν) inferInstance inferInstance
      (fun p => signedSpatialIncrements (F p) lam sig t)
      (fun f => brownianSpatialIncrements f lam) (extendedProbability ν) BM) :
    @ProbabilityTheory.IdentDistrib _ _ _ (HermiteSobolev.completedSigma P) inferInstance inferInstance
      (fun ω => signedSpatialIncrements (B ω) lam sig t)
      (fun f => brownianSpatialIncrements f lam) (HermiteSobolev.completedMeasure P) BM := by
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual rationalBusemannSlopes) := extendedSigma ν
  let μ := extendedProbability ν
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P
  -- Evaluation of a signed cocycle followed by precomposition is measurable.
  have hpath : Measurable (fun ω => signedSpatialIncrements (B ω) lam sig t) := by
    have hev : @Measurable _ _ signedCocycleSigma (borel ContinuousCocycle)
        (fun b : SignedCocycle => b lam sig) :=
      Measurable.of_comap_le (le_iSup_of_le lam (le_iSup_of_le sig le_rfl))
    let Q : C(ℝ × ℝ, (ℝ × ℝ) × (ℝ × ℝ)) :=
      ⟨fun p => ((t, p.1), (t, p.2)), by fun_prop⟩
    exact (ContinuousMap.continuous_precomp Q).measurable.comp (hev.comp hB.1)
  -- The projection preserves the law, and the two extended paths agree a.e.
  have he : (fun p => signedSpatialIncrements (F p) lam sig t) =ᵐ[μ]
      (fun p => signedSpatialIncrements (B (extendedBase p)) lam sig t) := by
    filter_upwards [heq] with p hp
    rw [hp]
  refine ⟨hpath.aemeasurable, hlaw.aemeasurable_snd, ?_⟩
  calc
    _ = Measure.map (fun p => signedSpatialIncrements (B (extendedBase p)) lam sig t)
          (μ) := by
      rw [← hbase.map_eq, Measure.map_map hpath hbase.measurable]
      rfl
    _ = Measure.map (fun p => signedSpatialIncrements (F p) lam sig t)
          (μ) := (Measure.map_congr he).symm
    _ = _ := hlaw.map_eq

end KPZErgodicity
end
