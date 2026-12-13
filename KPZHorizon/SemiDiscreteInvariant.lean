module

public import KPZHorizon.SemiDiscreteInvariantAux
public import KPZHorizon.QueueChainInvariant

@[expose] public section

/-! # Semi-discrete invariance of the KPZ horizon

H, Proposition 4.1 `prop:OCYinvar`, `OCYZinvar`. The proof uses the printed
integer-layer induction and the guarded boundary recursion, followed by
queue-chain invariance at each fresh common-driver update.
-/

open MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues
open PathLaws.Polymer.SemiDiscrete
open KPZHorizon.KHProveSemiDiscrete2

universe u

namespace KPZHorizon

/-- H Proposition 4.1, `prop:OCYinvar` and `OCYZinvar`: normalized semi-discrete
boundary profiles have the exponentiated horizon law at every nonnegative integer level.
The deterministic normalization recursion precedes the law induction, which uses fresh
common drivers on a probability-one subtype of the original sample space. -/
-- ERRATUM KH-E52: integer levels, semi-discrete kernel, and measurable finite positive integrals.
theorem semi_discrete_horizon_invariant_provider {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (β : PositiveTemperature)
    (μ : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ)
    (H : Ω → HorizonPath) (hH : Measurable H) (hHlaw : Measure.map H P = μ)
    (B : Ω → Environment)
    (hBmeas : ∀ j : ℕ, Measurable (fun ω => B ω (j : ℤ)))
    (hB : ∀ j : ℕ, IsTwoSidedBrownianReal (fun ω => B ω (j : ℤ)) P)
    (hBind : iIndepFun (fun (j : ℕ) ω => B ω (j : ℤ)) P)
    (hBH : IndepFun (fun ω (j : ℕ) => B ω (j : ℤ)) H P)
    (n k : ℕ) (lam : OrderedDrifts k) (hlam : ∀ i : Fin k, 0 < lam.1 i) :
    ∃ S : Set Ω, MeasurableSet S ∧ P S = 1 ∧
      ∃ PS : Measure S, IsProbabilityMeasure PS ∧ Measure.map Subtype.val PS = P ∧
        ∃ Z : S → C(ℝ, Fin k → ℝ), Measurable Z ∧
          (∀ (ω : S) (i : Fin k), is_normalized_sd_boundary β (B ω.1) (n : ℤ)
            (expProfile β ((H ω.1).1 (lam.1 i)))
            (PathLaws.WholeLine.profileCoordinate i (Z ω))) ∧
          IdentDistrib Z (horizonExpProjection β lam.1) PS μ := by
  -- The horizon marginal is precisely the invariant finite queue law.
  obtain ⟨Q, hQ, htuple⟩ := horizon_tuple_law β μ hμ lam
  obtain ⟨κ, hκ, _⟩ := queue_kernel_exists_unique_provider β k
  obtain ⟨ν, hν, hνmap, hinv⟩ := mu_queue_invariant_provider β lam hlam Q hQ κ hκ
  let : IsProbabilityMeasure ν := hν
  let e : QueueChainState k → Fin k → C(ℝ, ℝ) := fun η i => (η.1 i).1
  have me : MeasurableEmbedding e := state_embedding k
  let X : Ω → Fin k → C(ℝ, ℝ) := fun ω i => (H ω).1 (lam.1 i)
  have mX : Measurable X := (measurable_horizon_tuple lam.1).comp hH
  have hXlaw : P.map X = ν.map e := by
    calc
      P.map X = (P.map H).map (fun F i => F.1 (lam.1 i)) :=
        (Measure.map_map (measurable_horizon_tuple lam.1) hH).symm
      _ = Q.map (fun Y i => (Y i).1) := by rw [hHlaw, htuple]
      _ = ν.map e := by
        rw [← hνmap, Measure.map_map measurable_forget_pinning measurable_subtype_coe]
        rfl
  obtain ⟨S, mS, hSprob, PS, hPS, hPSmap, Y, mY, hYlaw, hYval,
    D, mD, hDval, hDBrownian⟩ := domain_realization P k ν X mX hXlaw B hBmeas hB
  let : IsProbabilityMeasure PS := hPS
  let d : ZeroSlopeDriver → C(ℝ, ℝ) := fun D => D.1.1
  have md : MeasurableEmbedding d := zeroSlopeDriver_measurableEmbedding
  obtain ⟨T, mT, hT⟩ := queue_update_measurable_provider β k
  let η (t : ℕ) (ω : S) : QueueChainState k :=
    layerSteps T t ((fun i => D i.1 ω), Y ω)
  have mη (t : ℕ) : Measurable (η t) :=
    (measurable_layerSteps T mT t).comp
      ((Measurable.of_eval fun i : Fin t => mD i.1).prodMk mY)
  have hstep (t : ℕ) (ω : S) : η (t + 1) ω = T (D t ω, η t ω) := rfl
  -- First identify the normalized boundary pathwise: the base is `Did`,
  -- and the induction is the final-layer convolution followed by normalization.
  let BP (ω : S) (j : ℤ) : PinnedPath := (D j.toNat ω).1
  have hnorm (t : ℕ) (ω : S) (i : Fin k) :
      is_normalized_sd_boundary β (fun j => (BP ω j).1) (t : ℤ)
        (expProfile β ((Y ω).1 i).1) (expProfile β ((η (t + 1) ω).1 i).1) := by
    induction t with
    | zero =>
      -- Level zero uses the common driver B₀ for every drift.
      exact normalized_sd_boundary_zero_queue_provider β (BP ω) ((Y ω).1 i)
        ((η 1 ω).1 i) (hT (D 0 ω, Y ω) i)
    | succ t ih =>
      -- The same fresh driver B_(t+1) updates every preceding boundary profile.
      have hd : is_d β (BP ω ((t : ℤ) + 1)) ((η (t + 1) ω).1 i)
          ((η (t + 1 + 1) ω).1 i) := by
        have hcast : ((t : ℤ) + 1).toNat = t + 1 := by omega
        rw [hstep (t + 1) ω]
        change is_d β (D ((t : ℤ) + 1).toNat ω).1 _ _
        rw [hcast]
        exact hT (D (t + 1) ω, η (t + 1) ω) i
      have hn := normalized_sd_boundary_succ_queue_provider β (BP ω) t
        ((Y ω).1 i) ((η (t + 1) ω).1 i) ((η (t + 1 + 1) ω).1 i) ih hd
      simpa only [Nat.cast_add, Nat.cast_one] using hn
  -- Now prove the law induction, keeping the fresh driver independent of the state.
  have hInd (t : ℕ) : IndepFun (D t) (η t) PS := by
    -- The fresh Brownian is independent of all preceding layers and the boundary.
    have hBX := hBH.comp measurable_id (measurable_horizon_tuple lam.1)
    have hi := fresh_indep_past P (fun j ω => B ω (j : ℤ)) X hBmeas mX hBind hBX t
    have hiS := indep_comp_law P PS Subtype.val measurable_subtype_coe hPSmap
      (fun ω => B ω (t : ℤ)) (fun ω => ((fun i : Fin t => B ω (i.1 : ℤ)), X ω))
      (hBmeas t) ((Measurable.of_eval fun i : Fin t => hBmeas i.1).prodMk mX) hi
    have hiLift : IndepFun (D t)
        (fun ω => ((fun i : Fin t => D i.1 ω), Y ω)) PS := by
      apply indep_of_embeddings PS _ _ d _ md (past_embedding t k)
      change IndepFun (fun ω => d (D t ω))
        (fun ω => ((fun i : Fin t => (D i.1 ω).1.1), fun i => ((Y ω).1 i).1)) PS
      change IndepFun (fun ω => (D t ω).1.1) _ PS
      simp_rw [hDval, hYval]
      exact hiS
    exact hiLift.comp measurable_id (measurable_layerSteps T mT t)
  have hηlaw (t : ℕ) : PS.map (η t) = ν := by
    induction t with
    | zero => exact hYlaw
    | succ t ih =>
      -- Queue-chain invariance restores the same state law after this layer.
      have ho := queue_output_law_eq_comp PS β k κ hκ (D t) (η t) (η (t + 1))
        (mD t) (mη t) (mη (t + 1)) (hDBrownian t) (hInd t)
        (ae_of_all _ fun ω => by rw [hstep]; exact hT (D t ω, η t ω))
      rw [ih] at ho
      exact ho.trans hinv
  let Z : S → C(ℝ, Fin k → ℝ) := fun ω => expTuple β (e (η (n + 1) ω))
  have mZ : Measurable Z := (measurable_expTuple β k).comp (me.measurable.comp (mη _))
  refine ⟨S, mS, hSprob, PS, hPS, hPSmap, Z, mZ, ?_, ?_⟩
  · intro ω i
    have hn := normalized_congr_nonneg β (fun j => (BP ω j).1) (B ω.1) n
      (expProfile β ((Y ω).1 i).1) (expProfile β ((η (n + 1) ω).1 i).1)
      (fun j => by simpa only [BP, Int.toNat_natCast] using hDval j ω) (hnorm n ω i)
    have hy : ((Y ω).1 i).1 = (H ω.1).1 (lam.1 i) := congrFun (hYval ω) i
    rw [hy] at hn
    exact hn
  · -- Exponentiation transports the invariant state law to `OCYZinvar`.
    refine ⟨mZ.aemeasurable, (measurable_horizonExpProjection β lam.1).aemeasurable, ?_⟩
    calc
      PS.map Z = ((PS.map (η (n + 1))).map e).map (expTuple β) := by
        rw [Measure.map_map me.measurable (mη (n + 1)),
          Measure.map_map (measurable_expTuple β k) (me.measurable.comp (mη (n + 1)))]
        rfl
      _ = (ν.map e).map (expTuple β) := by rw [hηlaw]
      _ = (μ.map (fun F i => F.1 (lam.1 i))).map (expTuple β) := by
        rw [← hXlaw, ← hHlaw, Measure.map_map (measurable_horizon_tuple lam.1) hH]
        rfl
      _ = μ.map (horizonExpProjection β lam.1) :=
        Measure.map_map (measurable_expTuple β k) (measurable_horizon_tuple lam.1)

end KPZHorizon
