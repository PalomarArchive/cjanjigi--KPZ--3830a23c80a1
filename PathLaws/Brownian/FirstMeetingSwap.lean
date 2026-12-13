module

public import PathLaws.Frozen.BI.P5FirstMeetingSwap.TranslatedVectorPathOn
public import PathLaws.Frozen.BI.P5FirstMeetingSwap.FirstMeetingTime
public import PathLaws.Frozen.BI.P5FirstMeetingSwap.CollisionSuffixSwap
public import PathLaws.Frozen.BI.P5FirstMeetingSwap.FirstMeetingSwap

public import PathLaws.Markov.ClosedSetHit
public import PathLaws.Brownian.FirstMeetingSwapAux
public import PathLaws.Measure.InvariantIntegral
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# First-meeting suffix exchange

Continuous-path, Brownian law-preservation and weighted-cancellation
providers for [BI-4.1].

The swapped paths have their actual domain `[0,T]`. The meeting time is the
existing capped first hit `hittingBtwn`, applied to their difference. Clamping
the evaluation time only extends this process so that `hittingBtwn` is typed;
on its search interval the evaluation time is unchanged. A cap with no earlier
meeting leaves the pair unchanged, whether or not a meeting occurs at the cap.

The Brownian law statements require the centered reference coordinates only
through `T + T`, in their joint natural filtration, before adding deterministic
starts. This is the fixed-length-future argument of [BI-4.1]. Support-entry
times, their ordering with the meeting time, and initial support membership
use the imported closed-set hitting API, rather than another stopping-time
definition. Equal initial positions give meeting time zero.

For the cancellation statements, the weight is the product of the two path
weights and the antisymmetric functional is the post-meeting path functional.
Their invariance and antisymmetry are genuine hypotheses of the general
weighted cancellation theorem. Its Brownian law preservation is a conclusion
above, not an additional hypothesis. The parameterized form allows the weight
identities to hold for almost every environment, as obtained by product Fubini.
-/

namespace PathLaws

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-! ### Definitions -/



example {ι : Type*} (T : ℝ≥0) (x : ι → ℝ)
    (w : ι → C(ℝ≥0, ℝ)) (i : ι) (u : Set.Iic T) :
    translatedVectorPathOn T x w i u = x i + w i u.1 := by
  rfl



example (T : ℝ≥0) (w : Fin 2 → C(Set.Iic T, ℝ)) :
    firstMeetingTime T w =
      hittingBtwn
        (fun u z => z 1 ⟨min u T, min_le_right u T⟩ -
          z 0 ⟨min u T, min_le_right u T⟩) {0} 0 T w := by
  rfl



example (T : ℝ≥0) (r : Set.Iic T) (w : Fin 2 → C(Set.Iic T, ℝ))
    (hcollision : w 0 r = w 1 r) (i : Fin 2) (u : Set.Iic T) :
    collisionSuffixSwap T r w hcollision i u =
      if u.1 ≤ r.1 then w i u else w (Equiv.swap (0 : Fin 2) 1 i) u := by
  rfl



example (T : ℝ≥0) (w : Fin 2 → C(Set.Iic T, ℝ)) (i : Fin 2)
    (u : Set.Iic T) :
    firstMeetingSwap T w i u =
      if firstMeetingTime T w < T then
        (if u.1 ≤ firstMeetingTime T w then w i u
          else w (Equiv.swap (0 : Fin 2) 1 i) u)
      else w i u := by
  classical
  by_cases hlt : firstMeetingTime T w < T
  · rw [firstMeetingSwap, dite_eq_left hlt, ite_eq_left hlt]
    rfl
  · rw [firstMeetingSwap, dite_eq_right hlt, ite_eq_right hlt]

/-- The suffix exchange has its literal prefix/suffix formula throughout the
finite path domain, including an empty suffix at the cap [BI-4.1]. -/
theorem firstMeetingSwap_apply_provider (T : ℝ≥0) (w : Fin 2 → C(Set.Iic T, ℝ))
    (i : Fin 2) (u : Set.Iic T) :
    firstMeetingSwap T w i u =
      if u.1 ≤ firstMeetingTime T w then w i u
      else w (Equiv.swap (0 : Fin 2) 1 i) u := by
  classical
  -- A stop at the cap leaves only the prefix.
  by_cases hlt : firstMeetingTime T w < T
  · rw [firstMeetingSwap, dite_eq_left hlt]
    rfl
  · have hcap : firstMeetingTime T w = T :=
      le_antisymm (hittingBtwn_le w) (le_of_not_gt hlt)
    rw [firstMeetingSwap, dite_eq_right hlt, ite_eq_left (by rw [hcap]; exact u.2)]

/-- Identical initial positions give exact meeting time zero [BI-4.1].
Together with the imported initial-target lemma this also covers support
entry at time zero whenever the target contains zero. -/
theorem firstMeetingTime_eq_zero_of_initial_eq_provider (T : ℝ≥0)
    (w : Fin 2 → C(Set.Iic T, ℝ))
    (hstart : w 0 ⟨0, T.2⟩ = w 1 ⟨0, T.2⟩) :
    firstMeetingTime T w = 0 := by
  -- Initial collision is initial membership in the closed target.
  apply hittingBtwn_eq_zero_of_mem_provider
  simpa only [min_eq_left (show (0 : ℝ≥0) ≤ T from zero_le),
    Set.mem_singleton_iff, sub_eq_zero] using hstart.symm

/-- If the first capped meeting is at `T`, the exchange is the identity.
The hypothesis includes no meeting and a first meeting exactly at the cap,
by the imported closed-target cap characterization [BI-4.1]. -/
theorem firstMeetingSwap_eq_self_of_eq_cap_provider (T : ℝ≥0)
    (w : Fin 2 → C(Set.Iic T, ℝ)) (hcap : firstMeetingTime T w = T) :
    firstMeetingSwap T w = w := by
  -- The cap has an empty suffix.
  rw [firstMeetingSwap, dite_eq_right (by rw [hcap]; exact lt_irrefl T)]

/-- With identical initial positions, suffix exchange exchanges the complete
pair, also when `T = 0` [BI-4.1]. -/
theorem firstMeetingSwap_apply_of_initial_eq_provider (T : ℝ≥0)
    (w : Fin 2 → C(Set.Iic T, ℝ))
    (hstart : w 0 ⟨0, T.2⟩ = w 1 ⟨0, T.2⟩) (i : Fin 2)
    (u : Set.Iic T) :
    firstMeetingSwap T w i u = w (Equiv.swap (0 : Fin 2) 1 i) u := by
  classical
  rw [firstMeetingSwap_apply_provider,
    firstMeetingTime_eq_zero_of_initial_eq_provider T w hstart]
  -- At zero the two prefixes already coincide; at positive times exchange.
  split_ifs with hu
  · have heq : u = ⟨0, T.2⟩ := Subtype.ext (le_antisymm hu zero_le)
    subst u
    fin_cases i
    · simpa using hstart
    · simpa using hstart.symm
  · rfl

/-- The difference is unchanged before the meeting and negated afterward.
This supplies oddness of post-meeting path functionals in [BI-4.1]. -/
theorem firstMeetingSwap_difference_provider (T : ℝ≥0)
    (w : Fin 2 → C(Set.Iic T, ℝ)) (u : Set.Iic T) :
    firstMeetingSwap T w 1 u - firstMeetingSwap T w 0 u =
      if u.1 ≤ firstMeetingTime T w then w 1 u - w 0 u
      else -(w 1 u - w 0 u) := by
  classical
  -- Suffix exchange reverses the orientation of the difference.
  simp only [firstMeetingSwap_apply_provider, Equiv.swap_apply_left,
    Equiv.swap_apply_right]
  split_ifs
  · rfl
  · exact (neg_sub _ _).symm

/-- The sum of the same observable of both positions is unchanged at every
time. This covers path-kernel sums and terminal-reward sums in [BI-4.1]. -/
theorem firstMeetingSwap_observable_sum_provider {E : Type*} [AddCommMonoid E]
    (T : ℝ≥0) (w : Fin 2 → C(Set.Iic T, ℝ))
    (f : Set.Iic T → ℝ → E) (u : Set.Iic T) :
    f u (firstMeetingSwap T w 0 u) + f u (firstMeetingSwap T w 1 u) =
      f u (w 0 u) + f u (w 1 u) := by
  classical
  -- Exchange only permutes the two terms.
  simp only [firstMeetingSwap_apply_provider, Equiv.swap_apply_left,
    Equiv.swap_apply_right]
  split_ifs
  · rfl
  · exact add_comm _ _

/-- Swapping the suffixes leaves the exact first meeting unchanged [BI-4.1]. -/
theorem firstMeetingTime_firstMeetingSwap_provider (T : ℝ≥0)
    (w : Fin 2 → C(Set.Iic T, ℝ)) :
    firstMeetingTime T (firstMeetingSwap T w) = firstMeetingTime T w := by
  classical
  -- The zero set is unchanged: the difference is either itself or its negative.
  have hzero (u : ℝ≥0) :
      firstMeetingSwap T w 1 ⟨min u T, min_le_right u T⟩ -
          firstMeetingSwap T w 0 ⟨min u T, min_le_right u T⟩ = 0 ↔
      w 1 ⟨min u T, min_le_right u T⟩ -
          w 0 ⟨min u T, min_le_right u T⟩ = 0 := by
    rw [firstMeetingSwap_difference_provider]
    split_ifs
    · rfl
    · exact neg_eq_zero
  -- The capped first-hit construction depends only on this zero set.
  unfold firstMeetingTime hittingBtwn
  simp only [Set.mem_singleton_iff, hzero]

/-- First-meeting suffix exchange is an involution on continuous path pairs,
including no meeting, meeting at the cap and identical starts [BI-4.1]. -/
theorem firstMeetingSwap_involutive_provider (T : ℝ≥0) :
    Function.Involutive (firstMeetingSwap T) := by
  classical
  intro w
  funext i
  apply ContinuousMap.ext
  intro u
  -- Both exchanges use the same cut; the coordinate transposition squares to one.
  simp only [firstMeetingSwap_apply_provider,
    firstMeetingTime_firstMeetingSwap_provider]
  split_ifs
  · rfl
  · rw [Equiv.swap_apply_self]

private theorem measurable_firstMeetingTime (T : ℝ≥0) :
    Measurable (firstMeetingTime T) := by
  have heval (i : Fin 2) (u : Set.Iic T) :
      Measurable (fun w : Fin 2 → C(Set.Iic T, ℝ) => w i u) :=
    (ContinuousMap.measurable_eval u).comp (measurable_pi_apply i)
  -- Closed-target hitting is a stop in the constant full-observation filtration.
  have hstop := @isStoppingTime_hittingBtwn_of_continuous_provider
    (Fin 2 → C(Set.Iic T, ℝ)) ℝ _ _ _ _ MeasurableSpace.pi
    (⊤ : Filtration ℝ≥0 (MeasurableSpace.pi : MeasurableSpace (Fin 2 → C(Set.Iic T, ℝ))))
    (fun u (w : Fin 2 → C(Set.Iic T, ℝ)) =>
      w 1 ⟨min u T, min_le_right u T⟩ - w 0 ⟨min u T, min_le_right u T⟩)
    {0} T isClosed_singleton
    (fun w =>
      ((w 1).continuous.comp ((continuous_id.min continuous_const).subtype_mk _)).sub
      ((w 0).continuous.comp ((continuous_id.min continuous_const).subtype_mk _)))
    (by
      intro u
      change Measurable (fun w : Fin 2 → C(Set.Iic T, ℝ) =>
        w 1 ⟨min u T, min_le_right u T⟩ - w 0 ⟨min u T, min_le_right u T⟩)
      exact (heval 1 _).sub (heval 0 _))
  have hm := hstop.measurable'.untopD 0
  dsimp only [inferInstance, WithTop.untopD_coe] at hm
  exact hm

/-- First-meeting suffix exchange is measurable on the finite continuous-path
space with its compact-open Borel structure [BI-4.1]. -/
theorem measurable_firstMeetingSwap_provider (T : ℝ≥0) :
    Measurable (firstMeetingSwap T) := by
  classical
  let : LocallyCompactSpace (Set.Iic T) := isClosed_Iic.locallyCompactSpace
  -- Evaluation generates the Borel structure of finite continuous-path space.
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  simp only [firstMeetingSwap_apply_provider]
  exact Measurable.ite
    (measurableSet_le measurable_const (measurable_firstMeetingTime T))
    ((ContinuousMap.measurable_eval u).comp (measurable_pi_apply i))
    ((ContinuousMap.measurable_eval u).comp (measurable_pi_apply _))

private theorem measurable_translatedVectorPathOn (T : ℝ≥0) (x : Fin 2 → ℝ) :
    Measurable (translatedVectorPathOn T x) := by
  let : LocallyCompactSpace (Set.Iic T) := isClosed_Iic.locallyCompactSpace
  exact Measurable.of_eval fun i => ContinuousMap.measurable_iff_eval.mpr fun u =>
    measurable_const.add ((ContinuousMap.measurable_eval u.1).comp (measurable_pi_apply i))

/-- Suffix exchange preserves the joint law of independent Brownian paths
with arbitrary deterministic starts. Only the centered vector process through
`2T` in its joint natural filtration is required, as in [BI-4.1]. -/
theorem measurePreserving_firstMeetingSwap_provider (T : ℝ≥0)
    (P : Measure (Fin 2 → C(ℝ≥0, ℝ)))
    (hB : IsBrownianVectorOn (brownianVectorNaturalFiltration (ι := Fin 2))
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (T + T)
      (fun u w => brownianVectorEval u.1 w) P)
    (x : Fin 2 → ℝ) :
    MeasurePreserving (firstMeetingSwap T)
      (P.map (translatedVectorPathOn T x))
      (P.map (translatedVectorPathOn T x)) := by
  classical
  let Z (u : ℝ≥0) (w : Fin 2 → C(ℝ≥0, ℝ)) :=
    x 1 + w 1 (min u T) - (x 0 + w 0 (min u T))
  let τ := fun w => firstMeetingTime T (translatedVectorPathOn T x w)
  have hZ (w : Fin 2 → C(ℝ≥0, ℝ)) : Continuous (fun u => Z u w) :=
    (continuous_const.add ((w 1).continuous.comp (continuous_id.min continuous_const))).sub
      (continuous_const.add ((w 0).continuous.comp (continuous_id.min continuous_const)))
  have hA : Adapted (brownianVectorNaturalFiltration (ι := Fin 2)) Z := by
    intro u
    exact (measurable_const.add (FirstMeetingSwapAux.measurable_eval_past 1 _ u (min_le_left _ _))).sub
      (measurable_const.add (FirstMeetingSwapAux.measurable_eval_past 0 _ u (min_le_left _ _)))
  -- The exact collision time is a bounded stop in the joint natural filtration.
  have hτ : IsStoppingTime (brownianVectorNaturalFiltration (ι := Fin 2))
      (fun w => (τ w : WithTop ℝ≥0)) :=
    isStoppingTime_hittingBtwn_of_continuous_provider
      brownianVectorNaturalFiltration Z {0} T isClosed_singleton hZ hA
  have hcap (w : Fin 2 → C(ℝ≥0, ℝ)) : τ w ≤ T := hittingBtwn_le _
  have hcollision (w : Fin 2 → C(ℝ≥0, ℝ)) (hlt : τ w < T) :
      x 0 + w 0 (τ w) = x 1 + w 1 (τ w) := by
    have hh := hittingBtwn_mem_of_lt_of_isClosed_provider Z {0} T w
      isClosed_singleton (hZ w) hlt
    change Z (τ w) w = 0 at hh
    dsimp only [Z] at hh
    rw [min_eq_left (hcap w)] at hh
    exact (sub_eq_zero.mp hh).symm
  -- Strong Markov and coordinate exchange preserve the reconstructed raw path law.
  have hrec := FirstMeetingSwapAux.map_reconstruct_exchange T P hB τ hτ hcap x
  have hformula :
      (fun w (i : Fin 2) (u : Set.Iic T) =>
        firstMeetingSwap T (translatedVectorPathOn T x w) i u) =
      (fun w (i : Fin 2) (u : Set.Iic T) =>
        x i + w i (min u.1 (τ w)) +
          brownianVectorIncrementPathOn T (τ w) w (Equiv.swap (0 : Fin 2) 1 i)
            ⟨min (u.1 - τ w) T, min_le_right _ _⟩) := by
    funext w i u
    rw [firstMeetingSwap_apply_provider]
    change (if u.1 ≤ τ w then x i + w i u.1
      else x (Equiv.swap (0 : Fin 2) 1 i) + w (Equiv.swap (0 : Fin 2) 1 i) u.1) = _
    change _ = x i + w i (min u.1 (τ w)) +
      (w (Equiv.swap (0 : Fin 2) 1 i) (τ w + min (u.1 - τ w) T) -
        w (Equiv.swap (0 : Fin 2) 1 i) (τ w))
    rw [min_eq_left ((tsub_le_self : u.1 - τ w ≤ u.1).trans u.2)]
    by_cases hu : u.1 ≤ τ w
    · rw [ite_eq_left hu, min_eq_left hu, tsub_eq_zero_of_le hu, add_zero, sub_self, add_zero]
    · have htu := le_of_not_ge hu
      rw [ite_eq_right hu, min_eq_right htu, add_tsub_cancel_of_le htu]
      have hc : x i + w i (τ w) =
          x (Equiv.swap (0 : Fin 2) 1 i) + w (Equiv.swap (0 : Fin 2) 1 i) (τ w) := by
        have hh := hcollision w ((lt_of_not_ge hu).trans_le u.2)
        fin_cases i
        · change x 0 + w 0 (τ w) = x ((Equiv.swap (0 : Fin 2) 1) 0) +
            w ((Equiv.swap (0 : Fin 2) 1) 0) (τ w)
          rw [Equiv.swap_apply_left]
          exact hh
        · change x 1 + w 1 (τ w) = x ((Equiv.swap (0 : Fin 2) 1) 1) +
            w ((Equiv.swap (0 : Fin 2) 1) 1) (τ w)
          rw [Equiv.swap_apply_right]
          exact hh.symm
      linarith only [hc]
  -- Evaluation generates the continuous-path Borel structure.
  refine ⟨measurable_firstMeetingSwap_provider T, ?_⟩
  apply FirstMeetingSwapAux.measure_eq_of_eval_map_eq T
  have he : Measurable (fun (z : Fin 2 → C(Set.Iic T, ℝ)) (i : Fin 2)
      (u : Set.Iic T) => z i u) := Measurable.of_eval fun i =>
    Measurable.of_eval fun u => (ContinuousMap.measurable_eval u).comp (measurable_pi_apply i)
  rw [Measure.map_map he (measurable_firstMeetingSwap_provider T),
    Measure.map_map (he.comp (measurable_firstMeetingSwap_provider T))
      (measurable_translatedVectorPathOn T x),
    Measure.map_map he (measurable_translatedVectorPathOn T x)]
  change P.map (fun w (i : Fin 2) (u : Set.Iic T) =>
    firstMeetingSwap T (translatedVectorPathOn T x w) i u) = _
  rw [hformula]
  exact hrec

/-- An integrable antisymmetric functional has zero Brownian expectation
against an invariant weight. The product need only be integrable; the weight
can be signed and unbounded. This cancels the post-meeting term in [BI-4.1]. -/
theorem integral_weight_mul_eq_zero_of_firstMeetingSwap_provider (T : ℝ≥0)
    (P : Measure (Fin 2 → C(ℝ≥0, ℝ)))
    (hB : IsBrownianVectorOn (brownianVectorNaturalFiltration (ι := Fin 2))
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (T + T)
      (fun u w => brownianVectorEval u.1 w) P)
    (x : Fin 2 → ℝ)
    (weight F : (Fin 2 → C(Set.Iic T, ℝ)) → ℝ)
    (hweight : ∀ᵐ w ∂P.map (translatedVectorPathOn T x),
      weight (firstMeetingSwap T w) = weight w)
    (hF : ∀ᵐ w ∂P.map (translatedVectorPathOn T x),
      F (firstMeetingSwap T w) = -F w)
    (hInt : Integrable (fun w => weight w * F w)
      (P.map (translatedVectorPathOn T x))) :
    Integrable (fun w => weight w * F w) (P.map (translatedVectorPathOn T x)) ∧
      (∫ w, weight w * F w ∂P.map (translatedVectorPathOn T x)) = 0 := by
  -- The suffix exchange preserves the path law.
  have hmp := measurePreserving_firstMeetingSwap_provider T P hB x
  have hodd : (fun w => weight (firstMeetingSwap T w) * F (firstMeetingSwap T w)) =ᵐ[
      P.map (translatedVectorPathOn T x)] (fun w => -(weight w * F w)) := by
    filter_upwards [hweight, hF] with w hw hf
    rw [hw, hf, mul_neg]
  -- Invariance of the weight and oddness of the functional force cancellation.
  exact ⟨hInt, integral_eq_zero_of_measurePreserving_neg hmp hInt hodd⟩

/-- Joint integrability and almost-everywhere invariance of an environment
dependent weight give the same cancellation for almost every environment.
This is the product-Fubini form used by the joint weights in [BI-4.1]. -/
theorem ae_integral_weight_mul_eq_zero_of_firstMeetingSwap_provider
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [SFinite ν]
    (T : ℝ≥0) (P : Measure (Fin 2 → C(ℝ≥0, ℝ)))
    (hB : IsBrownianVectorOn (brownianVectorNaturalFiltration (ι := Fin 2))
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (T + T)
      (fun u w => brownianVectorEval u.1 w) P)
    (x : Fin 2 → ℝ)
    (weight : Ω → (Fin 2 → C(Set.Iic T, ℝ)) → ℝ)
    (F : (Fin 2 → C(Set.Iic T, ℝ)) → ℝ)
    (hweight : ∀ᵐ ω ∂ν, ∀ᵐ w ∂P.map (translatedVectorPathOn T x),
      weight ω (firstMeetingSwap T w) = weight ω w)
    (hF : ∀ᵐ w ∂P.map (translatedVectorPathOn T x),
      F (firstMeetingSwap T w) = -F w)
    (hInt : Integrable (fun p => weight p.1 p.2 * F p.2)
      (ν.prod (P.map (translatedVectorPathOn T x)))) :
    ∀ᵐ ω ∂ν,
      Integrable (fun w => weight ω w * F w) (P.map (translatedVectorPathOn T x)) ∧
        (∫ w, weight ω w * F w ∂P.map (translatedVectorPathOn T x)) = 0 := by
  let : IsProbabilityMeasure P := hB.probability
  -- Fubini supplies integrability of almost every environment section.
  filter_upwards [hweight, hInt.prod_right_ae] with ω hw hi
  exact integral_weight_mul_eq_zero_of_firstMeetingSwap_provider T P hB x
    (weight ω) F hw hF hi

end PathLaws
end
