module

public import GreensCDRP.Polymer.BoundaryGreenTestAux
import Mathlib.Topology.Sequences
import Mathlib.Tactic

/-! Continuity of the Green test numerator on the domain of `thm:polyreg(iv)`. -/

@[expose] public section

namespace GreensCDRP

open MeasureTheory Set Filter Topology

/-- The Green test numerator extends continuously to either evaluation endpoint
while the full duration stays positive (`thm:polyreg(iv)`, PO-8). -/
theorem continuous_green_test_on_closed_evaluation_domain
    (z : NormalizedGreenFunction) (r : ℝ) (f : ℝ → ℝ)
    (hgr : ∀ (T B : ℝ), 1 < T → 1 < B → ∃ C : ℝ, 0 < C ∧
      ∀ (s y t x β : ℝ) (h : s ≤ t), s ∈ Icc (-T) T → t ∈ Icc (-T) T →
        β ∈ Icc (-B) B → |normalizedGreen z β s y t x h| ≤
          C * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)))
    (hf : Continuous f ∧ HasCompactSupport f)
    (hdiag : ∀ (s y x β : ℝ), normalizedGreen z β s y s x le_rfl = 1) :
    (∀ p : {p : ℝ × ℝ × ℝ × ℝ × ℝ // p.2.1 < r ∧ r < p.2.2.2.1},
      Integrable (fun a => f a *
        greenFunction z p.1.1 p.1.2.1 p.1.2.2.1 r a p.2.1 *
        greenFunction z p.1.1 r a p.1.2.2.2.1 p.1.2.2.2.2 p.2.2) volume) ∧
    Continuous (fun p : {p : ℝ × ℝ × ℝ × ℝ × ℝ //
        p.2.1 ≤ r ∧ r ≤ p.2.2.2.1 ∧ p.2.1 < p.2.2.2.1} =>
      if hs : p.1.2.1 = r then
        f p.1.2.2.1 * greenFunction z p.1.1 p.1.2.1 p.1.2.2.1
          p.1.2.2.2.1 p.1.2.2.2.2 p.2.2.2
      else if ht : r = p.1.2.2.2.1 then
        f p.1.2.2.2.2 * greenFunction z p.1.1 p.1.2.1 p.1.2.2.1
          p.1.2.2.2.1 p.1.2.2.2.2 p.2.2.2
      else ∫ a, f a *
        greenFunction z p.1.1 p.1.2.1 p.1.2.2.1 r a (lt_of_le_of_ne p.2.1 hs) *
        greenFunction z p.1.1 r a p.1.2.2.2.1 p.1.2.2.2.2
          (lt_of_le_of_ne p.2.2.1 ht)) := by
  classical
  let Strict := {p : ℝ × ℝ × ℝ × ℝ × ℝ // p.2.1 < r ∧ r < p.2.2.2.1}
  let Closed := {p : ℝ × ℝ × ℝ × ℝ × ℝ //
    p.2.1 ≤ r ∧ r ≤ p.2.2.2.1 ∧ p.2.1 < p.2.2.2.1}
  let I : Strict → ℝ := fun p => ∫ a, f a *
    greenFunction z p.1.1 p.1.2.1 p.1.2.2.1 r a p.2.1 *
    greenFunction z p.1.1 r a p.1.2.2.2.1 p.1.2.2.2.2 p.2.2
  let J : Closed → ℝ := fun p =>
    if hs : p.1.2.1 = r then
      f p.1.2.2.1 * greenFunction z p.1.1 p.1.2.1 p.1.2.2.1
        p.1.2.2.2.1 p.1.2.2.2.2 p.2.2.2
    else if ht : r = p.1.2.2.2.1 then
      f p.1.2.2.2.2 * greenFunction z p.1.1 p.1.2.1 p.1.2.2.1
        p.1.2.2.2.1 p.1.2.2.2.2 p.2.2.2
    else I ⟨p.1, lt_of_le_of_ne p.2.1 hs, lt_of_le_of_ne p.2.2.1 ht⟩
  -- The accepted interior result supplies integrability and interior continuity.
  obtain ⟨C, hC⟩ := hf.2.exists_bound_of_continuous hf.1
  have hInt := continuous_integral_green_at_interior z r f hgr
    ⟨hf.1.measurable, C, fun a => by simpa only [Real.norm_eq_abs] using hC a⟩
  refine ⟨hInt.1, ?_⟩
  change Continuous J
  have hG : Continuous (fun p : Closed => greenFunction z p.1.1 p.1.2.1 p.1.2.2.1
      p.1.2.2.2.1 p.1.2.2.2.2 p.2.2.2) :=
    (continuous_greenFunction_strict_parameters z).comp
      (show Continuous (fun p : Closed =>
        (⟨p.1, p.2.2.2⟩ : {v : ℝ × ℝ × ℝ × ℝ × ℝ // v.2.1 < v.2.2.2.1})) from
        Continuous.subtype_mk continuous_subtype_val _)
  have hL : Continuous (fun p : Closed => f p.1.2.2.1 * greenFunction z p.1.1
      p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2.2.2) :=
    (hf.1.comp (by fun_prop)).mul hG
  have hR : Continuous (fun p : Closed => f p.1.2.2.2.2 * greenFunction z p.1.1
      p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2.2.2) :=
    (hf.1.comp (by fun_prop)).mul hG
  -- Interior sequences have the heat limit at a boundary and the DCT limit elsewhere.
  have hstrict (pn : ℕ → Strict) (p : Closed)
      (hp : Tendsto (fun n => (pn n).1) atTop (𝓝 p.1)) :
      Tendsto (fun n => I (pn n)) atTop (𝓝 (J p)) := by
    have hβ := hp.fst_nhds
    have hs := hp.snd_nhds.fst_nhds
    have hy := hp.snd_nhds.snd_nhds.fst_nhds
    have ht := hp.snd_nhds.snd_nhds.snd_nhds.fst_nhds
    have hx := hp.snd_nhds.snd_nhds.snd_nhds.snd_nhds
    by_cases hsp : p.1.2.1 = r
    · have hrt : r < p.1.2.2.2.1 := by simpa only [hsp] using p.2.2.2
      have hs0 : Tendsto (fun n => (pn n).1.2.1) atTop (𝓝 r) := by
        simpa only [hsp] using hs
      have hh := tendsto_interior_green_test_at_left_endpoint z r f hf hdiag
        (fun n => (pn n).1.1) (fun n => (pn n).1.2.1) (fun n => (pn n).1.2.2.1)
        (fun n => (pn n).1.2.2.2.1) (fun n => (pn n).1.2.2.2.2)
        p.1.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 hrt
        (fun n => (pn n).2.1) (fun n => (pn n).2.2) hβ hs0 hy ht hx
      dsimp only [J]
      rw [dite_eq_left hsp]
      simpa only [hsp, I] using hh.2
    · by_cases htp : r = p.1.2.2.2.1
      · have hsr : p.1.2.1 < r := by simpa only [← htp] using p.2.2.2
        have ht0 : Tendsto (fun n => (pn n).1.2.2.2.1) atTop (𝓝 r) := by
          simpa only [← htp] using ht
        have hh := tendsto_interior_green_test_at_right_endpoint z r f hf hdiag
          (fun n => (pn n).1.1) (fun n => (pn n).1.2.1) (fun n => (pn n).1.2.2.1)
          (fun n => (pn n).1.2.2.2.1) (fun n => (pn n).1.2.2.2.2)
          p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.2 hsr
          (fun n => (pn n).2.1) (fun n => (pn n).2.2) hβ hs hy ht0 hx
        dsimp only [J]
        rw [dite_eq_right hsp, dite_eq_left htp]
        simpa only [← htp, I] using hh.2
      · let p' : Strict := ⟨p.1, lt_of_le_of_ne p.2.1 hsp, lt_of_le_of_ne p.2.2.1 htp⟩
        have hp' : Tendsto pn atTop (𝓝 p') := tendsto_subtype_rng.mpr hp
        simpa only [J, dite_eq_right hsp, dite_eq_right htp, I, p', Function.comp_def] using
          hInt.2.continuousAt.tendsto.comp hp'
  -- Split subsequences into the two endpoint faces and the strict interior.
  apply continuous_iff_seqContinuous.mpr
  intro pn p hp
  apply tendsto_of_subseq_tendsto
  intro ns hns
  have hq := hp.comp hns
  by_cases hl : ∃ᶠ n in atTop, (pn (ns n)).1.2.1 = r
  · obtain ⟨ms, hms, hm⟩ := exists_seq_forall_of_frequently hl
    have hclosed : IsClosed {q : Closed | q.1.2.1 = r} :=
      isClosed_eq (by fun_prop) continuous_const
    have hsp : p.1.2.1 = r :=
      hclosed.mem_of_tendsto (hq.comp hms) (Eventually.of_forall hm)
    refine ⟨ms, ?_⟩
    convert hL.continuousAt.tendsto.comp (hq.comp hms) using 1
    · funext n
      exact dite_eq_left (hm n)
    · exact congrArg (fun a => 𝓝 a) (dite_eq_left hsp)
  · by_cases hr : ∃ᶠ n in atTop, r = (pn (ns n)).1.2.2.2.1
    · obtain ⟨ms, hms, hm⟩ := exists_seq_forall_of_frequently hr
      have hclosed : IsClosed {q : Closed | r = q.1.2.2.2.1} :=
        isClosed_eq continuous_const (by fun_prop)
      have htp : r = p.1.2.2.2.1 :=
        hclosed.mem_of_tendsto (hq.comp hms) (Eventually.of_forall hm)
      have hsp : p.1.2.1 ≠ r := by
        intro he
        exact p.2.2.2.ne (he.trans htp)
      refine ⟨ms, ?_⟩
      convert hR.continuousAt.tendsto.comp (hq.comp hms) using 1
      · funext n
        have hn : (pn (ns (ms n))).1.2.1 ≠ r := by
          intro he
          exact (pn (ns (ms n))).2.2.2.ne (he.trans (hm n))
        simp only [Function.comp_apply, J, dite_eq_right hn, dite_eq_left (hm n)]
      · simp only [J, dite_eq_right hsp, dite_eq_left htp]
    · have hevent : ∀ᶠ n in atTop,
          (pn (ns n)).1.2.1 ≠ r ∧ r ≠ (pn (ns n)).1.2.2.2.1 :=
        (not_frequently.mp hl).and (not_frequently.mp hr)
      obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
      let ms : ℕ → ℕ := fun n => n + N
      have hn (n : ℕ) := hN (ms n) (Nat.le_add_left N n)
      let qs : ℕ → Strict := fun n => ⟨(pn (ns (ms n))).1,
        lt_of_le_of_ne (pn (ns (ms n))).2.1 (hn n).1,
        lt_of_le_of_ne (pn (ns (ms n))).2.2.1 (hn n).2⟩
      have hqs : Tendsto (fun n => (qs n).1) atTop (𝓝 p.1) :=
        continuous_subtype_val.continuousAt.tendsto.comp
          (hq.comp (tendsto_add_atTop_nat N))
      refine ⟨ms, ?_⟩
      convert hstrict qs p hqs using 1
      funext n
      simp only [Function.comp_apply, J, dite_eq_right (hn n).1, dite_eq_right (hn n).2, qs]

end GreensCDRP

end
