module

public import GreensCDRP.Polymer.InteriorGreenTest
public import GreensCDRP.GaussianAdapters.HeatTestApproximation
import GreensCDRP.WalshChaos.ChaosSumScaling
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Tactic

/-! Endpoint limits for the Green test numerator in `thm:polyreg(iv)`. -/

@[expose] public section

namespace GreensCDRP

open MeasureTheory Set Filter Topology

private theorem tendstoUniformly_compact_test
    {P : Type*} [TopologicalSpace P] (F : P → ℝ → ℝ)
    (hF : Continuous (Function.uncurry F)) (f : ℝ → ℝ)
    (hf : Continuous f ∧ HasCompactSupport f) (pn : ℕ → P) (p : P)
    (hp : Tendsto pn atTop (𝓝 p)) :
    TendstoUniformly (fun n a => f a * F (pn n) a) (fun a => f a * F p a) atTop := by
  -- Joint continuity gives uniform convergence on the compact support.
  let H : C(P × ℝ, ℝ) := ⟨fun q => f q.2 * F q.1 q.2,
    (hf.1.comp continuous_snd).mul hF⟩
  have hu := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
    (H.curry.continuous.continuousAt.tendsto.comp hp) (tsupport f) hf.2
  -- Outside that support both weighted tests vanish.
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε] with n hn a
  by_cases ha : a ∈ tsupport f
  · exact hn a ha
  · simp only [image_eq_zero_of_notMem_tsupport ha, zero_mul, dist_self]
    exact hε

/-- The interior numerator tends to its initial-endpoint formula as the initial
time approaches the evaluation time (`thm:polyreg(iv)`). -/
theorem tendsto_interior_green_test_at_left_endpoint
    (z : NormalizedGreenFunction) (r : ℝ) (f : ℝ → ℝ)
    (hf : Continuous f ∧ HasCompactSupport f)
    (hdiag : ∀ (s y x β : ℝ), normalizedGreen z β s y s x le_rfl = 1)
    (βn sn yn tn xn : ℕ → ℝ) (β y t x : ℝ) (ht : r < t)
    (hsn : ∀ n, sn n < r) (htn : ∀ n, r < tn n)
    (hβ : Tendsto βn atTop (𝓝 β)) (hs : Tendsto sn atTop (𝓝 r))
    (hy : Tendsto yn atTop (𝓝 y)) (ht' : Tendsto tn atTop (𝓝 t))
    (hx : Tendsto xn atTop (𝓝 x)) :
    (∀ n, Integrable (fun a => f a * greenFunction z (βn n) (sn n) (yn n) r a (hsn n) *
      greenFunction z (βn n) r a (tn n) (xn n) (htn n)) volume) ∧
    Tendsto (fun n => ∫ a, f a * greenFunction z (βn n) (sn n) (yn n) r a (hsn n) *
      greenFunction z (βn n) r a (tn n) (xn n) (htn n))
      atTop (𝓝 (f y * greenFunction z β r y t x ht)) := by
  let P := {p : ℝ × ℝ × ℝ × ℝ × ℝ // p.2.1 ≤ r ∧ r < p.2.2.2.1}
  let pn : ℕ → P := fun n => ⟨(βn n, sn n, yn n, tn n, xn n), (hsn n).le, htn n⟩
  let p : P := ⟨(β, r, y, t, x), le_rfl, ht⟩
  let F : P → ℝ → ℝ := fun q a =>
    normalizedGreen z q.1.1 q.1.2.1 q.1.2.2.1 r a q.2.1 *
      greenFunction z q.1.1 r a q.1.2.2.2.1 q.1.2.2.2.2 q.2.2
  -- The collapsing normalized leg and the other, positive-gap leg are jointly continuous.
  have hz : Continuous (fun q : P × ℝ =>
      normalizedGreen z q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 r q.2 q.1.2.1) := by
    have hc : Continuous (fun q : P × ℝ =>
        ((⟨(q.1.1.2.1, q.1.1.2.2.1, r, q.2), q.1.2.1⟩ : ↥timeOrderedQuadruples), q.1.1.1)) :=
      (Continuous.subtype_mk (by dsimp [P]; fun_prop) _).prodMk (by dsimp [P]; fun_prop)
    exact z.continuous.comp hc
  have hg : Continuous (fun q : P × ℝ =>
      greenFunction z q.1.1.1 r q.2 q.1.1.2.2.2.1 q.1.1.2.2.2.2 q.1.2.2) := by
    exact (continuous_greenFunction_strict_parameters z).comp
      (show Continuous (fun q : P × ℝ =>
        (⟨(q.1.1.1, r, q.2, q.1.1.2.2.2.1, q.1.1.2.2.2.2), q.1.2.2⟩ :
          {v : ℝ × ℝ × ℝ × ℝ × ℝ // v.2.1 < v.2.2.2.1})) from
        Continuous.subtype_mk (by dsimp [P]; fun_prop) _)
  have hF : Continuous (Function.uncurry F) := hz.mul hg
  have hp : Tendsto pn atTop (𝓝 p) :=
    tendsto_subtype_rng.mpr (hβ.prodMk_nhds
      (hs.prodMk_nhds (hy.prodMk_nhds (ht'.prodMk_nhds hx))))
  have hu := tendstoUniformly_compact_test F hF f hf pn p hp
  have htests (q : P) : Continuous (fun a => f a * F q a) ∧
      HasCompactSupport (fun a => f a * F q a) :=
    ⟨hf.1.mul (hF.comp (continuous_const.prodMk continuous_id)), hf.2.mul_right⟩
  -- The diagonal identity makes the limiting normalized factor one on the support.
  have hlimit : (fun a => f a * F p a) =
      (fun a => f a * greenFunction z β r a t x ht) := by
    funext a
    simp only [F, p, hdiag, one_mul]
  have hd0 : Tendsto (fun n => r - sn n) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := r)).sub hs
  have hheat := tendsto_integral_heat_of_uniform_test (fun n => r - sn n) yn y
    (fun n a => f a * F (pn n) a) (fun a => f a * F p a)
    (fun n => sub_pos.mpr (hsn n)) hd0 hy (fun n => htests (pn n)) (htests p) hu
  -- Restore the collapsing heat factor to recover the original numerator.
  have heq (n : ℕ) :
      (fun a => f a * greenFunction z (βn n) (sn n) (yn n) r a (hsn n) *
        greenFunction z (βn n) r a (tn n) (xn n) (htn n)) =
      (fun a => f a * F (pn n) a * heat (r - sn n) (a - yn n)) := by
    funext a
    dsimp [F, pn, greenFunction]
    ring
  refine ⟨fun n => (heq n).symm ▸ hheat.1 n, ?_⟩
  convert hheat.2 using 1
  · funext n
    exact congrArg (fun g : ℝ → ℝ => ∫ a, g a) (heq n)
  · exact congrArg (fun a : ℝ => 𝓝 a) (congrFun hlimit y).symm

/-- The interior numerator tends to its terminal-endpoint formula as the terminal
time approaches the evaluation time (`thm:polyreg(iv)`). -/
theorem tendsto_interior_green_test_at_right_endpoint
    (z : NormalizedGreenFunction) (r : ℝ) (f : ℝ → ℝ)
    (hf : Continuous f ∧ HasCompactSupport f)
    (hdiag : ∀ (s y x β : ℝ), normalizedGreen z β s y s x le_rfl = 1)
    (βn sn yn tn xn : ℕ → ℝ) (β s y x : ℝ) (hs : s < r)
    (hsn : ∀ n, sn n < r) (htn : ∀ n, r < tn n)
    (hβ : Tendsto βn atTop (𝓝 β)) (hs' : Tendsto sn atTop (𝓝 s))
    (hy : Tendsto yn atTop (𝓝 y)) (ht : Tendsto tn atTop (𝓝 r))
    (hx : Tendsto xn atTop (𝓝 x)) :
    (∀ n, Integrable (fun a => f a * greenFunction z (βn n) (sn n) (yn n) r a (hsn n) *
      greenFunction z (βn n) r a (tn n) (xn n) (htn n)) volume) ∧
    Tendsto (fun n => ∫ a, f a * greenFunction z (βn n) (sn n) (yn n) r a (hsn n) *
      greenFunction z (βn n) r a (tn n) (xn n) (htn n))
      atTop (𝓝 (f x * greenFunction z β s y r x hs)) := by
  let P := {p : ℝ × ℝ × ℝ × ℝ × ℝ // p.2.1 < r ∧ r ≤ p.2.2.2.1}
  let pn : ℕ → P := fun n => ⟨(βn n, sn n, yn n, tn n, xn n), hsn n, (htn n).le⟩
  let p : P := ⟨(β, s, y, r, x), hs, le_rfl⟩
  let F : P → ℝ → ℝ := fun q a =>
    greenFunction z q.1.1 q.1.2.1 q.1.2.2.1 r a q.2.1 *
      normalizedGreen z q.1.1 r a q.1.2.2.2.1 q.1.2.2.2.2 q.2.2
  -- The first leg keeps a positive gap while the second normalized leg collapses.
  have hg : Continuous (fun q : P × ℝ =>
      greenFunction z q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 r q.2 q.1.2.1) := by
    exact (continuous_greenFunction_strict_parameters z).comp
      (show Continuous (fun q : P × ℝ =>
        (⟨(q.1.1.1, q.1.1.2.1, q.1.1.2.2.1, r, q.2), q.1.2.1⟩ :
          {v : ℝ × ℝ × ℝ × ℝ × ℝ // v.2.1 < v.2.2.2.1})) from
        Continuous.subtype_mk (by dsimp [P]; fun_prop) _)
  have hz : Continuous (fun q : P × ℝ =>
      normalizedGreen z q.1.1.1 r q.2 q.1.1.2.2.2.1 q.1.1.2.2.2.2 q.1.2.2) := by
    have hc : Continuous (fun q : P × ℝ =>
        ((⟨(r, q.2, q.1.1.2.2.2.1, q.1.1.2.2.2.2), q.1.2.2⟩ : ↥timeOrderedQuadruples), q.1.1.1)) :=
      (Continuous.subtype_mk (by dsimp [P]; fun_prop) _).prodMk (by dsimp [P]; fun_prop)
    exact z.continuous.comp hc
  have hF : Continuous (Function.uncurry F) := hg.mul hz
  have hp : Tendsto pn atTop (𝓝 p) :=
    tendsto_subtype_rng.mpr (hβ.prodMk_nhds
      (hs'.prodMk_nhds (hy.prodMk_nhds (ht.prodMk_nhds hx))))
  have hu := tendstoUniformly_compact_test F hF f hf pn p hp
  have htests (q : P) : Continuous (fun a => f a * F q a) ∧
      HasCompactSupport (fun a => f a * F q a) :=
    ⟨hf.1.mul (hF.comp (continuous_const.prodMk continuous_id)), hf.2.mul_right⟩
  -- The diagonal identity identifies the limiting weighted test.
  have hlimit : (fun a => f a * F p a) =
      (fun a => f a * greenFunction z β s y r a hs) := by
    funext a
    simp only [F, p, hdiag, mul_one]
  have hd0 : Tendsto (fun n => tn n - r) atTop (𝓝 0) := by
    simpa only [sub_self] using ht.sub_const r
  have hheat := tendsto_integral_heat_of_uniform_test (fun n => tn n - r) xn x
    (fun n a => f a * F (pn n) a) (fun a => f a * F p a)
    (fun n => sub_pos.mpr (htn n)) hd0 hx (fun n => htests (pn n)) (htests p) hu
  -- Heat symmetry puts the terminal displacement into the approximate-identity form.
  have heq (n : ℕ) :
      (fun a => f a * greenFunction z (βn n) (sn n) (yn n) r a (hsn n) *
        greenFunction z (βn n) r a (tn n) (xn n) (htn n)) =
      (fun a => f a * F (pn n) a * heat (tn n - r) (a - xn n)) := by
    funext a
    dsimp [F, pn, greenFunction]
    rw [heat_sub_comm (tn n - r) a (xn n)]
    ring
  refine ⟨fun n => (heq n).symm ▸ hheat.1 n, ?_⟩
  convert hheat.2 using 1
  · funext n
    exact congrArg (fun g : ℝ → ℝ => ∫ a, g a) (heq n)
  · exact congrArg (fun a : ℝ => 𝓝 a) (congrFun hlimit x).symm

end GreensCDRP

end
