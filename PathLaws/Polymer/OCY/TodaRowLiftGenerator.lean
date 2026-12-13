module

public import PathLaws.Polymer.OCY.TodaRowLiftDrift
public import PathLaws.Polymer.OCY.TodaRowLiftDiffusion

@[expose] public section

/-! # The finite-start Toda row-lift generator

O'Connell, Section 8: the triangular drift and affine shared-noise limits
combine for the same transition and full-driver restart witnesses.
The unit Brownian normalization gives diagonal coefficient one-half and
mixed coefficient one.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal ContDiff Topology

namespace PathLaws.Polymer.OCY

open RowLiftAux

/-- O'Connell, Section 8: the finite-start joint Toda transition has the
unit-noise generator on smooth compact tests, with its endpoint, density,
Chapman–Kolmogorov and full-driver restart certificates retained. -/
theorem exists_finite_start_toda_row_lift_generator (n : ℕ) :
    let U := TodaState (n + 1)
    let V := TodaState n
    let A := fun t : ℝ≥0 => C(Iic t, EuclideanSpace ℝ (Fin (n + 1)))
    let B := fun t : ℝ≥0 => C(Iic t, ℝ)
    let F := Classical.choose (exists_toda_row_lift_path n)
    ∃ ψ : V → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ y, whittaker_value n y (ψ y)) ∧
      ∀ W : ProbabilityMeasure C(ℝ≥0, ℝ),
        IsBrownianReal (fun u w => w u) W.toMeasure →
        let R := fun (t : ℝ≥0) (y : V) (v : InputPaths n) =>
          Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
            Real.exp ((y i.succ + v i.succ r.toNNReal) -
              (y i.castSucc + v i.castSucc r.toNNReal)))) *
            ψ (fun i => y i + v i t) / ψ y
        (∀ (y : V) (t : ℝ≥0),
          (∀ v : InputPaths n,
            Integrable (fun u : Iic t => ∑ i : Fin n,
              Real.exp ((y i.succ + v i.succ u.1) -
                (y i.castSucc + v i.castSucc u.1))) (occupationTimeMeasure t) ∧
            IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
              Real.exp ((y i.succ + v i.succ r.toNNReal) -
                (y i.castSucc + v i.castSucc r.toNNReal))) volume 0 (t : ℝ)) ∧
          (∀ v, 0 < R t y v) ∧ Integrable (R t y) (brownianInputLaw n W) ∧
          (∫ v, R t y v ∂brownianInputLaw n W) = 1) ∧
        ∃ K : ℝ≥0 → Kernel V V, is_conservative_transition_semigroup n K ∧
          (∀ t y, K t y = ((brownianInputLaw n W).withDensity
            (fun v => ENNReal.ofReal (R t y v))).map (fun v => fun i => y i + v i t)) ∧
          let Q := fun t y => (brownianInputLaw n W).withDensity
            (fun v => ENNReal.ofReal (R t y v))
          let S := fun (s t : ℝ≥0) (y : V) (v : InputPaths n) =>
            (⟨fun u => WithLp.toLp 2 (fun i => y i + v i (s + u.1)),
              (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
                (continuous_pi fun i => continuous_const.add
                  ((v i).continuous.comp (continuous_const.add continuous_subtype_val)))⟩ : A t)
          let e := fun (t : ℝ≥0) (p : A t) => fun i => p ⟨t, le_rfl⟩ i
          let μ := fun t => W.toMeasure.map (scalarArc 0 t)
          let M := fun (t : ℝ≥0) (z : U × V) => (Q t z.2).prod W.toMeasure
          let T := fun (t : ℝ≥0) (z : U × V) (input : InputPaths n × C(ℝ≥0, ℝ)) =>
            (F t z.1 (S 0 t z.2 input.1) (scalarArc 0 t input.2) ⟨t, le_rfl⟩,
              e t (S 0 t z.2 input.1))
          ∃ L : (t : ℝ≥0) → Kernel V (A t),
            (∀ t, IsMarkovKernel (L t)) ∧
            (∀ t y, L t y = (Q t y).map (S 0 t y)) ∧
            (∀ t y, (L t y).map (e t) = K t y) ∧
            ∃ P : ℝ≥0 → Kernel (U × V) (U × V),
              (∀ t, IsMarkovKernel (P t)) ∧ P 0 = Kernel.id ∧
              (∀ s q, P (s + q) = Kernel.comp (P q) (P s)) ∧
              (∀ t z, P t z = ((L t z.2).prod (μ t)).map
                (fun pw => (F t z.1 pw.1 pw.2 ⟨t, le_rfl⟩, e t pw.1))) ∧
              (∀ t z, (M t z).map (T t z) = P t z ∧ (P t z).map Prod.snd = K t z.2) ∧
              (∀ (s q : ℝ≥0) (z : U × V),
                let O := fun input : InputPaths n × C(ℝ≥0, ℝ) =>
                  (S 0 s z.2 input.1, scalarArc 0 s input.2)
                let I := fun input : InputPaths n × C(ℝ≥0, ℝ) =>
                  (S s q z.2 input.1, scalarArc s q input.2)
                let Z := fun o : A s × B s => (F s z.1 o.1 o.2 ⟨s, le_rfl⟩, e s o.1)
                ∃ D : Kernel (A s × B s) (A q × B q), IsMarkovKernel D ∧
                  (∀ o, D o = (L q (e s o.1)).prod (μ q)) ∧
                  (M (s + q) z).map (fun input => (O input, I input)) = ((M s z).map O) ⊗ₘ D ∧
                  (M (s + q) z).map O = (M s z).map O ∧
                  (∀ input : InputPaths n × C(ℝ≥0, ℝ),
                    (F (s + q) z.1 (S 0 (s + q) z.2 input.1) (scalarArc 0 (s + q) input.2)
                      ⟨s, (show s ≤ s + q from le_self_add)⟩,
                    fun i => S 0 (s + q) z.2 input.1
                      ⟨s, (show s ≤ s + q from le_self_add)⟩ i) = Z (O input)) ∧
                  ∃ hZ : Measurable Z,
                    (M (s + q) z).map (fun input => (O input, T (s + q) z input)) =
                      ((M s z).map O) ⊗ₘ ((P q).comap Z hZ)) ∧
              let b := fun (z : U × V) (i : Fin (n + 1)) =>
                Real.exp (z.1 i.succ - z.2 i)
              let d : U × V → U := fun z => (Fin.snoc (b z) 0 : U) - Fin.cons 0 (b z)
              let H := fun (t : ℝ≥0) (z : U × V) (a : InputPaths n × C(ℝ≥0, ℝ)) =>
                (z.1 + (Fin.snoc (fun i => a.1 i t) (a.2 t) : U),
                  ((fun i => z.2 i + a.1 i t) : V))
              let X := fun j : Fin (n + 2) => ((Pi.single j 1 : U), (0 : V))
              let Y := fun i : Fin (n + 1) => ((0 : U), (Pi.single i 1 : V))
              let γ := fun (y : V) (i : Fin (n + 1)) =>
                fderiv ℝ ψ y (Pi.single i 1) / ψ y
              ∀ (z : U × V) (f : U × V → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
                (∀ t, Integrable f (P t z) ∧ Integrable (fun a => f (H t z a)) (M t z)) ∧
                Tendsto (fun t : ℝ => ((∫ p, f p ∂P t.toNNReal z) - f z) / t)
                  (𝓝[>] (0 : ℝ))
                  (𝓝 ((1 / 2 : ℝ) * ((∑ j : Fin (n + 2),
                    fderiv ℝ (fun p => fderiv ℝ f p (X j)) z (X j)) +
                    ∑ i : Fin (n + 1), fderiv ℝ (fun p => fderiv ℝ f p (Y i)) z (Y i)) +
                    (∑ i : Fin (n + 1),
                      fderiv ℝ (fun p => fderiv ℝ f p (X i.castSucc)) z (Y i)) +
                    (∑ j : Fin (n + 2), d z j * fderiv ℝ f z (X j)) +
                    ∑ i : Fin (n + 1), γ z.2 i *
                      (fderiv ℝ f z (Y i) + fderiv ℝ f z (X i.castSucc)))) := by
  classical
  intro U V A B F
  -- Retain every witness and certificate from the drift construction.
  obtain ⟨ψ, hs, hψ, htrans⟩ := exists_finite_start_toda_row_lift_drift_restart n
  refine ⟨ψ, hs, hψ, ?_⟩
  intro W hW R
  obtain ⟨hcert, K, hsem, hK, hrest⟩ := htrans W hW
  refine ⟨hcert, K, hsem, hK, ?_⟩
  intro Q S e μ M T
  obtain ⟨L, hL, hLS, hLe, P, hP, hP₀, hPcomp, hPf, hterm, hpast, hdrift⟩ := hrest
  refine ⟨L, hL, hLS, hLe, P, hP, hP₀, hPcomp, hPf, hterm, hpast, ?_⟩
  intro b d H X Y γ z f hf hfc
  obtain ⟨hi, hd⟩ := hdrift z f hf hfc
  -- The affine limit uses exactly the same ψ, W and literal R, Q, M, H.
  obtain ⟨_, ha⟩ := toda_row_lift_diffusion_generator n ψ hψ W hW z f hf hfc
  refine ⟨hi, ?_⟩
  have htotal := hd.add ha
  -- Put the triangular drift between the mixed and Whittaker terms.
  have hvalue : (∑ j : Fin (n + 2), d z j * fderiv ℝ f z (X j)) +
      ((1 / 2 : ℝ) * ((∑ j : Fin (n + 2),
        fderiv ℝ (fun p => fderiv ℝ f p (X j)) z (X j)) +
        ∑ i : Fin (n + 1), fderiv ℝ (fun p => fderiv ℝ f p (Y i)) z (Y i)) +
        (∑ i : Fin (n + 1),
          fderiv ℝ (fun p => fderiv ℝ f p (X i.castSucc)) z (Y i)) +
        ∑ i : Fin (n + 1), γ z.2 i *
          (fderiv ℝ f z (Y i) + fderiv ℝ f z (X i.castSucc))) =
      (1 / 2 : ℝ) * ((∑ j : Fin (n + 2),
        fderiv ℝ (fun p => fderiv ℝ f p (X j)) z (X j)) +
        ∑ i : Fin (n + 1), fderiv ℝ (fun p => fderiv ℝ f p (Y i)) z (Y i)) +
        (∑ i : Fin (n + 1),
          fderiv ℝ (fun p => fderiv ℝ f p (X i.castSucc)) z (Y i)) +
        (∑ j : Fin (n + 2), d z j * fderiv ℝ f z (X j)) +
        ∑ i : Fin (n + 1), γ z.2 i *
          (fderiv ℝ f z (Y i) + fderiv ℝ f z (X i.castSucc)) := by ring
  rw [hvalue] at htotal
  apply htotal.congr'
  -- For positive time the intermediate affine expectation cancels.
  filter_upwards [self_mem_nhdsWithin] with t ht
  change ((∫ p, f p ∂P t.toNNReal z) -
      (∫ a, f (H t.toNNReal z a) ∂M t.toNNReal z)) / t +
    ((∫ a, f (H t.toNNReal z a) ∂M t.toNNReal z) - f z) / t = _
  field_simp [ne_of_gt ht]
  ring

end PathLaws.Polymer.OCY
