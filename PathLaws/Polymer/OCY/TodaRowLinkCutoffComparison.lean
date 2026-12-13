module

public import PathLaws.Polymer.OCY.TodaBackwardCutoffComparison

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ContDiff

namespace PathLaws.Polymer.OCY

open Classical in
/-- The actual joint and upper row-link curves of
`exists_toda_row_link_two_moving_forward_identities` satisfy the explicit
endpoint residual estimate and the conditional backward-cutoff comparison. -/
theorem exists_toda_row_link_cutoff_comparison (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure) :
    let ψL := Classical.choose (exists_finite_start_toda_row_lift_stopped_mesh n)
    let P := Classical.choose (exists_finite_start_toda_row_lift_joint_dynkin n W hW)
    let U := TodaState (n+1)
    let V := TodaState n
    let X := fun j : Fin (n+2) => ((Pi.single j 1 : U), (0 : V))
    let Y := fun i : Fin (n+1) => ((0 : U), (Pi.single i 1 : V))
    let b := fun (p : U × V) (i : Fin (n+1)) => Real.exp (p.1 i.succ - p.2 i)
    let d : U × V → U := fun p => (Fin.snoc (b p) 0 : U) - Fin.cons 0 (b p)
    let γ := fun (y : V) (i : Fin (n+1)) => fderiv ℝ ψL y (Pi.single i 1) / ψL y
    let G := fun (f : U × V → ℝ) (p : U × V) =>
      (1/2 : ℝ) * ((∑ j, fderiv ℝ (fun q => fderiv ℝ f q (X j)) p (X j)) +
        ∑ i, fderiv ℝ (fun q => fderiv ℝ f q (Y i)) p (Y i)) +
      (∑ i, fderiv ℝ (fun q => fderiv ℝ f q (X i.castSucc)) p (Y i)) +
      (∑ j, d p j * fderiv ℝ f p (X j)) +
      ∑ i, γ p.2 i * (fderiv ℝ f p (Y i) + fderiv ℝ f p (X i.castSucc))
    ∃ ψU : U → ℝ, ContDiff ℝ ∞ ψU ∧ (∀ x, whittaker_value (n+1) x (ψU x)) ∧
      ∃ K : ℝ≥0 → Kernel U U, is_conservative_transition_semigroup (n+1) K ∧
      (∀ (t : ℝ≥0) (x : U), K t x =
        Measure.map (fun w : InputPaths (n+1) => fun i => x i + w i t)
          ((brownianInputLaw (n+1) W).withDensity (fun w => ENNReal.ofReal
            (Real.exp (-(∫ s : ℝ in 0..(t : ℝ), ∑ i : Fin (n+1),
              Real.exp ((x i.succ + w i.succ s.toNNReal) -
                (x i.castSucc + w i.castSucc s.toNNReal)))) *
              ψU (fun i => x i + w i t) / ψU x)))) ∧
      ∃ Λ : Kernel U (U × V), IsMarkovKernel Λ ∧
      (∀ x, Λ x = ((volume : Measure V).withDensity (fun y => ENNReal.ofReal
        (Real.exp (-∑ i : Fin (n+1),
          (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i))) * ψL y / ψU x))).map
            (fun y => (x,y))) ∧
      ∀ (T : ℝ≥0) (x : U),
        let μ := fun t => (Kernel.comp (P t) Λ) x
        let ν := fun t => (Kernel.comp Λ (K t)) x
        (∀ (H : ℝ × (U × V) → ℝ), ContDiff ℝ ∞ H →
          ∀ (B : Set (U × V)), IsCompact B → (∀ t z, z ∉ B → H (t,z) = 0) →
          let r := fun (t : ℝ) z => fderiv ℝ H (t,z) (1,0) + G (fun p => H (t,p)) z
          Integrable (fun z => H (T,z)) (μ T) ∧ Integrable (fun z => H (T,z)) (ν T) ∧
          Integrable (fun z => H (0,z)) (μ 0) ∧ Integrable (fun z => H (0,z)) (ν 0) ∧
          (∀ t ∈ Icc (0 : ℝ) T, Integrable (r t) (μ t.toNNReal) ∧
            Integrable (r t) (ν t.toNNReal) ∧ Integrable (fun z => |r t z|) (μ t.toNNReal) ∧
            Integrable (fun z => |r t z|) (ν t.toNNReal)) ∧
          IntervalIntegrable (fun t => ∫ z, |r t z| ∂μ t.toNNReal) volume 0 T ∧
          IntervalIntegrable (fun t => ∫ z, |r t z| ∂ν t.toNNReal) volume 0 T ∧
          abs ((∫ z, H (T,z) ∂μ T) - ∫ z, H (T,z) ∂ν T) ≤
            (∫ t in (0 : ℝ)..T, ∫ z, |r t z| ∂μ t.toNNReal) +
            ∫ t in (0 : ℝ)..T, ∫ z, |r t z| ∂ν t.toNNReal) ∧
        ((∀ f : U × V → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
          ∃ (χ : ℕ → U × V → ℝ) (u : ℕ → ℝ × (U × V) → ℝ)
            (B : ℕ → Set (U × V)),
            (∀ k, ContDiff ℝ ∞ (χ k) ∧ ContDiff ℝ ∞ (u k) ∧ IsCompact (B k) ∧
              (∀ z, z ∉ B k → χ k z = 0) ∧ ∀ z, χ k z * u k (T,z) = f z) ∧
            Filter.Tendsto (fun k : ℕ =>
              let H := fun p : ℝ × (U × V) => χ k p.2 * u k p
              let r := fun (t : ℝ) z => fderiv ℝ H (t,z) (1,0) + G (fun p => H (t,p)) z
              (∫ t in (0 : ℝ)..T, ∫ z, |r t z| ∂μ t.toNNReal) +
              ∫ t in (0 : ℝ)..T, ∫ z, |r t z| ∂ν t.toNNReal) Filter.atTop (nhds 0)) →
          μ T = ν T) := by
  classical
  intro ψL P U V X Y b d γ G
  -- Select all witnesses from the same accepted moving-forward theorem.
  obtain ⟨ψU, hs, hψU, hψL, hval, K, hsem, hK, Λ, hΛ, hfiber, _, _,
    hP, _, _, _, hzero, hfirst, hsecond, _⟩ :=
      exists_toda_row_link_two_moving_forward_identities n W hW
  refine ⟨ψU, hs, hψU, K, hsem, hK, Λ, hΛ, hfiber, ?_⟩
  intro T x μ ν
  let := hΛ
  -- Both actual curves are probability measures and start from the same link.
  have hpμ (t : ℝ≥0) : IsProbabilityMeasure (μ t) := by
    let := hP t
    infer_instance
  have hpν (t : ℝ≥0) : IsProbabilityMeasure (ν t) := by
    let := hsem.1 t
    infer_instance
  have hinit : μ 0 = ν 0 := (hzero x).1.trans (hzero x).2.symm
  -- Retain the accepted static forward identities for these same witnesses.
  have hstatic : ∀ ρ : ℝ≥0 → Measure (U × V), (ρ = μ ∨ ρ = ν) →
      ∀ f : U × V → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → ∀ q ≤ T,
      Integrable f (ρ q) ∧ Integrable f (ρ 0) ∧
      (∀ u : Iic q, Integrable (G f) (ρ u.1)) ∧
      Integrable (fun u : Iic q => ∫ z, G f z ∂ρ u.1) (occupationTimeMeasure q) ∧
      (∫ z, f z ∂ρ q) - (∫ z, f z ∂ρ 0) =
        ∫ u : Iic q, ∫ z, G f z ∂ρ u.1 ∂occupationTimeMeasure q := by
    intro ρ hρ f hf hfc q _
    rcases hρ with rfl | rfl
    · have hm : μ 0 = Λ x := (hzero x).1
      rw [hm]
      exact hfirst f hf hfc q x
    · have hn : ν 0 = Λ x := (hzero x).2
      rw [hn]
      exact hsecond f hf hfc q x
  constructor
  · intro H hH B hB hz
    have he := toda_row_link_moving_endpoint_bound n ψL hψL (fun y => (hval y).2.1)
      μ ν hpμ hpν hinit T H hH B hB hz hstatic
    have hμ0 := toda_row_link_moving_forward_adapter n ψL hψL (fun y => (hval y).2.1)
      μ hpμ T H hH B hB hz (hstatic μ (Or.inl rfl))
    have hν0 := toda_row_link_moving_forward_adapter n ψL hψL (fun y => (hval y).2.1)
      ν hpν T H hH B hB hz (hstatic ν (Or.inr rfl))
    exact ⟨he.1, he.2.1, hμ0.2.1, hν0.2.1, he.2.2⟩
  · exact toda_row_link_cutoff_comparison n ψL hψL (fun y => (hval y).2.1)
      μ ν hpμ hpν hinit T hstatic

end PathLaws.Polymer.OCY
