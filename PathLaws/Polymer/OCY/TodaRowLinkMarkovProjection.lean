module

public import Mathlib.Probability.Kernel.Composition.Comp

@[expose] public section

/-! # Row-link projection: fiber calculation

The finite-history Markov calculation used in O'Connell, Proposition 8.1,
assuming an exact kernel intertwining. The next-step cylinder identity follows
from this calculation.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace PathLaws.Polymer.OCY

variable {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]

/-- The fiber property in `exists_whittaker_row_link_generator_intertwining`
fixes every measurable observable under the link. -/
theorem row_link_observable_ae (Λ : Kernel U (U × V))
    (hΛ : ∀ x, (Λ x).map Prod.fst = Measure.dirac x)
    (x : U) (f : U → ℝ≥0∞) (hf : Measurable f) :
    ∀ᵐ z ∂Λ x, f z.1 = f x := by
  -- Transfer the Dirac law through the first-coordinate map.
  apply ae_of_ae_map (p := fun y => f y = f x) measurable_fst.aemeasurable
  rw [hΛ x]
  exact ae_eq_dirac' hf

/-- The fiber property and an exact kernel intertwining give the first
joint-observable step, in the composition order of
`exists_toda_row_link_two_c12_moving_forward_identities`. -/
theorem row_link_one_step (Λ : Kernel U (U × V))
    (P : Kernel (U × V) (U × V)) (K : Kernel U U)
    (hΛ : ∀ x, (Λ x).map Prod.fst = Measure.dirac x)
    (hinter : Kernel.comp P Λ = Kernel.comp Λ K)
    (x : U) (f : U → ℝ≥0∞) (g : U × V → ℝ≥0∞)
    (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ z, f z.1 * (∫⁻ w, g w ∂P z) ∂Λ x) =
      f x * ∫⁻ y, ∫⁻ w, g w ∂Λ y ∂K x := by
  -- Concentration fixes the present observable throughout the link fiber.
  calc
    _ = ∫⁻ z, f x * (∫⁻ w, g w ∂P z) ∂Λ x := by
      apply lintegral_congr_ae
      filter_upwards [row_link_observable_ae Λ hΛ x f hf] with z hz
      rw [hz]
    _ = f x * ∫⁻ z, ∫⁻ w, g w ∂P z ∂Λ x :=
      lintegral_const_mul _ ((hg.lintegral_kernel (κ := P)))
    _ = f x * ∫⁻ w, g w ∂(Kernel.comp P Λ) x := by
      rw [Kernel.lintegral_comp P Λ x hg]
    -- Exchange the kernel compositions using the exact intertwining premise.
    _ = f x * ∫⁻ y, ∫⁻ w, g w ∂Λ y ∂K x := by
      rw [hinter, Kernel.lintegral_comp Λ K x hg]


/-- The iterated hidden-state kernel integral, retaining every observable factor. -/
noncomputable def rowLinkHiddenTower (P : ℝ≥0 → Kernel (U × V) (U × V))
    (g : U × V → ℝ≥0∞) : List (ℝ≥0 × (U → ℝ≥0∞)) → U × V → ℝ≥0∞
  | [], z => g z
  | (t, f) :: rest, z => f z.1 * ∫⁻ w, rowLinkHiddenTower P g rest w ∂P t z

/-- The corresponding iterated observable-state kernel integral. -/
noncomputable def rowLinkObservableTower (K : ℝ≥0 → Kernel U U)
    (g : U → ℝ≥0∞) : List (ℝ≥0 × (U → ℝ≥0∞)) → U → ℝ≥0∞
  | [], x => g x
  | (t, f) :: rest, x => f x * ∫⁻ y, rowLinkObservableTower K g rest y ∂K t x

private theorem measurable_hidden_tower (P : ℝ≥0 → Kernel (U × V) (U × V))
    (g : U × V → ℝ≥0∞) (hg : Measurable g)
    (l : List (ℝ≥0 × (U → ℝ≥0∞))) (hl : ∀ p ∈ l, Measurable p.2) :
    Measurable (rowLinkHiddenTower P g l) := by
  induction l with
  | nil => exact hg
  | cons p rest ih =>
    -- The tail stays measurable after kernel integration; multiply by the
    -- measurable present observable to obtain the next tower.
    have hf : Measurable p.2 := hl p (by simp)
    have hr : ∀ q ∈ rest, Measurable q.2 := fun q hq => hl q (by simp [hq])
    exact (hf.comp measurable_fst).mul ((ih hr).lintegral_kernel (κ := P p.1))

/-- The finite-history calculation used in O'Connell, Proposition 8.1: assuming
the exact intertwining, all finite products of observable factors retain the
final link law. The composition order is that of
`exists_toda_row_link_two_c12_moving_forward_identities`. The next-step cylinder
identity is a consequence. -/
theorem row_link_finite_tower (Λ : Kernel U (U × V))
    (P : ℝ≥0 → Kernel (U × V) (U × V)) (K : ℝ≥0 → Kernel U U)
    (hΛ : ∀ x, (Λ x).map Prod.fst = Measure.dirac x)
    (hinter : ∀ t, Kernel.comp (P t) Λ = Kernel.comp Λ (K t))
    (g : U × V → ℝ≥0∞) (hg : Measurable g)
    (l : List (ℝ≥0 × (U → ℝ≥0∞))) (hl : ∀ p ∈ l, Measurable p.2)
    (x : U) :
    (∫⁻ z, rowLinkHiddenTower P g l z ∂Λ x) =
      rowLinkObservableTower K (fun y => ∫⁻ z, g z ∂Λ y) l x := by
  induction l generalizing x with
  | nil => rfl
  | cons p rest ih =>
    have hf : Measurable p.2 := hl p (by simp)
    have hr : ∀ q ∈ rest, Measurable q.2 := fun q hq => hl q (by simp [hq])
    -- Apply the fiber and intertwining calculation at the present step.
    change (∫⁻ z, p.2 z.1 * (∫⁻ w, rowLinkHiddenTower P g rest w ∂P p.1 z)
      ∂Λ x) = _
    rw [row_link_one_step Λ (P p.1) (K p.1) hΛ (hinter p.1) x p.2
      (rowLinkHiddenTower P g rest) hf (measurable_hidden_tower P g hg rest hr)]
    -- Retain the earlier factors while replacing the remaining link integral.
    change _ = p.2 x * ∫⁻ y, rowLinkObservableTower K
      (fun y => ∫⁻ z, g z ∂Λ y) rest y ∂K p.1 x
    congr 1
    apply lintegral_congr
    intro y
    exact ih hr y


/-- The finite-cylinder next-step consequence for O'Connell, Proposition 8.1, with the
present observable factor and the explicit next observable kernel. -/
theorem row_link_next_step (Λ : Kernel U (U × V)) [IsMarkovKernel Λ]
    (P : ℝ≥0 → Kernel (U × V) (U × V)) (K : ℝ≥0 → Kernel U U)
    (hΛ : ∀ x, (Λ x).map Prod.fst = Measure.dirac x)
    (hinter : ∀ t, Kernel.comp (P t) Λ = Kernel.comp Λ (K t))
    (l : List (ℝ≥0 × (U → ℝ≥0∞))) (hl : ∀ p ∈ l, Measurable p.2)
    (t : ℝ≥0) (f h : U → ℝ≥0∞) (hf : Measurable f) (hh : Measurable h)
    (x : U) :
    (∫⁻ z, rowLinkHiddenTower P
      (fun z => f z.1 * ∫⁻ w, h w.1 ∂P t z) l z ∂Λ x) =
      rowLinkObservableTower K (fun y => f y * ∫⁻ v, h v ∂K t y) l x := by
  -- Transfer all preceding factors and retain the last hidden coordinate.
  have hg : Measurable (fun z : U × V => f z.1 * ∫⁻ w, h w.1 ∂P t z) :=
    (hf.comp measurable_fst).mul ((hh.comp measurable_fst).lintegral_kernel (κ := P t))
  rw [row_link_finite_tower Λ P K hΛ hinter _ hg l hl x]
  -- The one-step intertwining and fiber law identify the terminal factor.
  congr 1
  funext y
  rw [row_link_one_step Λ (P t) (K t) hΛ (hinter t) y f
    (fun w => h w.1) hf (hh.comp measurable_fst)]
  congr 1
  apply lintegral_congr
  intro v
  have ha := row_link_observable_ae Λ hΛ v h hh
  calc
    (∫⁻ w, h w.1 ∂Λ v) = ∫⁻ _, h v ∂Λ v := lintegral_congr_ae ha
    _ = h v := by simp


/-- The finite observable histories agree, as cylinder integrals, with the
`K` history started at the same point (O'Connell, Proposition 8.1). -/
theorem row_link_observed_tower (Λ : Kernel U (U × V)) [IsMarkovKernel Λ]
    (P : ℝ≥0 → Kernel (U × V) (U × V)) (K : ℝ≥0 → Kernel U U)
    (hΛ : ∀ x, (Λ x).map Prod.fst = Measure.dirac x)
    (hinter : ∀ t, Kernel.comp (P t) Λ = Kernel.comp Λ (K t))
    (l : List (ℝ≥0 × (U → ℝ≥0∞))) (hl : ∀ p ∈ l, Measurable p.2)
    (h : U → ℝ≥0∞) (hh : Measurable h) (x : U) :
    (∫⁻ z, rowLinkHiddenTower P (fun w => h w.1) l z ∂Λ x) =
      rowLinkObservableTower K h l x := by
  -- Integrate the final observable against the fiber law.
  rw [row_link_finite_tower Λ P K hΛ hinter (fun w : U × V => h w.1) (hh.comp measurable_fst) l hl x]
  congr 1
  funext y
  calc
    (∫⁻ z, h z.1 ∂Λ y) = ∫⁻ _, h y ∂Λ y :=
      lintegral_congr_ae (row_link_observable_ae Λ hΛ y h hh)
    _ = h y := by simp

end PathLaws.Polymer.OCY
