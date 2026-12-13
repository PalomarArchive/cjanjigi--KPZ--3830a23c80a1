module

public import PathLaws.Polymer.SemiDiscrete.BoundaryAux

@[expose] public section

/-! # Composition and left-tail domain of semi-discrete kernels

Source: H `Zcomp` and `Zf`. Composition follows induction over levels,
first-coordinate simplex splitting, and triangular Fubini interchange.
The boundary-domain estimate is proved in the auxiliary module.
-/

open MeasureTheory Set Filter Topology

namespace PathLaws.Polymer.SemiDiscrete

/-- H `OCYpart`: continuity of the kernel evaluated at ordered endpoints obtained
by taking the minimum of the two horizontal coordinates. -/
theorem continuous_zSd_min (B : Environment) (β : InverseTemperature)
    (mn : LevelInterval) :
    Continuous (fun p : ℝ × ℝ =>
      (zSd B β mn ⟨(min p.1 p.2, p.2), min_le_right _ _⟩).1) := by
  exact (continuous_zSd_provider mn).comp
    (continuous_const.prodMk (continuous_const.prodMk
      (((continuous_fst.min continuous_snd).prodMk continuous_snd).subtype_mk _)))

/-- H `Zcomp`: first-coordinate splitting with ordinary restricted Lebesgue
integrals. Minima keep the displayed kernels on their ordered-endpoint domain. -/
theorem zSd_first_set (B : Environment) (β : InverseTemperature) (m n : ℤ)
    (hmn : m < n) (x y : ℝ) (hxy : x ≤ y) :
    IntegrableOn (fun w : ℝ => Real.exp (β.1 * (B m w - B m x)) *
      (zSd B β ⟨(m + 1, n), by omega⟩ ⟨(min w y, y), min_le_right _ _⟩).1)
      (Set.Icc x y) volume ∧
    (zSd B β ⟨(m, n), hmn.le⟩ ⟨(x, y), hxy⟩).1 =
      ∫ w in Set.Icc x y, Real.exp (β.1 * (B m w - B m x)) *
        (zSd B β ⟨(m + 1, n), by omega⟩ ⟨(min w y, y), min_le_right _ _⟩).1 := by
  let G := fun w : ℝ => Real.exp (β.1 * (B m w - B m x)) *
    (zSd B β ⟨(m + 1, n), by omega⟩ ⟨(min w y, y), min_le_right _ _⟩).1
  have hG : Continuous G :=
    (Real.continuous_exp.comp (continuous_const.mul ((B m).continuous.sub continuous_const))).mul
      ((continuous_zSd_min B β ⟨(m + 1, n), by omega⟩).comp
        (continuous_id.prodMk continuous_const))
  refine ⟨hG.continuousOn.integrableOn_compact isCompact_Icc, ?_⟩
  calc
    _ = ∫ w : Set.Icc x y, Real.exp (β.1 * (B m w.1 - B m x)) *
        (zSd B β ⟨(m + 1, n), by omega⟩ ⟨(w.1, y), w.2.2⟩).1
        ∂(volume.comap (Subtype.val : Set.Icc x y → ℝ)) :=
      (zSd_first B β m n hmn x y hxy).2
    _ = ∫ w : Set.Icc x y, G w
        ∂(volume.comap (Subtype.val : Set.Icc x y → ℝ)) := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro w
      have he : (⟨(min w.1 y, y), min_le_right _ _⟩ : OrderedEndpoints) =
          ⟨(w.1, y), w.2.2⟩ := Subtype.ext (Prod.ext (min_eq_left w.2.2) rfl)
      exact congrArg (fun xy : OrderedEndpoints =>
        Real.exp (β.1 * (B m w.1 - B m x)) *
          (zSd B β ⟨(m + 1, n), by omega⟩ xy).1) he.symm
    _ = _ := integral_subtype_comap measurableSet_Icc G

/-- H `Zcomp`: inclusive-level composition on a closed horizontal interval,
including coincident endpoints, written as a restricted Lebesgue integral. -/
theorem zSd_comp_set (B : Environment) (β : InverseTemperature) (m r n : ℤ)
    (hmr : m < r) (hrn : r ≤ n) (x y : ℝ) (hxy : x ≤ y) :
    IntegrableOn (fun w : ℝ =>
      (zSd B β ⟨(r, n), hrn⟩ ⟨(min w y, y), min_le_right _ _⟩).1 *
        (zSd B β ⟨(m, r - 1), by omega⟩ ⟨(min x w, w), min_le_right _ _⟩).1)
      (Set.Icc x y) volume ∧
    (zSd B β ⟨(m, n), hmr.le.trans hrn⟩ ⟨(x, y), hxy⟩).1 =
      ∫ w in Set.Icc x y,
        (zSd B β ⟨(r, n), hrn⟩ ⟨(min w y, y), min_le_right _ _⟩).1 *
          (zSd B β ⟨(m, r - 1), by omega⟩ ⟨(min x w, w), min_le_right _ _⟩).1 := by
  let K := fun (mn : LevelInterval) (a b : ℝ) =>
    (zSd B β mn ⟨(min a b, b), min_le_right _ _⟩).1
  have hK (mn : LevelInterval) : Continuous (fun p : ℝ × ℝ => K mn p.1 p.2) :=
    continuous_zSd_min B β mn
  have hK_eq (mn : LevelInterval) (a b : ℝ) (hab : a ≤ b) :
      K mn a b = (zSd B β mn ⟨(a, b), hab⟩).1 := by
    have he : (⟨(min a b, b), min_le_right _ _⟩ : OrderedEndpoints) =
        ⟨(a, b), hab⟩ := Subtype.ext (Prod.ext (min_eq_left hab) rfl)
    exact congrArg (fun xy : OrderedEndpoints => (zSd B β mn xy).1) he
  -- Every composition integrand is continuous on its compact interval.
  have hcont (m : ℤ) (hmr : m < r) (x y : ℝ) :
      Continuous (fun w => K ⟨(r, n), hrn⟩ w y * K ⟨(m, r - 1), by omega⟩ x w) :=
    ((hK _).comp (continuous_id.prodMk continuous_const)).mul
      ((hK _).comp (continuous_const.prodMk continuous_id))
  refine ⟨(hcont m hmr x y).continuousOn.integrableOn_compact isCompact_Icc, ?_⟩
  -- Induct over the number of levels strictly between the start and the split.
  have hind : ∀ k : ℕ, ∀ (m : ℤ) (hmr : m < r), (r - m - 1).toNat = k →
      ∀ (x y : ℝ) (hxy : x ≤ y),
      (zSd B β ⟨(m, n), hmr.le.trans hrn⟩ ⟨(x, y), hxy⟩).1 =
        ∫ w in Set.Icc x y, K ⟨(r, n), hrn⟩ w y * K ⟨(m, r - 1), by omega⟩ x w := by
    intro k
    induction k with
    | zero =>
      intro m hmr hk x y hxy
      have hr : r = m + 1 := by omega
      have hl : (⟨(m, r - 1), by omega⟩ : LevelInterval) = ⟨(m, m), le_rfl⟩ :=
        Subtype.ext (Prod.ext rfl (show r - 1 = m by omega))
      -- At the first level the lower kernel is one exponential increment.
      calc
        _ = ∫ w in Set.Icc x y, Real.exp (β.1 * (B m w - B m x)) *
            K ⟨(m + 1, n), by omega⟩ w y := (zSd_first_set B β m n (by omega) x y hxy).2
        _ = _ := by
          apply setIntegral_congr_fun measurableSet_Icc
          intro w hw
          simp only []
          rw [hl, hK_eq _ x w hw.1, zSd_same_level_provider]
          have hrlevel : (⟨(r, n), hrn⟩ : LevelInterval) = ⟨(m + 1, n), by omega⟩ :=
            Subtype.ext (Prod.ext hr rfl)
          rw [hrlevel]
          exact mul_comm _ _
    | succ k ih =>
      intro m hmr hk x y hxy
      have hmr' : m + 1 < r := by omega
      have hk' : (r - (m + 1) - 1).toNat = k := by omega
      let E := fun u : ℝ => Real.exp (β.1 * (B m u - B m x))
      let F := fun p : ℝ × ℝ => E p.1 * K ⟨(r, n), hrn⟩ p.2 y *
        K ⟨(m + 1, r - 1), by omega⟩ p.1 p.2
      have hE : Continuous E :=
        Real.continuous_exp.comp (continuous_const.mul ((B m).continuous.sub continuous_const))
      have hF : Continuous F := ((hE.comp continuous_fst).mul
        ((hK _).comp (continuous_snd.prodMk continuous_const))).mul (hK _)
      have hswap := integral_triangle_swap F hF x y
      -- Split off the first coordinate and apply the induction hypothesis.
      have hrec (u : ℝ) (huy : u ≤ y) : K ⟨(m + 1, n), by omega⟩ u y =
          ∫ w in Set.Icc u y, K ⟨(r, n), hrn⟩ w y *
            K ⟨(m + 1, r - 1), by omega⟩ u w := by
        rw [hK_eq _ u y huy]
        exact ih (m + 1) hmr' hk' u y huy
      calc
        _ = ∫ u in Set.Icc x y, E u * K ⟨(m + 1, n), by omega⟩ u y :=
          (zSd_first_set B β m n (by omega) x y hxy).2
        _ = ∫ u in Set.Icc x y, ∫ w in Set.Icc u y, F (u, w) := by
          apply setIntegral_congr_fun measurableSet_Icc
          intro u hu
          simp only []
          rw [hrec u hu.2, ← integral_const_mul]
          apply setIntegral_congr_fun measurableSet_Icc
          intro w _
          dsimp only [F]
          ring
        _ = ∫ w in Set.Icc x y, ∫ u in Set.Icc x w, F (u, w) := hswap.2.2.2.2
        _ = _ := by
          apply setIntegral_congr_fun measurableSet_Icc
          intro w hw
          -- The inner integral recombines the lower levels by the first-step identity.
          have hfirst := (zSd_first_set B β m (r - 1) (by omega) x w hw.1).2
          have hinner : (∫ u in Set.Icc x w, F (u, w)) =
              K ⟨(r, n), hrn⟩ w y *
                (∫ u in Set.Icc x w, E u * K ⟨(m + 1, r - 1), by omega⟩ u w) := by
            rw [← integral_const_mul]
            apply setIntegral_congr_fun measurableSet_Icc
            intro u _
            dsimp only [F]
            ring
          simp only []
          rw [hinner, ← hfirst, hK_eq _ x w hw.1]
  exact hind (r - m - 1).toNat m hmr rfl x y hxy

/-- H `Zcomp`: split at `r` into levels `m,...,r-1` and `r,...,n`.
The integration variable belongs to `[x,y]`, with its restricted Lebesgue measure. -/
theorem zSd_comp_provider (B : Environment) (β : InverseTemperature) (m r n : ℤ)
    (hmr : m < r) (hrn : r ≤ n) (x y : ℝ) (hxy : x < y) :
    Integrable (fun w : Set.Icc x y =>
      (zSd B β ⟨(r, n), hrn⟩ ⟨(w.1, y), w.2.2⟩).1 *
        (zSd B β ⟨(m, r - 1), by omega⟩ ⟨(x, w.1), w.2.1⟩).1)
      (volume.comap (Subtype.val : Set.Icc x y → ℝ)) ∧
    (zSd B β ⟨(m, n), hmr.le.trans hrn⟩ ⟨(x, y), hxy.le⟩).1 =
      ∫ w : Set.Icc x y,
        (zSd B β ⟨(r, n), hrn⟩ ⟨(w.1, y), w.2.2⟩).1 *
          (zSd B β ⟨(m, r - 1), by omega⟩ ⟨(x, w.1), w.2.1⟩).1
        ∂(volume.comap (Subtype.val : Set.Icc x y → ℝ)) := by
  let G := fun w : ℝ =>
    (zSd B β ⟨(r, n), hrn⟩ ⟨(min w y, y), min_le_right _ _⟩).1 *
      (zSd B β ⟨(m, r - 1), by omega⟩ ⟨(min x w, w), min_le_right _ _⟩).1
  have hG : (fun w : Set.Icc x y =>
      (zSd B β ⟨(r, n), hrn⟩ ⟨(w.1, y), w.2.2⟩).1 *
        (zSd B β ⟨(m, r - 1), by omega⟩ ⟨(x, w.1), w.2.1⟩).1) =
      G ∘ Subtype.val := by
    funext w
    have he1 : (⟨(min w.1 y, y), min_le_right _ _⟩ : OrderedEndpoints) =
        ⟨(w.1, y), w.2.2⟩ := Subtype.ext (Prod.ext (min_eq_left w.2.2) rfl)
    have he2 : (⟨(min x w.1, w.1), min_le_right _ _⟩ : OrderedEndpoints) =
        ⟨(x, w.1), w.2.1⟩ := Subtype.ext (Prod.ext (min_eq_left w.2.1) rfl)
    exact congrArg₂ (fun a b : ℝ => a * b)
      (congrArg (fun xy : OrderedEndpoints => (zSd B β ⟨(r, n), hrn⟩ xy).1) he1.symm)
      (congrArg (fun xy : OrderedEndpoints =>
        (zSd B β ⟨(m, r - 1), by omega⟩ xy).1) he2.symm)
  have hcomp := zSd_comp_set B β m r n hmr hrn x y hxy.le
  rw [hG, ← integrableOn_iff_comap_subtypeVal measurableSet_Icc]
  exact ⟨hcomp.1, hcomp.2.trans (integral_subtype_comap measurableSet_Icc G).symm⟩

end PathLaws.Polymer.SemiDiscrete
