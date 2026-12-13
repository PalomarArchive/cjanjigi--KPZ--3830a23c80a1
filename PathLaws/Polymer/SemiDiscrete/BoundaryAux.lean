module

public import PathLaws.Polymer.SemiDiscrete.Kernel
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-! # Estimates for the semi-discrete boundary integral

Source: H `OCYpart`, `Zf`; affine sublinear envelopes and exponential left tails.
-/

open MeasureTheory Set Filter Topology

namespace PathLaws.Polymer.SemiDiscrete

/-- H `OCYpart`: the simplex integral is bounded by the enclosing box volume
and the exponential estimate from affine environment envelopes. -/
theorem zSd_le_box_exp (B : Environment) (β : InverseTemperature) (m : ℤ)
    (d : ℕ) (x y ε : ℝ) (hxy : x ≤ y) (hε : 0 ≤ ε) (C : Fin (d + 1) → ℝ)
    (hC : ∀ i : Fin (d + 1), ∀ t ≤ y, |B (m + (i.val : ℤ)) t| ≤ C i - ε * t) :
    (zSd B β ⟨(m, m + (d : ℤ)), by omega⟩ ⟨(x, y), hxy⟩).1 ≤
      (y - x) ^ d * Real.exp (2 * β.1 * ∑ i, C i - 2 * β.1 * ε * (d + 1) * x) := by
  let A := Real.exp (2 * β.1 * ∑ i, C i - 2 * β.1 * ε * (d + 1) * x)
  have hd : (m + (d : ℤ) - m).toNat = d := by omega
  change (∫ w in simplex (m + (d : ℤ) - m).toNat x y,
    simplexWeight B β m (m + (d : ℤ) - m).toNat x y w) ≤ _
  rw [hd]
  have hi : IntegrableOn (fun _ : Fin d → ℝ => A)
      (Set.Icc (fun _ => x) (fun _ => y)) volume := integrableOn_const isCompact_Icc.measure_ne_top
  calc
    _ ≤ ∫ _ in simplex d x y, A := setIntegral_mono_on
      (integrableOn_simplexWeight B β m d x y)
      (integrableOn_const (isCompact_simplex d x y).measure_ne_top)
      (isCompact_simplex d x y).measurableSet
      (fun w hw => simplexWeight_le_exp B β m d x y ε hxy hε C hC w hw)
    _ ≤ ∫ _ in Set.Icc (fun _ : Fin d => x) (fun _ => y), A :=
      setIntegral_mono_set hi (Eventually.of_forall fun _ => (Real.exp_pos _).le)
        (Eventually.of_forall fun _ h => h.1)
    _ = _ := by
      rw [integral_const, measureReal_restrict_apply_univ,
        MeasureTheory.measureReal_def, Real.volume_Icc_pi_toReal (fun _ => hxy)]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, A]

/-- The routine polynomial estimate used with H `Zf`: an exponential absorbs
any fixed power of a nonnegative horizontal length. -/
theorem pow_le_factorial_exp (d : ℕ) (t δ : ℝ) (ht : 0 ≤ t) (hδ : 0 < δ) :
    t ^ d ≤ ((d.factorial : ℝ) / δ ^ d) * Real.exp (δ * t) := by
  have hf : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  have hh := Real.pow_div_factorial_le_exp (δ * t) (mul_nonneg hδ.le ht) d
  rw [div_le_iff₀ hf, mul_pow] at hh
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (pow_pos hδ d)).mpr
  calc
    t ^ d * δ ^ d = δ ^ d * t ^ d := mul_comm _ _
    _ ≤ Real.exp (δ * t) * d.factorial := hh
    _ = _ := by ring

/-- H `Zf`: sublinear environments give a polynomial times exponential kernel
bound on each left half-line. The exponential rate can be arbitrarily small. -/
theorem zSd_left_bound (B : Environment) (β : InverseTemperature) (n : ℤ)
    (hn : 0 ≤ n) (hB : sublinear_left B ⟨(0, n), hn⟩)
    (y δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (x : ℝ) (hxy : x ≤ y),
      (zSd B β ⟨(0, n), hn⟩ ⟨(x, y), hxy⟩).1 ≤
        K * Real.exp (- (2 * δ) * x) := by
  -- Choose a common small slope for the finitely many environment envelopes.
  let d := n.toNat
  let ε := δ / (2 * β.1 * (d + 1))
  have hden : 0 < 2 * β.1 * (d + 1) := mul_pos (mul_pos (by norm_num) β.2) (by positivity)
  have hε : 0 < ε := div_pos hδ hden
  have henv (i : Fin (d + 1)) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ≤ y, |B (0 + (i.val : ℤ)) t| ≤ C - ε * t := by
    apply sublinear_affine_envelope _ (hB _ (by change 0 ≤ 0 + (i.val : ℤ); omega) (by change 0 + (i.val : ℤ) ≤ n; dsimp [d] at i; omega)) ε y hε
  choose C _hC0 hC using henv
  let M := 2 * β.1 * ∑ i, C i
  let K := ((d.factorial : ℝ) / δ ^ d) * Real.exp (M + δ * y)
  have hK : 0 < K := mul_pos (div_pos (by positivity) (pow_pos hδ d)) (Real.exp_pos _)
  refine ⟨K, hK, ?_⟩
  intro x hxy
  have hd : (d : ℤ) = n := by dsimp [d]; omega
  have he : 2 * β.1 * ε * (d + 1) = δ := by
    dsimp [ε]
    field_simp [ne_of_gt β.2]
  have hz := zSd_le_box_exp B β 0 d x y ε hxy hε.le C hC
  rw [he] at hz
  have hlevels : (⟨(0, 0 + (d : ℤ)), by omega⟩ : LevelInterval) = ⟨(0, n), hn⟩ := by
    apply Subtype.ext
    simp only [zero_add, hd]
  rw [hlevels] at hz
  have hp := pow_le_factorial_exp d (y - x) δ (sub_nonneg.mpr hxy) hδ
  calc
    _ ≤ (y - x) ^ d * Real.exp (M - δ * x) := hz
    _ ≤ (((d.factorial : ℝ) / δ ^ d) * Real.exp (δ * (y - x))) *
        Real.exp (M - δ * x) := mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
    _ = K * Real.exp (-(2 * δ) * x) := by
      dsimp [K]
      rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
      congr 2
      ring

/-- H `Zf`: local integrability and exponential left decay suffice in sublinear environments. -/
-- ERRATUM KH-E36: a left-tail bound is sufficient only together with local integrability.
theorem boundary_path_domain_of_exponential_left_bound_provider (B : Environment)
    (β : InverseTemperature) (n : ℤ) (hn : 0 ≤ n) (f : ℝ → ℝ)
    (hB : sublinear_left B ⟨(0, n), hn⟩) (hf : LocallyIntegrable f volume)
    (htail : exponential_left_bound f) : boundary_path_domain B β n f := by
  obtain ⟨C, a, R, hC, ha, htail⟩ := htail
  intro y
  -- Use a continuous ordered-endpoint kernel to retain local integrability.
  let k := fun x : ℝ => (zSd B β ⟨(0, n), hn⟩
    ⟨(min x y, y), min_le_right _ _⟩).1
  have hk : Continuous k := (continuous_zSd_provider ⟨(0, n), hn⟩).comp
    (continuous_const.prodMk (continuous_const.prodMk
      (((continuous_id.min continuous_const).prodMk continuous_const).subtype_mk _)))
  have hk_eq (x : ℝ) (hxy : x ≤ y) : k x =
      (zSd B β ⟨(0, n), hn⟩ ⟨(x, y), hxy⟩).1 := by
    have he : (⟨(min x y, y), min_le_right _ _⟩ : OrderedEndpoints) =
        ⟨(x, y), hxy⟩ := Subtype.ext (Prod.ext (min_eq_left hxy) rfl)
    change (zSd B β ⟨(0, n), hn⟩ _).1 = _
    rw [he]
  have hloc : LocallyIntegrable (fun x => f x * k x) volume := hf.mul_continuous hk
  -- The small exponential kernel growth leaves a strictly positive decay rate.
  obtain ⟨K, hK, hbound⟩ := zSd_left_bound B β n hn hB y (a / 4) (by positivity)
  let L := min R y
  have hleft : IntegrableOn (fun x => f x * k x) (Set.Iic L) volume := by
    apply ((integrableOn_exp_mul_Iic (show 0 < a / 2 by positivity) L).const_mul (C * K)).mono'
      hloc.aestronglyMeasurable.restrict
    apply ae_restrict_of_forall_mem measurableSet_Iic
    intro x hx
    have hxy : x ≤ y := hx.trans (min_le_right _ _)
    have hxR : x ≤ R := hx.trans (min_le_left _ _)
    have hkn : 0 ≤ k x := zSd_nonneg_provider B β _ _
    have hkb : k x ≤ K * Real.exp (-(2 * (a / 4)) * x) := by
      rw [hk_eq x hxy]
      exact hbound x hxy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hkn]
    calc
      _ ≤ (C * Real.exp (a * x)) * (K * Real.exp (-(2 * (a / 4)) * x)) :=
        mul_le_mul (htail x hxR) hkb hkn (mul_pos hC (Real.exp_pos _)).le
      _ = (C * K) * Real.exp ((a / 2) * x) := by
        rw [mul_mul_mul_comm, ← Real.exp_add]
        congr 2
        ring
  -- Add the compact interval between the tail cutoff and the terminal endpoint.
  have hcompact := hloc.integrableOn_isCompact (isCompact_Icc : IsCompact (Set.Icc L y))
  have hi : IntegrableOn (fun x => f x * k x) (Set.Iic y) volume :=
    (hleft.union hcompact).mono_set (by
      intro x hx
      by_cases h : x ≤ L
      · exact Or.inl h
      · exact Or.inr ⟨(not_le.mp h).le, hx⟩)
  refine ⟨by omega, fun hn' => ?_⟩
  have he : boundaryWeight B β n hn' f y =
      (fun x => f x * k x) ∘ (Subtype.val : Set.Iic y → ℝ) := by
    funext x
    dsimp only [boundaryWeight, Function.comp_apply]
    rw [hk_eq x.1 x.2]
  rw [he, ← integrableOn_iff_comap_subtypeVal measurableSet_Iic]
  exact hi

end PathLaws.Polymer.SemiDiscrete
