module

public import KPZErgodicity.Main.Shape.GreenUpperInterior
public import KPZErgodicity.Main.Shape.GreenUpperExteriorTransfer

@[expose] public section

namespace KPZErgodicity

open Set MeasureTheory

/-- The interior cells of `green_upper_interior_eventually_ae` and exterior cells of
`green_upper_exterior_transfer_ae` cover the plane (`thm:Z-cont`). -/
theorem green_upper_interior_exterior_cover (M : ℕ) (n : ℕ+) :
    let I := (Finset.Icc (-((M * (n : ℕ) : ℕ) : ℤ))
      ((M * (n : ℕ) : ℕ) : ℤ)).image (fun k : ℤ => (k : ℝ))
    (⋃ i ∈ I, ⋃ j ∈ I, (Icc i (i + 1) ×ˢ Icc j (j + 1))) ∪
      (⋃ ij : {ij : ℤ × ℤ // (M : ℝ) * (n : ℝ) <
          max |(ij.1 : ℝ)| |(ij.2 : ℝ)|},
        Icc (ij.1.1 : ℝ) ((ij.1.1 : ℝ) + 1) ×ˢ
          Icc (ij.1.2 : ℝ) ((ij.1.2 : ℝ) + 1)) = univ := by
  classical
  apply eq_univ_of_forall
  intro p
  -- Each coordinate belongs to the closed unit cell indexed by its floor.
  obtain ⟨_, _, hp, hq⟩ := green_upper_spatial_cells n p.1 p.2
  let i : ℤ := ⌊p.1⌋
  let j : ℤ := ⌊p.2⌋
  by_cases h : (M : ℝ) * (n : ℝ) < max |(i : ℝ)| |(j : ℝ)|
  · -- An index outside the common cutoff belongs to the exterior union.
    right
    exact mem_iUnion.mpr ⟨⟨(i, j), h⟩, ⟨hp, hq⟩⟩
  · -- Otherwise both integer indices lie in the finite interior interval.
    left
    have hb : max |(i : ℝ)| |(j : ℝ)| ≤ (M : ℝ) * (n : ℝ) := le_of_not_gt h
    have hi := abs_le.mp ((le_max_left _ _).trans hb)
    have hj := abs_le.mp ((le_max_right _ _).trans hb)
    have hi' : i ∈ Finset.Icc (-((M * (n : ℕ) : ℕ) : ℤ))
        ((M * (n : ℕ) : ℕ) : ℤ) := by
      apply Finset.mem_Icc.mpr
      constructor
      · exact_mod_cast hi.1
      · exact_mod_cast hi.2
    have hj' : j ∈ Finset.Icc (-((M * (n : ℕ) : ℕ) : ℤ))
        ((M * (n : ℕ) : ℕ) : ℤ) := by
      apply Finset.mem_Icc.mpr
      constructor
      · exact_mod_cast hj.1
      · exact_mod_cast hj.2
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨Finset.mem_image.mpr ⟨i, hi', rfl⟩,
      mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨Finset.mem_image.mpr ⟨j, hj', rfl⟩, ⟨hp, hq⟩⟩⟩⟩⟩

/-- The compact and exterior bounds give the whole-space literal heat/Green
convolution estimate from `green_upper_interior_eventually_ae` and
`green_upper_exterior_transfer_ae` (`thm:Z-cont`). -/
theorem green_upper_convolution_eventually_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (hz : green_positive (Z ω)) (C : ℝ) (M : ℕ), 0 < C →
      8 * (C + 1) ≤ (M : ℝ) →
      (∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ+ in Filter.atTop,
        greenSourceGridError ⟨Z ω, hz⟩ greenUpperTimeMesh greenUpperTimeMesh
          greenUpperSpaceMesh (C + M + 2) (M + 1) (1 / 4) n ≤ ENNReal.ofReal η) →
      (∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ+ in Filter.atTop,
        greenTerminalGridError ⟨Z ω, hz⟩ greenUpperTimeMesh greenUpperTimeMesh
          greenUpperSpaceMesh (C + M + 2) (M + 1) (1 / 4) n ≤ ENNReal.ofReal η) →
      (∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ+ in Filter.atTop,
        ∀ s t : ℝ, |s| ≤ C * (n : ℝ) → |t| ≤ C * (n : ℝ) → 1 < t - s →
        let a := (↑(⌈4 * s⌉ + 1 : ℤ) : ℝ) / 4
        let b := (↑(⌊4 * t⌋ - 1 : ℤ) : ℝ) / 4
        ∀ hab : a < b, ∀ p q : ℝ,
          |Real.log (GreensCDRP.greenFunction (Z ω) 1 a p b q hab) -
            (-1 / 24 : ℝ) * (b - a) + (q - p)^2 / (2 * (b - a))| ≤
            K * ((n : ℝ) + |p| + |q| + 1)) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ+ in Filter.atTop,
        ∀ s t x y : ℝ, |s| ≤ C * (n : ℝ) → |t| ≤ C * (n : ℝ) →
        |x| ≤ C * (n : ℝ) → |y| ≤ C * (n : ℝ) → 1 < t - s →
        let a := (↑(⌈4 * s⌉ + 1 : ℤ) : ℝ) / 4
        let b := (↑(⌊4 * t⌋ - 1 : ℤ) : ℝ) / 4
        ∀ hab : a < b,
        let F := fun p : ℝ × ℝ => GreensCDRP.heat (t - b) (y - p.2) *
          GreensCDRP.heat (a - s) (p.1 - x) *
          GreensCDRP.greenFunction (Z ω) 1 a p.1 b p.2 hab
        Integrable F (volume.prod volume) ∧
        (∫ p, F p ∂(volume.prod volume)) ≤
          Real.exp (-(y - x)^2 / (2 * (t - s)) - (t - s) / 24 + ε * (n : ℝ)) ∧
        (∫⁻ p, ENNReal.ofReal (F p) ∂(volume.prod volume)) ≤
          ENNReal.ofReal (Real.exp (-(y - x)^2 / (2 * (t - s)) -
            (t - s) / 24 + ε * (n : ℝ))) := by
  classical
  -- Both accepted estimates and positivity hold on one sample event.
  filter_upwards [green_upper_interior_eventually_ae P W hW Z hZ,
    green_upper_exterior_transfer_ae P W hW Z hZ] with ω hinterior hexterior
  intro hz C M hC hM hsource hterminal ⟨K, hK, henvelope⟩ ε hε
  obtain ⟨N, hN⟩ := hexterior C K hC.le hK
  have hn : Filter.Tendsto (fun n : ℕ+ => (n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  -- Reserve half the margin for the interior estimate, a quarter for the
  -- factor two, and a quarter for the bounded difference of durations.
  filter_upwards [hinterior hz C M hC hsource hterminal (ε / 2) (by positivity),
    henvelope, hn.eventually (Filter.eventually_ge_atTop N),
    hn.eventually (Filter.eventually_ge_atTop (1 / (6 * ε))),
    green_upper_interior_prefactor_eventually 2 (ε / 4) (by norm_num) (by positivity)]
    with n hi he hnN hncor hcost
  intro s t x y hs ht hx hy hst
  dsimp only
  intro hab
  let a : ℝ := (↑(⌈4 * s⌉ + 1 : ℤ) : ℝ) / 4
  let b : ℝ := (↑(⌊4 * t⌋ - 1 : ℤ) : ℝ) / 4
  let I : Finset ℝ := (Finset.Icc (-((M * (n : ℕ) : ℕ) : ℤ))
    ((M * (n : ℕ) : ℕ) : ℤ)).image (fun k : ℤ => (k : ℝ))
  let A := ⋃ i ∈ I, ⋃ j ∈ I, (Icc i (i + 1) ×ˢ Icc j (j + 1))
  let B := ⋃ ij : {ij : ℤ × ℤ // (M : ℝ) * (n : ℝ) <
      max |(ij.1 : ℝ)| |(ij.2 : ℝ)|},
    Icc (ij.1.1 : ℝ) ((ij.1.1 : ℝ) + 1) ×ˢ Icc (ij.1.2 : ℝ) ((ij.1.2 : ℝ) + 1)
  let F := fun p : ℝ × ℝ => GreensCDRP.heat (t - b) (y - p.2) *
    GreensCDRP.heat (a - s) (p.1 - x) *
    GreensCDRP.greenFunction (Z ω) 1 a p.1 b p.2 hab
  let G : ℝ := -(y - x)^2 / (2 * (t - s)) - (b - a) / 24
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast n.pos
  obtain ⟨_, _, has, htb, _, _, hgap, _⟩ := green_upper_time_rounding n s t hst
  -- The two connector times and the middle kernel are strictly positive.
  have hnonneg (p : ℝ × ℝ) : 0 ≤ F p := by
    have hta : 0 < t - b := lt_of_lt_of_le (by norm_num) htb.1
    have hsa : 0 < a - s := lt_of_lt_of_le (by norm_num) has.1
    exact (mul_pos (mul_pos (GreensCDRP.HeatKernel.heat_pos hta _)
      (GreensCDRP.HeatKernel.heat_pos hsa _)) (mul_pos (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hab) _) (hz ⟨(a, p.1, b, p.2), hab.le⟩))).le
  -- Transfer the real interior bound to the nonnegative Lebesgue integral.
  have hi' := hi s t x y hs ht hst hab
  have hA : (∫⁻ p in A, ENNReal.ofReal (F p) ∂(volume.prod volume)) ≤
      ENNReal.ofReal (Real.exp (G + (ε / 2) * (n : ℝ))) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi'.1 (Filter.Eventually.of_forall hnonneg)]
    exact ENNReal.ofReal_le_ofReal hi'.2
  -- Apply the exterior estimate with the very same boundary M*n.
  have hcut : 8 * (C + 1) * (n : ℝ) ≤ (M : ℝ) * (n : ℝ) :=
    mul_le_mul_of_nonneg_right hM (by positivity)
  have hB : (∫⁻ p in B, ENNReal.ofReal (F p) ∂(volume.prod volume)) ≤
      ENNReal.ofReal (Real.exp G) := by
    have h := hN (n : ℝ) s a b t x y (-1 / 24) ((M : ℝ) * (n : ℝ))
      hnN hn1 hx hy hst.le has htb hgap.2 hab hcut (he s t hs ht hst hab)
    convert h using 2
    dsimp [G]
    ring
  -- Absorb the two covers and the at-most-one unit connector correction.
  have htwo : (2 : ℝ) ≤ Real.exp ((ε / 4) * (n : ℝ)) := by
    have hn2 : (1 : ℝ) ≤ (n : ℝ)^2 := by nlinarith only [hn1]
    nlinarith only [hcost, hn2]
  have hcor : (t - s - (b - a)) / 24 ≤ (ε / 4) * (n : ℝ) := by
    change a - s ∈ Icc (1 / 4) (1 / 2) at has
    change t - b ∈ Icc (1 / 4) (1 / 2) at htb
    have hc := (div_le_iff₀ (show 0 < 6 * ε by positivity)).mp hncor
    nlinarith only [has.2, htb.2, hc]
  -- Subadditivity on the cover combines the two exact cutoff estimates.
  have hfull : (∫⁻ p, ENNReal.ofReal (F p) ∂(volume.prod volume)) ≤
      ENNReal.ofReal (Real.exp (-(y - x)^2 / (2 * (t - s)) -
        (t - s) / 24 + ε * (n : ℝ))) := by
   calc
    _ = ∫⁻ p in A ∪ B, ENNReal.ofReal (F p) ∂(volume.prod volume) := by
      rw [show A ∪ B = univ from green_upper_interior_exterior_cover M n, Measure.restrict_univ]
    _ ≤ (∫⁻ p in A, ENNReal.ofReal (F p) ∂(volume.prod volume)) +
        (∫⁻ p in B, ENNReal.ofReal (F p) ∂(volume.prod volume)) := lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal (Real.exp (G + (ε / 2) * (n : ℝ))) +
        ENNReal.ofReal (Real.exp G) := add_le_add hA hB
    _ ≤ ENNReal.ofReal (2 * Real.exp (G + (ε / 2) * (n : ℝ))) := by
      rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      have hle : Real.exp G ≤ Real.exp (G + (ε / 2) * (n : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith only [hε, hn1])
      linarith only [hle]
    _ ≤ ENNReal.ofReal (Real.exp (G + (3 * ε / 4) * (n : ℝ))) := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ Real.exp ((ε / 4) * (n : ℝ)) * Real.exp (G + (ε / 2) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right htwo (Real.exp_nonneg _)
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      dsimp [G]
      linarith only [hcor]

  -- Continuity gives measurability; the finite nonnegative lintegral gives
  -- integrability and converts the same estimate to the real integral.
  have hgreen : Continuous (fun p : ℝ × ℝ =>
      GreensCDRP.greenFunction (Z ω) 1 a p.1 b p.2 hab) := by
    apply ((GreensCDRP.HeatKernel.continuous_heat_space (b - a)).comp
      (continuous_snd.sub continuous_fst)).mul
    exact (Z ω).continuous.comp
      (((continuous_const.prodMk (continuous_fst.prodMk
        (continuous_const.prodMk continuous_snd))).subtype_mk (fun _ => hab.le)).prodMk
          continuous_const)
  have hc : Continuous F := by
    exact (((GreensCDRP.HeatKernel.continuous_heat_space (t - b)).comp
      (continuous_const.sub continuous_snd)).mul
      ((GreensCDRP.HeatKernel.continuous_heat_space (a - s)).comp
        (continuous_fst.sub continuous_const))).mul hgreen
  have hf : Integrable F (volume.prod volume) :=
    (lintegral_ofReal_ne_top_iff_integrable hc.aestronglyMeasurable
      (Filter.Eventually.of_forall hnonneg)).1
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfull)
  refine ⟨hf, ?_, hfull⟩
  have hr := hfull
  rw [← ofReal_integral_eq_lintegral_ofReal hf (Filter.Eventually.of_forall hnonneg)] at hr
  exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)).1 hr

end KPZErgodicity

end
