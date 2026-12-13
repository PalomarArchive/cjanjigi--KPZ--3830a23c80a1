module

public import KPZErgodicity.Main.Shape.GreenUpperInterior
public import KPZErgodicity.Main.Shape.GreenBoundedGap

@[expose] public section

namespace KPZErgodicity

open Set

/-- The short connectors in the interior cells lie in one enlarged expanding box,
including the upper edges of the cells (`green_upper_time_rounding`, `thm:Z-cont`). -/
theorem green_upper_interior_connector_boxes
    (C M : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M) (n : ℕ+)
    (s a b t x y u w i j : ℝ)
    (hs : |s| ≤ C * (n : ℝ)) (ht : |t| ≤ C * (n : ℝ))
    (hx : |x| ≤ C * (n : ℝ)) (hy : |y| ≤ C * (n : ℝ))
    (hi : |i| ≤ M * (n : ℝ)) (hj : |j| ≤ M * (n : ℝ))
    (hu : u ∈ Icc i (i + 1)) (hw : w ∈ Icc j (j + 1))
    (ha : a - s ∈ Icc (1 / 4) (1 / 2))
    (hb : t - b ∈ Icc (1 / 4) (1 / 2)) :
    (⟨(s, x, a, u), by change s ≤ a; linarith [ha.1]⟩ : ↥GreensCDRP.timeOrderedQuadruples) ∈
        greenExpandingBox (C + M + 2) n ∧
    (⟨(b, w, t, y), by change b ≤ t; linarith [hb.1]⟩ : ↥GreensCDRP.timeOrderedQuadruples) ∈
        greenExpandingBox (C + M + 2) n := by
  -- The unit cell edges and half-unit time shifts fit in the extra radius.
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast n.pos
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hc := mul_nonneg hC hn0
  have hm := mul_nonneg hM hn0
  have hs' := abs_le.mp hs
  have ht' := abs_le.mp ht
  have hx' := abs_le.mp hx
  have hy' := abs_le.mp hy
  have hi' := abs_le.mp hi
  have hj' := abs_le.mp hj
  dsimp only [greenExpandingBox, GreensCDRP.timeSpaceBox, mem_ofPred_eq]
  constructor <;> refine ⟨by change _ ≤ _; linarith [ha.1, hb.1], ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    nlinarith only [hn, hn0, hc, hm, hs'.1, hs'.2, ht'.1, ht'.2,
      hx'.1, hx'.2, hy'.1, hy'.2, hi'.1, hi'.2, hj'.1, hj'.2,
      hu.1, hu.2, hw.1, hw.2, ha.1, ha.2, hb.1, hb.2]


open MeasureTheory Filter

/-- The actual short Green connectors preserve the compact-region upper bound
of `green_upper_interior_eventually_ae` (`thm:Z-cont`). -/
theorem green_random_connector_interior_eventually_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (hz : green_positive (Z ω)) (C : ℝ) (M : ℕ), 0 < C →
      (∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ+ in Filter.atTop,
        greenSourceGridError ⟨Z ω, hz⟩ greenUpperTimeMesh greenUpperTimeMesh
          greenUpperSpaceMesh (C + M + 2) (M + 1) (1 / 4) n ≤ ENNReal.ofReal η) →
      (∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ+ in Filter.atTop,
        greenTerminalGridError ⟨Z ω, hz⟩ greenUpperTimeMesh greenUpperTimeMesh
          greenUpperSpaceMesh (C + M + 2) (M + 1) (1 / 4) n ≤ ENNReal.ofReal η) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ+ in Filter.atTop,
        ∀ s t x y : ℝ, |s| ≤ C * (n : ℝ) → |t| ≤ C * (n : ℝ) →
        |x| ≤ C * (n : ℝ) → |y| ≤ C * (n : ℝ) → 1 < t - s →
        let a := (↑(⌈4 * s⌉ + 1 : ℤ) : ℝ) / 4
        let b := (↑(⌊4 * t⌋ - 1 : ℤ) : ℝ) / 4
        ∀ (hsa : s < a) (hbt : b < t) (hab : a < b),
        let I := (Finset.Icc (-((M * (n : ℕ) : ℕ) : ℤ))
          ((M * (n : ℕ) : ℕ) : ℤ)).image (fun k : ℤ => (k : ℝ))
        let A := ⋃ i ∈ I, ⋃ j ∈ I, (Icc i (i + 1) ×ˢ Icc j (j + 1))
        let F := fun p : ℝ × ℝ => GreensCDRP.greenFunction (Z ω) 1 b p.2 t y hbt *
          GreensCDRP.greenFunction (Z ω) 1 s x a p.1 hsa *
          GreensCDRP.greenFunction (Z ω) 1 a p.1 b p.2 hab
        IntegrableOn F A (volume.prod volume) ∧
          (∫ p in A, F p ∂(volume.prod volume)) ≤
            Real.exp (-(y - x) ^ 2 / (2 * (t - s)) - (b - a) / 24 + ε * (n : ℝ)) ∧
          (∫⁻ p in A, ENNReal.ofReal (F p) ∂(volume.prod volume)) ≤
            ENNReal.ofReal (Real.exp (-(y - x) ^ 2 / (2 * (t - s)) -
              (b - a) / 24 + ε * (n : ℝ))) := by
  classical
  -- Intersect the compact heat estimate and the bounded-gap logarithm event.
  filter_upwards [green_upper_interior_eventually_ae P W hW Z hZ,
    green_bounded_gap_log_eventually_lt P W hW Z hZ] with ω hinterior hshort
  obtain ⟨_, hshort⟩ := hshort
  intro hz C M hC hsource hterminal ε hε
  filter_upwards [hinterior hz C M hC hsource hterminal (ε / 2) (by positivity),
    hshort (C + M + 2) (by positivity) (1 / 2) (by norm_num) (ε / 4) (by positivity)]
    with n hheat hgap
  intro s t x y hs ht hx hy hst
  dsimp only
  intro hsa hbt hab
  let a : ℝ := (↑(⌈4 * s⌉ + 1 : ℤ) : ℝ) / 4
  let b : ℝ := (↑(⌊4 * t⌋ - 1 : ℤ) : ℝ) / 4
  let I : Finset ℝ := (Finset.Icc (-((M * (n : ℕ) : ℕ) : ℤ))
    ((M * (n : ℕ) : ℕ) : ℤ)).image (fun k : ℤ => (k : ℝ))
  let A : Set (ℝ × ℝ) := ⋃ i ∈ I, ⋃ j ∈ I, (Icc i (i + 1) ×ˢ Icc j (j + 1))
  let H := fun p : ℝ × ℝ => GreensCDRP.heat (t-b) (y-p.2) *
    GreensCDRP.heat (a-s) (p.1-x) * GreensCDRP.greenFunction (Z ω) 1 a p.1 b p.2 hab
  let F := fun p : ℝ × ℝ => GreensCDRP.greenFunction (Z ω) 1 b p.2 t y hbt *
    GreensCDRP.greenFunction (Z ω) 1 s x a p.1 hsa *
    GreensCDRP.greenFunction (Z ω) 1 a p.1 b p.2 hab
  let D := Real.exp ((ε / 2) * (n : ℝ))
  have hA : MeasurableSet A := by
    dsimp [A]
    exact I.measurableSet_biUnion fun i _ => I.measurableSet_biUnion fun j _ =>
      measurableSet_Icc.prod measurableSet_Icc
  obtain ⟨_, _, ha, hb, _, _, _, _⟩ := green_upper_time_rounding n s t hst
  have hH := hheat s t x y hs ht hst hab
  change IntegrableOn H A (volume.prod volume) ∧ _ at hH
  -- Each normalized connector is bounded by exp (ε n / 4), uniformly on A.
  have hbound (p : ℝ × ℝ) (hp : p ∈ A) : F p ≤ D * H p := by
    obtain ⟨i, hi, hp⟩ := mem_iUnion₂.mp hp
    obtain ⟨j, hj, hp⟩ := mem_iUnion₂.mp hp
    obtain ⟨ki, hki, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨kj, hkj, rfl⟩ := Finset.mem_image.mp hj
    have hki' := Finset.mem_Icc.mp hki
    have hkj' := Finset.mem_Icc.mp hkj
    have hi' : |(ki : ℝ)| ≤ (M : ℝ) * (n : ℝ) := by
      apply abs_le.mpr; constructor
      · exact_mod_cast hki'.1
      · exact_mod_cast hki'.2
    have hj' : |(kj : ℝ)| ≤ (M : ℝ) * (n : ℝ) := by
      apply abs_le.mpr; constructor
      · exact_mod_cast hkj'.1
      · exact_mod_cast hkj'.2
    obtain ⟨hbox1, hbox2⟩ := green_upper_interior_connector_boxes C M hC.le (by positivity)
      n s a b t x y p.1 p.2 ki kj hs ht hx hy hi' hj' hp.1 hp.2 ha hb
    have hl1 := hgap ⟨⟨(s,x,a,p.1), hsa.le⟩, hbox1⟩ ha.2
    have hl2 := hgap ⟨⟨(b,p.2,t,y), hbt.le⟩, hbox2⟩ hb.2
    have hp1 := hz ⟨(s,x,a,p.1), hsa.le⟩
    have hp2 := hz ⟨(b,p.2,t,y), hbt.le⟩
    have he1 : (Z ω) (⟨(s,x,a,p.1), hsa.le⟩, 1) ≤ Real.exp ((ε / 4) * (n : ℝ)) := by
      rw [← Real.exp_log hp1]
      exact Real.exp_le_exp.mpr (le_of_lt (lt_of_le_of_lt (le_abs_self _) hl1))
    have he2 : (Z ω) (⟨(b,p.2,t,y), hbt.le⟩, 1) ≤ Real.exp ((ε / 4) * (n : ℝ)) := by
      rw [← Real.exp_log hp2]
      exact Real.exp_le_exp.mpr (le_of_lt (lt_of_le_of_lt (le_abs_self _) hl2))
    have hh1 := (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hsa) (p.1-x)).le
    have hh2 := (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hbt) (y-p.2)).le
    have hm : 0 ≤ GreensCDRP.greenFunction (Z ω) 1 a p.1 b p.2 hab := by
      exact (mul_pos (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hab) _) (hz ⟨(a,p.1,b,p.2), hab.le⟩)).le
    dsimp only [F, H, GreensCDRP.greenFunction, GreensCDRP.normalizedGreen] at *
    dsimp only [D]
    have hprod := mul_le_mul he2 he1 hp1.le (Real.exp_nonneg _)
    rw [← Real.exp_add, show ε / 4 * (n : ℝ) + ε / 4 * (n : ℝ) = ε / 2 * (n : ℝ) by ring] at hprod
    nlinarith only [hprod, hh1, hh2, hm, mul_nonneg hh1 hh2,
      mul_nonneg (mul_nonneg hh1 hh2) hm,
      mul_le_mul_of_nonneg_left hprod (mul_nonneg (mul_nonneg hh1 hh2) hm)]
  -- Continuity and domination transfer integrability to the random integrand.
  have hc : Continuous F := by
    dsimp only [F, GreensCDRP.greenFunction, GreensCDRP.normalizedGreen]
    refine (((GreensCDRP.HeatKernel.continuous_heat_space (t-b)).comp
      (continuous_const.sub continuous_snd)).mul ((Z ω).continuous.comp ?_)).mul
      ((((GreensCDRP.HeatKernel.continuous_heat_space (a-s)).comp
        (continuous_fst.sub continuous_const)).mul ((Z ω).continuous.comp ?_))) |>.mul ?_
    · exact ((continuous_const.prodMk (continuous_snd.prodMk
        (continuous_const.prodMk continuous_const))).subtype_mk (fun _ => hbt.le)).prodMk continuous_const
    · exact ((continuous_const.prodMk (continuous_const.prodMk
        (continuous_const.prodMk continuous_fst))).subtype_mk (fun _ => hsa.le)).prodMk continuous_const
    · exact ((GreensCDRP.HeatKernel.continuous_heat_space (b-a)).comp
        (continuous_snd.sub continuous_fst)).mul ((Z ω).continuous.comp
        (((continuous_const.prodMk (continuous_fst.prodMk
          (continuous_const.prodMk continuous_snd))).subtype_mk (fun _ => hab.le)).prodMk continuous_const))
  have hn (p : ℝ × ℝ) : 0 ≤ F p := by
    dsimp only [F, GreensCDRP.greenFunction, GreensCDRP.normalizedGreen]
    exact mul_nonneg (mul_nonneg
      (mul_nonneg (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hbt) _).le (hz ⟨(b,p.2,t,y), hbt.le⟩).le)
      (mul_nonneg (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hsa) _).le (hz ⟨(s,x,a,p.1), hsa.le⟩).le))
      (mul_nonneg (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hab) _).le (hz ⟨(a,p.1,b,p.2), hab.le⟩).le)
  have hdom := hH.1.const_mul D
  have hiF : IntegrableOn F A (volume.prod volume) := hdom.mono' hc.aestronglyMeasurable.restrict (by
    filter_upwards [ae_restrict_mem hA] with p hp
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hn p)] using hbound p hp)
  have hint : (∫ p in A, F p ∂(volume.prod volume)) ≤
      D * (∫ p in A, H p ∂(volume.prod volume)) := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hiF hdom hA hbound
  have hfinal : (∫ p in A, F p ∂(volume.prod volume)) ≤
      Real.exp (-(y-x)^2/(2*(t-s))-(b-a)/24+ε*(n : ℝ)) := by
    calc
      _ ≤ D * (∫ p in A, H p ∂(volume.prod volume)) := hint
      _ ≤ D * Real.exp (-(y-x)^2/(2*(t-s))-(b-a)/24+(ε/2)*(n : ℝ)) :=
        mul_le_mul_of_nonneg_left hH.2 (Real.exp_nonneg _)
      _ = _ := by dsimp [D]; rw [← Real.exp_add]; congr 1; ring
  refine ⟨hiF, hfinal, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hiF (Filter.Eventually.of_forall hn)]
  exact ENNReal.ofReal_le_ofReal hfinal

end KPZErgodicity

end
