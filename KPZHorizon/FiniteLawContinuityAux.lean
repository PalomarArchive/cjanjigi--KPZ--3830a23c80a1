module

public import PathLaws.Queues.SimplexFormula
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! # Domination for the parameter coupling in H `lem:mubetaweak`

The positive limiting adjacent slopes give one integrable exponential majorant
for all sufficiently late coupled parameters. These are deterministic facts.
-/

open MeasureTheory Filter Topology Set
open PathLaws.Queues

namespace KPZHorizon

/-- H `lem:mubetaweak`: a continuous positive-slope exponent, perturbed by
vanishing linear drifts and convergent positive temperatures, admits a common
integrable majorant on each left half-line. -/
theorem exists_integrable_exp_majorant {ι : Type*} {l : Filter ι}
    (f : ℝ → ℝ) (hf : Continuous f) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hslope : Tendsto (fun x => f x / x) atBot (𝓝 a))
    (bN δN : ι → ℝ) (hβ : Tendsto bN l (𝓝 b))
    (hδ : Tendsto δN l (𝓝 0)) (y : ℝ) :
    ∃ g : ℝ → ℝ, (∀ x, 0 < g x) ∧
      (∀ z : ℝ, IntegrableOn g (Iic z)) ∧
      ∀ᶠ N in l, ∀ x ≤ y, Real.exp (bN N * (f x + δN N * x)) ≤ g x := by
  -- The limiting slope bounds the exponent uniformly on a sufficiently negative tail.
  have htail : ∀ᶠ x in atBot, a / 2 < f x / x ∧ x < 0 :=
    (hslope.eventually_const_lt (by linarith only [ha])).and (eventually_lt_atBot 0)
  obtain ⟨R, hR⟩ := eventually_atBot.mp htail
  have hparameters : ∀ᶠ N in l,
      b / 2 < bN N ∧ bN N < 2 * b ∧ |δN N| < min (a / 4) 1 := by
    have hd := (tendsto_order.mp hδ).1 (-(min (a / 4) 1)) (by
      exact neg_neg_of_pos (lt_min (by positivity) zero_lt_one))
    have hd' := (tendsto_order.mp hδ).2 (min (a / 4) 1) (by positivity)
    filter_upwards [hβ.eventually_const_lt (show b / 2 < b by linarith only [hb]),
      hβ.eventually_lt_const (show b < 2 * b by linarith only [hb]), hd, hd']
      with N hlow hu hd hd'
    exact ⟨hlow, hu, abs_lt.mpr ⟨hd, hd'⟩⟩
  let c := b * a / 8
  have hc : 0 < c := by dsimp [c]; positivity
  let H : ℝ → ℝ := fun x => Real.exp (2 * b * (|f x| + |x|))
  have hH : Continuous H :=
    Real.continuous_exp.comp (continuous_const.mul (hf.abs.add continuous_id.abs))
  let g : ℝ → ℝ := fun x => Real.exp (c * x) + (Icc R y).indicator H x
  refine ⟨g, ?_, ?_, ?_⟩
  · intro x
    exact add_pos_of_pos_of_nonneg (Real.exp_pos _)
      (indicator_nonneg (fun x _ => (Real.exp_pos _).le) x)
  · intro z
    -- The exponential tail is integrable; the remainder has compact support.
    have hi : Integrable ((Icc R y).indicator H) :=
      (integrable_indicator_iff measurableSet_Icc).mpr hH.integrableOn_Icc
    exact (integrableOn_exp_mul_Iic hc z).add hi.integrableOn
  · filter_upwards [hparameters] with N hN x hx
    have hbN : 0 < bN N := (half_pos hb).trans hN.1
    by_cases hxR : x ≤ R
    · have hfx : f x ≤ (a / 2) * x :=
        ((lt_div_iff_of_neg (hR x hxR).2).mp (hR x hxR).1).le
      have hdx : -(a / 4) < δN N :=
        (neg_le_neg (min_le_left (a / 4) 1)).trans_lt (abs_lt.mp hN.2.2).1
      have hlinear : f x + δN N * x ≤ (a / 4) * x := by
        have hm := mul_le_mul_of_nonpos_right hdx.le (hR x hxR).2.le
        linarith only [hfx, hm]
      have he : bN N * (f x + δN N * x) ≤ c * x := by
        calc
          _ ≤ bN N * ((a / 4) * x) := mul_le_mul_of_nonneg_left hlinear hbN.le
          _ ≤ (b / 2) * ((a / 4) * x) :=
            mul_le_mul_of_nonpos_right hN.1.le (mul_nonpos_of_nonneg_of_nonpos
              (by positivity) (hR x hxR).2.le)
          _ = c * x := by dsimp [c]; ring
      exact (Real.exp_le_exp.mpr he).trans (le_add_of_nonneg_right
        (indicator_nonneg (fun x _ => (Real.exp_pos _).le) x))
    · have hdx : |δN N| ≤ 1 := hN.2.2.le.trans (min_le_right _ _)
      have hfx : f x + δN N * x ≤ |f x| + |x| := by
        calc
          _ ≤ |f x| + |δN N * x| := add_le_add (le_abs_self _) (le_abs_self _)
          _ = |f x| + |δN N| * |x| := by rw [abs_mul]
          _ ≤ |f x| + |x| := by gcongr; exact mul_le_of_le_one_left (abs_nonneg x) hdx
      have he : bN N * (f x + δN N * x) ≤ 2 * b * (|f x| + |x|) :=
        (mul_le_mul_of_nonneg_left hfx hbN.le).trans
          (mul_le_mul_of_nonneg_right hN.2.1.le (add_nonneg (abs_nonneg _) (abs_nonneg _)))
      have hmem : x ∈ Icc R y := ⟨(le_of_not_ge hxR), hx⟩
      change Real.exp _ ≤ Real.exp (c * x) + (Icc R y).indicator H x
      rw [indicator_of_mem hmem]
      exact (Real.exp_le_exp.mpr he).trans (le_add_of_nonneg_left (Real.exp_pos _).le)

/-- H `lem:mubetaweak`: adding a deterministic linear drift adds its
coefficient to the finite left slope. -/
theorem has_left_slope_add_linear (f : ℝ → ℝ) (a c : ℝ)
    (hf : has_left_slope f a) :
    has_left_slope (fun x => f x + c * x) (a + c) := by
  -- Division by the spatial variable cancels the added linear term off zero.
  have he : (fun x => (f x + c * x) / x) =ᶠ[atBot] (fun x => f x / x + c) := by
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
    rw [add_div, mul_div_cancel_right₀ c hx.ne]
  exact (hf.add_const c).congr' he.symm

/-- H `lem:mubetaweak`: the drift coupling gives pointwise convergence
of the integrands in the ordered-simplex representation. -/
theorem tendsto_simplexWeight_of_drift_coupling {ι : Type*} {l : Filter ι}
    {n : ℕ} (β : PositiveTemperature) (βN : ι → PositiveTemperature)
    (a : Fin (n + 1) → ℝ) (aN : ι → Fin (n + 1) → ℝ)
    (Y : Fin (n + 1) → PinnedPath) (YN : ι → Fin (n + 1) → PinnedPath)
    (hβ : Tendsto (fun N => (βN N).1) l (𝓝 β.1))
    (ha : ∀ i, Tendsto (fun N => aN N i) l (𝓝 (a i)))
    (hcoupling : ∀ N i x, YN N i x = Y i x + (aN N i - a i) * x)
    (x : Fin n → ℝ) :
    Tendsto (fun N => simplexWeight (βN N) (YN N) x) l (𝓝 (simplexWeight β Y x)) := by
  have hY (i : Fin (n + 1)) (z : ℝ) :
      Tendsto (fun N => YN N i z) l (𝓝 (Y i z)) := by
    simpa only [hcoupling, sub_self, zero_mul, add_zero] using
      tendsto_const_nhds.add (((ha i).sub_const (a i)).mul_const z)
  -- Each factor converges, and there are finitely many adjacent differences.
  exact tendsto_finsetProd _ fun i _ =>
    Real.continuous_exp.continuousAt.tendsto.comp (hβ.mul ((hY _ _).sub (hY _ _)))

/-- H `lem:mubetaweak`: the source's common Brownian-path coupling gives
convergence of every ordered-simplex integral. Finite ordered input slopes
supply the integral guards at every parameter and endpoint. -/
theorem tendsto_simplex_integral_of_drift_coupling {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {n : ℕ}
    (β : PositiveTemperature) (βN : ι → PositiveTemperature)
    (a : Fin (n + 1) → ℝ) (aN : ι → Fin (n + 1) → ℝ)
    (Y : Fin (n + 1) → PinnedPath) (YN : ι → Fin (n + 1) → PinnedPath)
    (hY : ∀ i, has_left_slope (Y i) (a i)) (horder : StrictMono a)
    (horderN : ∀ N, StrictMono (aN N))
    (hβ : Tendsto (fun N => (βN N).1) l (𝓝 β.1))
    (ha : ∀ i, Tendsto (fun N => aN N i) l (𝓝 (a i)))
    (hcoupling : ∀ N i x, YN N i x = Y i x + (aN N i - a i) * x) :
    simplex_integrals β Y ∧ (∀ N, simplex_integrals (βN N) (YN N)) ∧
      ∀ y : ℝ, Tendsto (fun N => ∫ x in orderedSimplex n y, simplexWeight (βN N) (YN N) x)
        l (𝓝 (∫ x in orderedSimplex n y, simplexWeight β Y x)) := by
  have hYN (N : ι) (i : Fin (n + 1)) : has_left_slope (YN N i) (aN N i) := by
    have he : (fun x => YN N i x) = (fun x => Y i x + (aN N i - a i) * x) :=
      funext (hcoupling N i)
    change has_left_slope (fun x => YN N i x) (aN N i)
    rw [he]
    convert has_left_slope_add_linear (Y i) (a i) (aN N i - a i) (hY i) using 1
    ring
  refine ⟨simplex_integrals_of_left_slopes_provider β n Y a hY horder,
    fun N => simplex_integrals_of_left_slopes_provider (βN N) n (YN N) (aN N) (hYN N)
      (horderN N), ?_⟩
  intro y
  -- Adjacent path differences have positive slopes; their drift errors vanish.
  let f : Fin n → ℝ → ℝ := fun i x => Y i.succ x - Y i.castSucc x
  let δ : ι → Fin n → ℝ := fun N i =>
    (aN N i.succ - a i.succ) - (aN N i.castSucc - a i.castSucc)
  have hf (i : Fin n) : Continuous (f i) :=
    (Y i.succ).1.continuous.sub (Y i.castSucc).1.continuous
  have hslope (i : Fin n) :
      Tendsto (fun x => f i x / x) atBot (𝓝 (a i.succ - a i.castSucc)) := by
    simpa only [f, sub_div] using (hY i.succ).sub (hY i.castSucc)
  have hδ (i : Fin n) : Tendsto (fun N => δ N i) l (𝓝 0) := by
    simpa only [δ, sub_self] using
      ((ha i.succ).sub_const (a i.succ)).sub ((ha i.castSucc).sub_const (a i.castSucc))
  have hmajorants (i : Fin n) := exists_integrable_exp_majorant (f i) (hf i)
    (a i.succ - a i.castSucc) β.1 (sub_pos.mpr (horder (Fin.castSucc_lt_succ)))
    β.2 (hslope i) (fun N => (βN N).1) (fun N => δ N i) hβ (hδ i) y
  choose g hgpos hgi hgbound using hmajorants
  let G : (Fin n → ℝ) → ℝ := fun x => ∏ i, g i (x i)
  -- Product half-line integrability restricts to the ordered simplex.
  have hG : IntegrableOn G (orderedSimplex n y) :=
    (integrable_pos_ordered_simplex n g hgpos hgi y).1
  have hbound : ∀ᶠ N in l, ∀ x ∈ orderedSimplex n y,
      ‖simplexWeight (βN N) (YN N) x‖ ≤ G x := by
    filter_upwards [eventually_all.mpr hgbound] with N hN x hx
    rw [Real.norm_eq_abs, abs_of_pos ((simplexWeight_continuous_pos (βN N) (YN N)).2 x)]
    apply Finset.prod_le_prod₀
    · intro i _
      exact (Real.exp_pos _).le
    · intro i _
      have he : YN N i.succ (x i) - YN N i.castSucc (x i) =
          f i (x i) + δ N i * x i := by
        rw [hcoupling, hcoupling]
        dsimp only [f, δ]
        ring
      change Real.exp _ ≤ g i (x i)
      rw [he]
      exact hN i (x i) (hx.1 i).le
  -- Dominated convergence is applied to the literal simplex representation.
  apply tendsto_integral_filter_of_dominated_convergence G
  · exact Eventually.of_forall fun N =>
      (simplexWeight_continuous_pos (βN N) (YN N)).1.aestronglyMeasurable
  · exact hbound.mono fun N hN =>
      ae_restrict_of_forall_mem (ordered_simplex_open_nonempty n y).1.measurableSet hN
  · exact hG
  · exact Eventually.of_forall fun x =>
      tendsto_simplexWeight_of_drift_coupling β βN a aN Y YN hβ ha hcoupling x

/-- H `Did` and `lem:mubetaweak`: the guarded simplex formula in the
logarithmic form used for parameter convergence. -/
theorem is_d_iterate_eq_log_simplex (β : PositiveTemperature) (n : ℕ)
    (Y : Fin (n + 1) → PinnedPath) (η : PinnedPath) (hη : is_d_iterate β n Y η) :
    ∃ hI : simplex_integrals β Y, ∀ y : ℝ,
      η y = Y 0 y + β.1⁻¹ *
        (Real.log (simplexIntegral β ⟨Y, hI⟩ y) -
          Real.log (simplexIntegral β ⟨Y, hI⟩ 0)) := by
  obtain ⟨hI, hformula⟩ := is_d_iterate_simplex_formula β n Y η hη
  refine ⟨hI, fun y => ?_⟩
  -- Positivity at both endpoints licenses every logarithm and cancellation.
  have hy : simplexIntegral β ⟨Y, hI⟩ y ≠ 0 := (hI.2 y).2.2.ne'
  have hzero : simplexIntegral β ⟨Y, hI⟩ 0 ≠ 0 := (hI.2 0).2.2.ne'
  have he := congrArg Real.log (hformula y)
  rw [Real.log_exp, Real.log_mul (Real.exp_ne_zero _) (div_ne_zero hy hzero),
    Real.log_exp, Real.log_div hy hzero] at he
  calc
    η y = β.1⁻¹ * (β.1 * η y) := (inv_mul_cancel_left₀ β.2.ne' _).symm
    _ = _ := by rw [he]; field_simp [β.2.ne']

/-- H `lem:mubetaweak`: under the source's linear drift coupling, every
right-nested output converges at each spatial point. The proof uses `Did`
and dominated convergence, without any Brownian output-law input. -/
theorem tendsto_d_iterate_of_drift_coupling {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {n : ℕ}
    (β : PositiveTemperature) (βN : ι → PositiveTemperature)
    (a : Fin (n + 1) → ℝ) (aN : ι → Fin (n + 1) → ℝ)
    (Y : Fin (n + 1) → PinnedPath) (YN : ι → Fin (n + 1) → PinnedPath)
    (η : PinnedPath) (ηN : ι → PinnedPath)
    (hY : ∀ i, has_left_slope (Y i) (a i)) (horder : StrictMono a)
    (horderN : ∀ N, StrictMono (aN N))
    (hβ : Tendsto (fun N => (βN N).1) l (𝓝 β.1))
    (ha : ∀ i, Tendsto (fun N => aN N i) l (𝓝 (a i)))
    (hcoupling : ∀ N i x, YN N i x = Y i x + (aN N i - a i) * x)
    (hη : is_d_iterate β n Y η) (hηN : ∀ N, is_d_iterate (βN N) n (YN N) (ηN N))
    (y : ℝ) : Tendsto (fun N => ηN N y) l (𝓝 (η y)) := by
  have hI := tendsto_simplex_integral_of_drift_coupling β βN a aN Y YN
    hY horder horderN hβ ha hcoupling
  obtain ⟨hJ, hformula⟩ := is_d_iterate_eq_log_simplex β n Y η hη
  have hformulaN (N : ι) := is_d_iterate_eq_log_simplex (βN N) n (YN N) (ηN N) (hηN N)
  -- Apply continuity of the logarithm at the positive limiting integrals.
  have hlog (z : ℝ) : Tendsto
      (fun N => Real.log (∫ x in orderedSimplex n z, simplexWeight (βN N) (YN N) x)) l
      (𝓝 (Real.log (∫ x in orderedSimplex n z, simplexWeight β Y x))) :=
    (hI.2.2 z).log (hI.1.2 z).2.2.ne'
  have hfirst : Tendsto (fun N => YN N 0 y) l (𝓝 (Y 0 y)) := by
    simpa only [hcoupling, sub_self, zero_mul, add_zero] using
      tendsto_const_nhds.add (((ha 0).sub_const (a 0)).mul_const y)
  have ht := hfirst.add ((hβ.inv₀ β.2.ne').mul ((hlog y).sub (hlog 0)))
  -- Substitute the same normalized logarithmic formula at all parameters.
  have he (N : ι) : ηN N y = YN N 0 y + (βN N).1⁻¹ *
      (Real.log (∫ x in orderedSimplex n y, simplexWeight (βN N) (YN N) x) -
        Real.log (∫ x in orderedSimplex n 0, simplexWeight (βN N) (YN N) x)) := by
    obtain ⟨_, hN⟩ := hformulaN N
    exact hN y
  have hlimit := hformula y
  dsimp only [simplexIntegral] at hlimit
  simpa only [← he, ← hlimit] using ht

end KPZHorizon
