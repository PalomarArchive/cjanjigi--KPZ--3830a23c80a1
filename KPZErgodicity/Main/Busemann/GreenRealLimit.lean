module

public import KPZErgodicity.Main.Busemann.GreenMixtureInterpolation
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsDenseGreenRatioLimit
public import GreensCDRP.Frozen.InitialConditions.GreenFunctionChapmanKolmogorov
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Instances.Real.Lemmas

/-! Chapman–Kolmogorov specialization for the real-space Green ratio limit. -/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace KPZErgodicity

universe u

/-- The temperature-one CDRP Chapman–Kolmogorov formula holds simultaneously at all
strictly ordered times, with its integrability condition (`cor:what->w`, `eq:buslimhat`,
`bus-shear`, step 1). -/
theorem green_chapman_kolmogorov_ae
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : Ω → GreensCDRP.NormalizedGreenFunction)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (r v d t y : ℝ) (hrd : r < d) (hdt : d < t),
      Integrable (fun u : ℝ =>
        AppendixC.green (Z ω) d u t y hdt * AppendixC.green (Z ω) r v d u hrd) ∧
      AppendixC.green (Z ω) r v t y (hrd.trans hdt) =
        ∫ u : ℝ, AppendixC.green (Z ω) d u t y hdt *
          AppendixC.green (Z ω) r v d u hrd := by
  filter_upwards [GreensCDRP.greenFunction_chapman_kolmogorov Ω P W hW Z hZ] with ω hω
  intro r v d t y hrd hdt
  simpa only [AppendixC.green, GreensCDRP.greenFunction, GreensCDRP.normalizedGreen] using
    hω r v t y 1 d hrd hdt

private theorem green_pos (g : GreensCDRP.NormalizedGreenFunction)
    (hg : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction g)
    (s t : ℝ) (hst : s < t) (u x : ℝ) :
    0 < AppendixC.green g s u t x hst := by
  have h := hg 1 (by decide) s t hst 1 (fun _ => x) (fun _ => u)
    (by intro i j hij; exact (ne_of_lt hij (Subsingleton.elim i j)).elim)
    (by intro i j hij; exact (ne_of_lt hij (Subsingleton.elim i j)).elim)
  change 0 < Matrix.det (Matrix.of (fun (_ : Fin 1) (_ : Fin 1) =>
    AppendixC.green g s u t x hst)) at h
  rw [Matrix.det_fin_one] at h
  exact h

private theorem reference_increments_pos (g : GreensCDRP.NormalizedGreenFunction)
    (hg : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction g)
    (d t : ℝ) (hdt : d < t) (y z : ℝ) (hyz : y < z) :
    let F := fun u x => AppendixC.green g d u t x hdt /
      AppendixC.green g d 0 t x hdt
    0 < F (-1) y - F (-1) z ∧ 0 < F 1 z - F 1 y := by
  -- Rank two makes both reference increments strictly positive.
  have hm := hg 2 (by decide) d t hdt 1 ![y,z] ![-1,0]
    (strictMono_vecEmpty.vecCons hyz) (strictMono_vecEmpty.vecCons (by norm_num))
  have hp := hg 2 (by decide) d t hdt 1 ![y,z] ![0,1]
    (strictMono_vecEmpty.vecCons hyz) (strictMono_vecEmpty.vecCons (by norm_num))
  change 0 < Matrix.det (Matrix.of (fun (i j : Fin 2) =>
    AppendixC.green g d (![-1,0] i) t (![y,z] j) hdt)) at hm
  change 0 < Matrix.det (Matrix.of (fun (i j : Fin 2) =>
    AppendixC.green g d (![0,1] i) t (![y,z] j) hdt)) at hp
  rw [Matrix.det_fin_two] at hm hp
  change 0 < AppendixC.green g d (-1) t y hdt * AppendixC.green g d 0 t z hdt -
    AppendixC.green g d (-1) t z hdt * AppendixC.green g d 0 t y hdt at hm
  change 0 < AppendixC.green g d 0 t y hdt * AppendixC.green g d 1 t z hdt -
    AppendixC.green g d 0 t z hdt * AppendixC.green g d 1 t y hdt at hp
  have hy := green_pos g hg d t hdt 0 y
  have hz := green_pos g hg d t hdt 0 z
  dsimp only
  constructor
  · apply sub_pos.mpr
    apply (div_lt_div_iff₀ hz hy).mpr
    linarith only [hm]
  · apply sub_pos.mpr
    apply (div_lt_div_iff₀ hy hz).mpr
    linarith only [hp]

private theorem green_continuous_space (g : GreensCDRP.NormalizedGreenFunction)
    (d t : ℝ) (hdt : d < t) (u : ℝ) :
    Continuous (fun q => AppendixC.green g d u t q hdt) := by
  -- Use the actual continuous normalized field and the heat kernel formula.
  have hfield : Continuous (fun q : ℝ =>
      g (⟨(d, u, t, q), hdt.le⟩, (1 : ℝ))) := by
    apply g.continuous.comp
    fun_prop
  have hheat : Continuous (fun q : ℝ => GreensCDRP.heat (t - d) (q - u)) := by
    unfold GreensCDRP.heat
    fun_prop
  exact hheat.mul hfield

private theorem interpolation_coefficients_tendsto_zero
    (g : GreensCDRP.NormalizedGreenFunction)
    (hg : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction g)
    (d t : ℝ) (hdt : d < t) (a p b : ℝ) (hap : a < p) (hpb : p < b) :
    let F := fun u q => AppendixC.green g d u t q hdt /
      AppendixC.green g d 0 t q hdt
    Tendsto (fun yz : ℝ × ℝ =>
      (F (-1) yz.1 - F (-1) yz.2) / (F (-1) yz.2 - F (-1) b))
      (nhds (p,p)) (nhds 0) ∧
    Tendsto (fun yz : ℝ × ℝ =>
      (F 1 yz.2 - F 1 yz.1) / (F 1 yz.1 - F 1 a))
      (nhds (p,p)) (nhds 0) := by
  intro F
  have hc (u : ℝ) : Continuous (F u) :=
    (green_continuous_space g d t hdt u).div
      (green_continuous_space g d t hdt 0)
      (fun q => ne_of_gt (green_pos g hg d t hdt 0 q))
  have hr := (reference_increments_pos g hg d t hdt p b hpb).1
  have hl := (reference_increments_pos g hg d t hdt a p hap).2
  change 0 < F (-1) p - F (-1) b at hr
  change 0 < F 1 p - F 1 a at hl
  -- At the diagonal both numerators vanish, while strict reference gaps remain.
  have hright : ContinuousAt (fun yz : ℝ × ℝ =>
      (F (-1) yz.1 - F (-1) yz.2) / (F (-1) yz.2 - F (-1) b)) (p,p) :=
    (((hc (-1)).comp continuous_fst).continuousAt.sub
      ((hc (-1)).comp continuous_snd).continuousAt).div
      (((hc (-1)).comp continuous_snd).continuousAt.sub continuousAt_const)
      (ne_of_gt hr)
  have hleft : ContinuousAt (fun yz : ℝ × ℝ =>
      (F 1 yz.2 - F 1 yz.1) / (F 1 yz.1 - F 1 a)) (p,p) :=
    (((hc 1).comp continuous_snd).continuousAt.sub
      ((hc 1).comp continuous_fst).continuousAt).div
      (((hc 1).comp continuous_fst).continuousAt.sub continuousAt_const)
      (ne_of_gt hl)
  constructor
  · simpa only [sub_self, zero_div] using hright.tendsto
  · simpa only [sub_self, zero_div] using hleft.tendsto

private theorem physical_mixture_increment_bounds
    (g : GreensCDRP.NormalizedGreenFunction)
    (hg : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction g)
    (hck : ∀ (r v d t y : ℝ) (hrd : r < d) (hdt : d < t),
      Integrable (fun u : ℝ => AppendixC.green g d u t y hdt *
        AppendixC.green g r v d u hrd) ∧
      AppendixC.green g r v t y (hrd.trans hdt) =
        ∫ u : ℝ, AppendixC.green g d u t y hdt * AppendixC.green g r v d u hrd)
    (r v d s x t a y z b : ℝ) (hrd : r < d) (hds : d < s) (hdt : d < t)
    (hay : a < y) (hyz : y < z) (hzb : z < b) :
    let F := fun u q => AppendixC.green g d u t q hdt /
      AppendixC.green g d 0 t q hdt
    let P := fun q => AppendixC.green g r v t q (hrd.trans hdt) /
      (AppendixC.green g r v s x (hrd.trans hds) * AppendixC.green g d 0 t q hdt)
    P z - P y ≤ P b * (F (-1) y - F (-1) z) / (F (-1) z - F (-1) b) ∧
    P y - P z ≤ P a * (F 1 z - F 1 y) / (F 1 y - F 1 a) := by
  intro F P
  let D := AppendixC.green g r v s x (hrd.trans hds)
  let w := fun u => AppendixC.green g r v d u hrd / D
  let f := fun q u => w u * F u q
  let Q := fun q => ∫ u in Set.Ici (0 : ℝ), f q u
  let R := fun q => ∫ u in Set.Iio (0 : ℝ), f q u
  have hD : 0 < D := green_pos g hg r s (hrd.trans hds) v x
  have hK (q : ℝ) : 0 < AppendixC.green g d 0 t q hdt :=
    green_pos g hg d t hdt 0 q
  -- CK supplies actual integrability of every normalized weighted profile.
  have hf (q u : ℝ) : f q u =
      (AppendixC.green g d u t q hdt * AppendixC.green g r v d u hrd) /
        (D * AppendixC.green g d 0 t q hdt) := by
    dsimp only [f, w, F]
    ring
  have hi (q : ℝ) : Integrable (f q) := by
    change Integrable (fun u => f q u)
    simp_rw [hf]
    exact (hck r v d t q hrd hdt).1.div_const _
  have hfull (q : ℝ) : (∫ u, f q u) = P q := by
    simp_rw [hf]
    rw [integral_div, ← (hck r v d t q hrd hdt).2]
  -- Assign zero once: the two half-lines form a disjoint full mixture.
  have hsplit (q : ℝ) : Q q + R q = P q := by
    have h := integral_add_compl (s := Set.Ici (0 : ℝ)) measurableSet_Ici (hi q)
    rw [Set.compl_Ici] at h
    exact h.trans (hfull q)
  have hw (u : ℝ) : 0 ≤ w u :=
    (div_pos (green_pos g hg r d hrd v u) hD).le
  have hnonneg (q u : ℝ) : 0 ≤ f q u :=
    mul_nonneg (hw u) (div_pos (green_pos g hg d t hdt u q) (hK q)).le
  have hQ (q : ℝ) : 0 ≤ Q q := integral_nonneg (hnonneg q)
  have hR (q : ℝ) : 0 ≤ R q := integral_nonneg (hnonneg q)
  -- Apply each accepted interpolation theorem only on its supported half-line.
  have right (j k l : ℝ) (hjk : j < k) (hkl : k < l) :=
    green_ratio_mixture_interpolation_right g hg d t hdt
      (volume.restrict (Set.Ici 0)) w j k l
      (Eventually.of_forall hw) (ae_restrict_mem measurableSet_Ici) hjk hkl
      ((hi j).restrict) ((hi k).restrict) ((hi l).restrict)
  have left (i j k : ℝ) (hij : i < j) (hjk : j < k) :=
    green_ratio_mixture_interpolation_left g hg d t hdt
      (volume.restrict (Set.Iio 0)) w i j k
      (Eventually.of_forall hw)
      ((ae_restrict_mem measurableSet_Iio).mono (fun _ hu => le_of_lt hu)) hij hjk
      ((hi i).restrict) ((hi j).restrict) ((hi k).restrict)
  have hr := right y z b hyz hzb
  have hl := left a y z hay hyz
  change 0 ≤ Q z - Q y ∧ (Q z - Q y) * (F (-1) z - F (-1) b) ≤
    (F (-1) y - F (-1) z) * (Q b - Q z) at hr
  change 0 ≤ R y - R z ∧ (R y - R z) * (F 1 y - F 1 a) ≤
    (F 1 z - F 1 y) * (R a - R y) at hl
  have hminus := reference_increments_pos g hg d t hdt y z hyz
  have hright := reference_increments_pos g hg d t hdt z b hzb
  have hleft := reference_increments_pos g hg d t hdt a y hay
  change 0 < F (-1) y - F (-1) z ∧ 0 < F 1 z - F 1 y at hminus
  change 0 < F (-1) z - F (-1) b ∧ 0 < F 1 b - F 1 z at hright
  change 0 < F (-1) a - F (-1) y ∧ 0 < F 1 y - F 1 a at hleft
  -- The opposite half-line contributes with the favorable sign to each bound.
  constructor
  · apply (le_div_iff₀ hright.1).mpr
    have hfirst : (P z - P y) * (F (-1) z - F (-1) b) ≤
        (Q z - Q y) * (F (-1) z - F (-1) b) := by
      apply mul_le_mul_of_nonneg_right _ hright.1.le
      linarith only [hsplit y, hsplit z, hl.1]
    have hlast : (F (-1) y - F (-1) z) * (Q b - Q z) ≤
        P b * (F (-1) y - F (-1) z) := by
      have hqb := hQ z
      have hrb := hR b
      nlinarith only [hsplit b, hqb, hrb, hminus.1]
    exact hfirst.trans (hr.2.trans hlast)
  · apply (le_div_iff₀ hleft.2).mpr
    have hfirst : (P y - P z) * (F 1 y - F 1 a) ≤
        (R y - R z) * (F 1 y - F 1 a) := by
      apply mul_le_mul_of_nonneg_right _ hleft.2.le
      linarith only [hsplit y, hsplit z, hr.1]
    have hlast : (F 1 z - F 1 y) * (R a - R y) ≤ P a * (F 1 z - F 1 y) := by
      have hry := hR y
      have hqa := hQ a
      nlinarith only [hsplit a, hry, hqa, hminus.2]
    exact hfirst.trans (hl.2.trans hlast)

private theorem rational_prefactor_eventually_bounded
    (g : GreensCDRP.NormalizedGreenFunction)
    (hg : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction g)
    (lam : ℚ) (b : ContinuousCocycle) (hlim : is_dense_green_ratio_limit g lam b)
    (s x t q : ℚ) (d : ℝ) (hdt : d < (t : ℝ)) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (hrs : -((n : ℝ) + 1) < (s : ℝ)) (hrt : -((n : ℝ) + 1) < (t : ℝ)),
      AppendixC.green g (-((n : ℝ) + 1)) ((lam : ℝ) * ((n : ℝ) + 1))
          (t : ℝ) (q : ℝ) hrt /
        (AppendixC.green g (-((n : ℝ) + 1)) ((lam : ℝ) * ((n : ℝ) + 1))
          (s : ℝ) (x : ℝ) hrs * AppendixC.green g d 0 (t : ℝ) (q : ℝ) hdt) ≤ M := by
  -- A fixed rational endpoint has a convergent ratio and hence a bounded tail.
  obtain ⟨v, hv, hvlim⟩ := hlim ((s,x),(t,q))
  let L := Real.exp (b (rationalCocycleEndpoint ((s,x),(t,q))))
  let K := AppendixC.green g d 0 (t : ℝ) (q : ℝ) hdt
  have hK : 0 < K := green_pos g hg d (t : ℝ) hdt 0 (q : ℝ)
  have hL : 0 < L := Real.exp_pos _
  refine ⟨(L + 1) / K, div_pos (by linarith only [hL]) hK, ?_⟩
  have hbound : ∀ᶠ n in atTop, v n < L + 1 :=
    hvlim.eventually (gt_mem_nhds (lt_add_one L))
  filter_upwards [hv, hbound] with n hn hbn
  intro hrs hrt
  obtain ⟨hrs', hrt', _, he⟩ := hn
  have he' : AppendixC.green g (-((n : ℝ) + 1)) ((lam : ℝ) * ((n : ℝ) + 1))
        (t : ℝ) (q : ℝ) hrt /
      (AppendixC.green g (-((n : ℝ) + 1)) ((lam : ℝ) * ((n : ℝ) + 1))
        (s : ℝ) (x : ℝ) hrs * K) = v n / K := by
    rw [he]
    ring
  change _ ≤ (L + 1) / K
  rw [he']
  exact div_le_div_of_nonneg_right hbn.le hK.le

private theorem rational_quotient_compatibility
    (g : GreensCDRP.NormalizedGreenFunction) (lam : ℚ) (b : ContinuousCocycle)
    (hlim : is_dense_green_ratio_limit g lam b) (s x t y : ℚ) :
    Real.exp (b (((0 : ℝ), 0), ((t : ℝ), (y : ℝ)))) /
      Real.exp (b (((0 : ℝ), 0), ((s : ℝ), (x : ℝ)))) =
      Real.exp (b (((s : ℝ), (x : ℝ)), ((t : ℝ), (y : ℝ)))) := by
  -- Finite quotients through the common rational reference agree on a valid tail.
  obtain ⟨v, hv, hvl⟩ := hlim (((0 : ℚ),0),(t,y))
  obtain ⟨w, hw, hwl⟩ := hlim (((0 : ℚ),0),(s,x))
  obtain ⟨u, hu, hul⟩ := hlim ((s,x),(t,y))
  have he : (fun n => v n / w n) =ᶠ[atTop] u := by
    filter_upwards [hv, hw, hu] with n hn hm hk
    obtain ⟨hr0, hrt, h0, hvn⟩ := hn
    obtain ⟨hr0', hrs, _, hwn⟩ := hm
    obtain ⟨hrs', hrt', _, hun⟩ := hk
    rw [hvn, hwn, hun]
    exact div_div_div_cancel_right₀ (ne_of_gt h0) _ _
  -- Uniqueness of limits proves compatibility; no cocycle identity is assumed.
  have hquot := hvl.div hwl (Real.exp_ne_zero _)
  have h := tendsto_nhds_unique_of_eventuallyEq hquot hul he
  simpa only [rationalCocycleEndpoint, Rat.cast_zero] using h

private theorem real_quotient_compatibility
    (g : GreensCDRP.NormalizedGreenFunction) (lam : ℚ) (b : ContinuousCocycle)
    (hlim : is_dense_green_ratio_limit g lam b) (s t : ℚ) (x y : ℝ) :
    Real.exp (b (((0 : ℝ), 0), ((t : ℝ), y))) /
      Real.exp (b (((0 : ℝ), 0), ((s : ℝ), x))) =
      Real.exp (b (((s : ℝ), x), ((t : ℝ), y))) := by
  -- Extend the rational identity in each spatial coordinate by continuity.
  have hc₁ (y : ℝ) : Continuous (fun x : ℝ =>
      Real.exp (b (((0 : ℝ), 0), ((t : ℝ), y))) /
        Real.exp (b (((0 : ℝ), 0), ((s : ℝ), x)))) := by
    apply continuous_const.div
    · exact Real.continuous_exp.comp (b.continuous.comp (by fun_prop))
    · intro x
      exact Real.exp_ne_zero _
  have hc₂ (x : ℝ) : Continuous (fun y : ℝ =>
      Real.exp (b (((0 : ℝ), 0), ((t : ℝ), y))) /
        Real.exp (b (((0 : ℝ), 0), ((s : ℝ), x)))) := by
    apply Continuous.div_const
    exact Real.continuous_exp.comp (b.continuous.comp (by fun_prop))
  have hc₃ (y : ℝ) : Continuous (fun x : ℝ =>
      Real.exp (b (((s : ℝ), x), ((t : ℝ), y)))) :=
    Real.continuous_exp.comp (b.continuous.comp (by fun_prop))
  have hc₄ (x : ℝ) : Continuous (fun y : ℝ =>
      Real.exp (b (((s : ℝ), x), ((t : ℝ), y)))) :=
    Real.continuous_exp.comp (b.continuous.comp (by fun_prop))
  have hrat (q : ℚ) : ∀ x : ℝ,
      Real.exp (b (((0 : ℝ), 0), ((t : ℝ), (q : ℝ)))) /
        Real.exp (b (((0 : ℝ), 0), ((s : ℝ), x))) =
        Real.exp (b (((s : ℝ), x), ((t : ℝ), (q : ℝ)))) := by
    have he := (Rat.denseRange_cast : DenseRange (fun r : ℚ => (r : ℝ))).equalizer
      (hc₁ q) (hc₃ q) (funext (fun p => rational_quotient_compatibility g lam b hlim s p t q))
    exact congr_fun he
  have he := (Rat.denseRange_cast : DenseRange (fun r : ℚ => (r : ℝ))).equalizer
    (hc₂ x) (hc₄ x) (funext (fun q => hrat q x))
  exact congr_fun he y

private theorem dense_limit_transfer (P : ℕ → ℝ → ℝ) (L cr cl : ℝ → ℝ)
    (a p A B : ℝ) (hap : a < p) (hL : Continuous L)
    (hr : Tendsto cr (nhds p) (nhds 0)) (hl : Tendsto cl (nhds p) (nhds 0))
    (hgrid : ∀ q : ℚ, Tendsto (fun n => P n q) atTop (nhds (L q)))
    (hinc : ∀ q : ℚ, a < (q : ℝ) → (q : ℝ) < p → ∀ᶠ n in atTop,
      P n p - P n q ≤ B * cr q ∧ P n q - P n p ≤ A * cl q) :
    Tendsto (fun n => P n p) atTop (nhds (L p)) := by
  -- Approach the real point from below by rational comparison points.
  obtain ⟨q, _, hqp, hq⟩ := Real.exists_seq_rat_strictMono_tendsto p
  have ha : ∀ᶠ k in atTop, a < (q k : ℝ) := hq.eventually (lt_mem_nhds hap)
  have hlo : Tendsto (fun k => L (q k) - A * cl (q k)) atTop (nhds (L p)) := by
    simpa only [Function.comp_def, mul_zero, sub_zero] using
      (hL.tendsto p |>.comp hq).sub ((hl.comp hq).const_mul A)
  have hup : Tendsto (fun k => L (q k) + B * cr (q k)) atTop (nhds (L p)) := by
    simpa only [Function.comp_def, mul_zero, add_zero] using
      (hL.tendsto p |>.comp hq).add ((hr.comp hq).const_mul B)
  apply tendsto_order.mpr
  constructor
  · intro l hlp
    obtain ⟨k, hak, hkl⟩ := (ha.and (hlo.eventually (lt_mem_nhds hlp))).exists
    have hn : ∀ᶠ n in atTop, l < P n (q k) - A * cl (q k) :=
      ((hgrid (q k)).sub_const _).eventually (lt_mem_nhds hkl)
    filter_upwards [hn, hinc (q k) hak (hqp k)] with n hn hi
    linarith only [hn, hi.2]
  · intro u hpu
    obtain ⟨k, hak, hku⟩ := (ha.and (hup.eventually (gt_mem_nhds hpu))).exists
    have hn : ∀ᶠ n in atTop, P n (q k) + B * cr (q k) < u :=
      ((hgrid (q k)).add_const _).eventually (gt_mem_nhds hku)
    filter_upwards [hn, hinc (q k) hak (hqp k)] with n hn hi
    linarith only [hn, hi.1]

private theorem normalized_candidate_continuous
    (g : GreensCDRP.NormalizedGreenFunction)
    (hg : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction g)
    (b : ContinuousCocycle) (d t : ℝ) (hdt : d < t) :
    Continuous (fun q => Real.exp (b (((0 : ℝ),0),(t,q))) /
      AppendixC.green g d 0 t q hdt) := by
  apply Continuous.div
  · exact Real.continuous_exp.comp (b.continuous.comp (by fun_prop))
  · exact green_continuous_space g d t hdt 0
  · exact fun q => ne_of_gt (green_pos g hg d t hdt 0 q)

private theorem normalized_rational_limit
    (g : GreensCDRP.NormalizedGreenFunction) (lam : ℚ) (b : ContinuousCocycle)
    (hlim : is_dense_green_ratio_limit g lam b)
    (d : ℝ) (hd0 : d < 0) (t q : ℚ) (hdt : d < (t : ℝ))
    (htail : ∀ᶠ n : ℕ in atTop, -((n : ℝ) + 1) < d) :
    Tendsto (fun n : ℕ => if h : -((n : ℝ) + 1) < d then
      AppendixC.green g (-((n : ℝ) + 1)) ((lam : ℝ) * ((n : ℝ) + 1))
        (t : ℝ) (q : ℝ) (h.trans hdt) /
        (AppendixC.green g (-((n : ℝ) + 1)) ((lam : ℝ) * ((n : ℝ) + 1))
          0 0 (h.trans hd0) * AppendixC.green g d 0 (t : ℝ) (q : ℝ) hdt) else 0)
      atTop (nhds (Real.exp (b (((0 : ℝ),0),((t : ℝ),(q : ℝ)))) /
        AppendixC.green g d 0 (t : ℝ) (q : ℝ) hdt)) := by
  obtain ⟨v, hv, hvl⟩ := hlim (((0 : ℚ),0),(t,q))
  simp only [rationalCocycleEndpoint, Rat.cast_zero] at hvl
  apply ((hvl.div_const (AppendixC.green g d 0 (t : ℝ) (q : ℝ) hdt))).congr'
  filter_upwards [hv, htail] with n hn hnd
  obtain ⟨_, _, _, he⟩ := hn
  rw [dite_eq_left hnd, he]
  simp only [Rat.cast_zero]
  ring

private theorem real_numerator_limit
    (g : GreensCDRP.NormalizedGreenFunction)
    (hg : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction g)
    (hck : ∀ (r v d t y : ℝ) (hrd : r < d) (hdt : d < t),
      Integrable (fun u : ℝ => AppendixC.green g d u t y hdt *
        AppendixC.green g r v d u hrd) ∧
      AppendixC.green g r v t y (hrd.trans hdt) =
        ∫ u : ℝ, AppendixC.green g d u t y hdt * AppendixC.green g r v d u hrd)
    (lam : ℚ) (b : ContinuousCocycle) (hlim : is_dense_green_ratio_limit g lam b)
    (t : ℚ) (p : ℝ) :
    ∃ v : ℕ → ℝ,
      (∀ᶠ n : ℕ in atTop, is_point_source_ratio g (-((n : ℝ) + 1))
        ((lam : ℝ) * ((n : ℝ) + 1)) 0 0 (t : ℝ) p (v n)) ∧
      Tendsto v atTop (nhds (Real.exp (b (((0 : ℝ),0),((t : ℝ),p))))) := by
  -- Fix one intermediate time, earlier than both terminal times.
  let d := min (0 : ℝ) (t : ℝ) - 1
  have hd0 : d < 0 := by dsimp only [d]; linarith only [min_le_left (0 : ℝ) (t : ℝ)]
  have hdt : d < (t : ℝ) := by dsimp only [d]; linarith only [min_le_right (0 : ℝ) (t : ℝ)]
  let r := fun n : ℕ => -((n : ℝ) + 1)
  let z := fun n : ℕ => (lam : ℝ) * ((n : ℝ) + 1)
  have htail : ∀ᶠ n in atTop, r n < d := by
    obtain ⟨N, hN⟩ := exists_nat_gt (-d)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hcast : (N : ℝ) ≤ n := by exact_mod_cast hn
    dsimp only [r]
    linarith only [hN, hcast]
  let K := fun q => AppendixC.green g d 0 (t : ℝ) q hdt
  let F := fun u q => AppendixC.green g d u (t : ℝ) q hdt / K q
  let L := fun q => Real.exp (b (((0 : ℝ),0),((t : ℝ),q))) / K q
  -- Zero before the strict-time guard only fills an irrelevant finite prefix.
  let P := fun n q => if h : r n < d then
    AppendixC.green g (r n) (z n) (t : ℝ) q (h.trans hdt) /
      (AppendixC.green g (r n) (z n) 0 0 (h.trans hd0) * K q) else 0
  have hK (q : ℝ) : 0 < K q := green_pos g hg d (t : ℝ) hdt 0 q
  have hgrid (q : ℚ) : Tendsto (fun n => P n q) atTop (nhds (L q)) := by
    exact normalized_rational_limit g lam b hlim d hd0 t q hdt htail
  have hL : Continuous L := normalized_candidate_continuous g hg b d (t : ℝ) hdt
  obtain ⟨a, hap⟩ := exists_rat_lt p
  obtain ⟨c, hpc⟩ := exists_rat_gt p
  obtain ⟨A, _, hAb⟩ := rational_prefactor_eventually_bounded g hg lam b hlim 0 0 t a d hdt
  obtain ⟨B, _, hBb⟩ := rational_prefactor_eventually_bounded g hg lam b hlim 0 0 t c d hdt
  let cr := fun q => (F (-1) q - F (-1) p) / (F (-1) p - F (-1) c)
  let cl := fun q => (F 1 p - F 1 q) / (F 1 q - F 1 a)
  have hcoef := interpolation_coefficients_tendsto_zero g hg d (t : ℝ) hdt a p c hap hpc
  have hdiag : Tendsto (fun q : ℝ => (q,p)) (nhds p) (nhds (p,p)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hr : Tendsto cr (nhds p) (nhds 0) := by
    simpa only [Function.comp_def, cr, F, K] using hcoef.1.comp hdiag
  have hl : Tendsto cl (nhds p) (nhds 0) := by
    simpa only [Function.comp_def, cl, F, K] using hcoef.2.comp hdiag
  -- Supported mixture bounds and rational prefactors provide both sides of the squeeze.
  have hinc (q : ℚ) (haq : (a : ℝ) < q) (hqp : (q : ℝ) < p) :
      ∀ᶠ n in atTop, P n p - P n q ≤ B * cr q ∧ P n q - P n p ≤ A * cl q := by
    filter_upwards [htail, hAb, hBb] with n hn hAn hBn
    have hi := physical_mixture_increment_bounds g hg hck (r n) (z n) d 0 0
      (t : ℝ) a q p c hn hd0 hdt haq hqp hpc
    simp only [Rat.cast_zero] at hAn hBn
    have hpa : P n a ≤ A := by
      simpa only [P, dite_eq_left hn, K, r, z, Rat.cast_zero] using
        hAn (hn.trans hd0) (hn.trans hdt)
    have hpb : P n c ≤ B := by
      simpa only [P, dite_eq_left hn, K, r, z, Rat.cast_zero] using
        hBn (hn.trans hd0) (hn.trans hdt)
    have hi' : P n p - P n q ≤ P n c * cr q ∧ P n q - P n p ≤ P n a * cl q := by
      simpa only [P, dite_eq_left hn, F, K, cr, cl, mul_div_assoc] using hi
    have hcr : 0 ≤ cr q := div_nonneg
      (reference_increments_pos g hg d (t : ℝ) hdt q p hqp).1.le
      (reference_increments_pos g hg d (t : ℝ) hdt p c hpc).1.le
    have hcl : 0 ≤ cl q := div_nonneg
      (reference_increments_pos g hg d (t : ℝ) hdt q p hqp).2.le
      (reference_increments_pos g hg d (t : ℝ) hdt a q haq).2.le
    exact ⟨hi'.1.trans (mul_le_mul_of_nonneg_right hpb hcr),
      hi'.2.trans (mul_le_mul_of_nonneg_right hpa hcl)⟩
  have hPlim := dense_limit_transfer P L cr cl a p A B hap hL hr hl hgrid hinc
  refine ⟨fun n => P n p * K p, ?_, ?_⟩
  · filter_upwards [htail] with n hn
    refine ⟨hn.trans hd0, hn.trans hdt, green_pos g hg _ _ _ _ _, ?_⟩
    dsimp only [P]
    rw [dite_eq_left hn]
    rw [← div_div, div_mul_cancel₀ _ (ne_of_gt (hK p))]
  · have h := hPlim.mul_const (K p)
    simpa only [L, div_mul_cancel₀ _ (ne_of_gt (hK p))] using h

/-- The CDRP dense Green ratio limit extends to real spatial endpoints at rational
terminal times (`cor:what->w`, `eq:buslimhat`, `bus-shear`, step 1). -/
theorem green_ratio_limit_real_space
    (g : GreensCDRP.NormalizedGreenFunction)
    (hg : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction g)
    (hck : ∀ (r v d t y : ℝ) (hrd : r < d) (hdt : d < t),
      Integrable (fun u : ℝ =>
        AppendixC.green g d u t y hdt * AppendixC.green g r v d u hrd) ∧
      AppendixC.green g r v t y (hrd.trans hdt) =
        ∫ u : ℝ, AppendixC.green g d u t y hdt * AppendixC.green g r v d u hrd)
    (lam : ℚ) (b : ContinuousCocycle)
    (hlim : is_dense_green_ratio_limit g lam b) :
    ∀ (s t : ℚ) (x y : ℝ), ∃ v : ℕ → ℝ,
      (∀ᶠ n : ℕ in atTop,
        is_point_source_ratio g (-((n : ℝ) + 1))
          ((lam : ℝ) * ((n : ℝ) + 1)) (s : ℝ) x (t : ℝ) y (v n)) ∧
      Tendsto v atTop (nhds (Real.exp (b (((s : ℝ), x), ((t : ℝ), y))))) := by
  intro s t x y
  -- Normalize both endpoints by the same rational reference (0,0).
  obtain ⟨v, hv, hvl⟩ := real_numerator_limit g hg hck lam b hlim t y
  obtain ⟨w, hw, hwl⟩ := real_numerator_limit g hg hck lam b hlim s x
  refine ⟨fun n => v n / w n, ?_, ?_⟩
  · filter_upwards [hv, hw] with n hn hm
    obtain ⟨hr0, hrt, h0, hvn⟩ := hn
    obtain ⟨hr0', hrs, _, hwn⟩ := hm
    refine ⟨hrs, hrt, green_pos g hg _ _ _ _ _, ?_⟩
    rw [hvn, hwn]
    exact div_div_div_cancel_right₀ (ne_of_gt h0) _ _
  · have h := hvl.div hwl (Real.exp_ne_zero _)
    rw [real_quotient_compatibility g lam b hlim s t x y] at h
    exact h

end KPZErgodicity

end
