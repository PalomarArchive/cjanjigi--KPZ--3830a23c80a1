module

public import KPZErgodicity.Main.Busemann.GreenRatioError
public import GreensCDRP.Frozen.KMG.StrictTotalPositivity
public import GreensCDRP.Frozen.InitialConditions.GreenFunctionChapmanKolmogorov
public import KPZErgodicity.Frozen.AppendixC.Green
public import Mathlib.Order.Fin.Tuple

/-! Green kernel transfer for `cor:what->w` and `bus-shear`, step 3. -/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace KPZErgodicity

-- Rank one supplies positivity of every physical kernel.
private theorem shear_green_pos (g : GreensCDRP.NormalizedGreenFunction)
    (hg : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction g)
    (s t : ℝ) (hst : s < t) (u x : ℝ) :
    0 < AppendixC.green g s u t x hst := by
  have h := hg 1 (by decide) s t hst 1 (fun _ => x) (fun _ => u)
    (by intro i j hij; have he : i = j := Subsingleton.elim _ _
        exact (ne_of_lt hij he).elim)
    (by intro i j hij; have he : i = j := Subsingleton.elim _ _
        exact (ne_of_lt hij he).elim)
  change 0 < Matrix.det (Matrix.of (fun (_ : Fin 1) (_ : Fin 1) =>
    AppendixC.green g s u t x hst)) at h
  rw [Matrix.det_fin_one] at h
  exact h

-- Rank two supplies the strict crossing inequality.
private theorem shear_green_minor (g : GreensCDRP.NormalizedGreenFunction)
    (hg : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction g)
    (s t : ℝ) (hst : s < t) (u v x y : ℝ) (huv : u < v) (hxy : x < y) :
    AppendixC.green g s u t y hst * AppendixC.green g s v t x hst <
      AppendixC.green g s u t x hst * AppendixC.green g s v t y hst := by
  have h := hg 2 (by decide) s t hst 1 ![x,y] ![u,v]
    (strictMono_vecEmpty.vecCons hxy) (strictMono_vecEmpty.vecCons huv)
  change 0 < Matrix.det (Matrix.of (fun (i j : Fin 2) =>
    AppendixC.green g s (![u,v] i) t (![x,y] j) hst)) at h
  rw [Matrix.det_fin_two] at h
  change 0 < AppendixC.green g s u t x hst * AppendixC.green g s v t y hst -
    AppendixC.green g s u t y hst * AppendixC.green g s v t x hst at h
  exact sub_pos.mp h

-- Rank two makes the ratio for two ordered sources strictly increasing.
private theorem shear_green_ratio_strictMono (g : GreensCDRP.NormalizedGreenFunction)
    (hg : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction g)
    (s t : ℝ) (hst : s < t) (u v : ℝ) (huv : u < v) :
    StrictMono (fun x => AppendixC.green g s v t x hst /
      AppendixC.green g s u t x hst) := by
  intro x y hxy
  apply (div_lt_div_iff₀ (shear_green_pos g hg s t hst u x)
    (shear_green_pos g hg s t hst u y)).2
  have h := shear_green_minor g hg s t hst u v x y huv hxy
  nlinarith only [h]

-- Chapman–Kolmogorov gives the normalized weighted integral.
private theorem shear_normalized_integral (g : GreensCDRP.NormalizedGreenFunction)
    (hck : ∀ (r v d t y : ℝ) (hrd : r < d) (hdt : d < t),
      Integrable (fun u : ℝ => AppendixC.green g d u t y hdt *
        AppendixC.green g r v d u hrd) ∧
      AppendixC.green g r v t y (hrd.trans hdt) =
        ∫ u : ℝ, AppendixC.green g d u t y hdt *
          AppendixC.green g r v d u hrd)
    (r v s t x y : ℝ) (hrs : r < s) (hst : s < t) :
    Integrable (fun u : ℝ => AppendixC.green g s u t y hst *
      (AppendixC.green g r v s u hrs / AppendixC.green g r v s x hrs)) ∧
    (∫ u : ℝ, AppendixC.green g s u t y hst *
      (AppendixC.green g r v s u hrs / AppendixC.green g r v s x hrs)) =
      AppendixC.green g r v t y (hrs.trans hst) / AppendixC.green g r v s x hrs := by
  obtain ⟨hi, he⟩ := hck r v s t y hrs hst
  constructor
  · simpa only [mul_div_assoc] using hi.div_const (AppendixC.green g r v s x hrs)
  · simp only [← mul_div_assoc, integral_div, ← he]

-- Crossing orders normalized profiles on either side of their common base point.
private theorem shear_profile_crossing (g : GreensCDRP.NormalizedGreenFunction)
    (hg : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction g)
    (r s z w x u : ℝ) (hrs : r < s) (hzw : z ≤ w) :
    (x ≤ u → AppendixC.green g r z s u hrs / AppendixC.green g r z s x hrs ≤
      AppendixC.green g r w s u hrs / AppendixC.green g r w s x hrs) ∧
    (u ≤ x → AppendixC.green g r w s u hrs / AppendixC.green g r w s x hrs ≤
      AppendixC.green g r z s u hrs / AppendixC.green g r z s x hrs) := by
  rcases hzw.eq_or_lt with rfl | hzw
  · exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  constructor
  · intro hxu
    rcases hxu.eq_or_lt with rfl | hxu
    · simp only [div_self (ne_of_gt (shear_green_pos g hg r s hrs z x)),
        div_self (ne_of_gt (shear_green_pos g hg r s hrs w x)), le_refl]
    · apply (div_le_div_iff₀ (shear_green_pos g hg r s hrs z x)
        (shear_green_pos g hg r s hrs w x)).2
      have h := shear_green_minor g hg r s hrs z w x u hzw hxu
      nlinarith only [h]
  · intro hux
    rcases hux.eq_or_lt with rfl | hux
    · simp only [div_self (ne_of_gt (shear_green_pos g hg r s hrs z u)),
        div_self (ne_of_gt (shear_green_pos g hg r s hrs w u)), le_refl]
    · apply (div_le_div_iff₀ (shear_green_pos g hg r s hrs w x)
        (shear_green_pos g hg r s hrs z x)).2
      have h := shear_green_minor g hg r s hrs z w u x hzw hux
      nlinarith only [h]

-- Crossing with ordered terminal points makes the kernel quotient increasing.
private theorem shear_terminal_ratio_strictMono (g : GreensCDRP.NormalizedGreenFunction)
    (hg : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction g)
    (s t y : ℝ) (hst : s < t) :
    StrictMono (fun u => AppendixC.green g s u t (y + 1) hst /
      AppendixC.green g s u t y hst) := by
  intro u v huv
  apply (div_lt_div_iff₀ (shear_green_pos g hg s t hst u y)
    (shear_green_pos g hg s t hst v y)).2
  have h := shear_green_minor g hg s t hst u v y (y + 1) huv (by linarith)
  nlinarith only [h]

-- A strictly increasing quotient has a fixed positive gap outside the base interval.
private theorem shear_exterior_gap (q : ℝ → ℝ) (hq : StrictMono q) (x : ℝ) :
    ∃ δ > 0, ∀ u ∉ Set.Icc (x - 1) (x + 1), δ ≤ |q u - q x| := by
  let δ := min (q x - q (x - 1)) (q (x + 1) - q x)
  have hleft : q (x - 1) < q x := hq (by linarith)
  have hright : q x < q (x + 1) := hq (by linarith)
  refine ⟨δ, lt_min (sub_pos.mpr hleft) (sub_pos.mpr hright), ?_⟩
  intro u hu
  have hu' : u < x - 1 ∨ x + 1 < u := by
    simpa only [Set.mem_Icc, not_and_or, not_le] using hu
  rcases hu' with hu | hu
  · have hqu := hq.monotone (le_of_lt hu)
    have hδ : δ ≤ q x - q (x - 1) := min_le_left _ _
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hqu := hq.monotone (le_of_lt hu)
    have hδ : δ ≤ q (x + 1) - q x := min_le_right _ _
    rw [abs_of_nonneg (by linarith)]
    linarith

-- Expand the signed difference into four CK-weighted profile integrals.
private theorem shear_signed_integral (K J L H : ℝ → ℝ) (q₀ : ℝ)
    (hKL : Integrable (fun u => K u * L u))
    (hKH : Integrable (fun u => K u * H u))
    (hJL : Integrable (fun u => J u * L u))
    (hJH : Integrable (fun u => J u * H u)) :
    Integrable (fun u => (J u - q₀ * K u) * (H u - L u)) ∧
      (∫ u, (J u - q₀ * K u) * (H u - L u)) =
        ((∫ u, J u * H u) - ∫ u, J u * L u) -
          q₀ * ((∫ u, K u * H u) - ∫ u, K u * L u) := by
  have hf : (fun u => (J u - q₀ * K u) * (H u - L u)) =
      (fun u => (J u * H u - J u * L u) - q₀ * (K u * H u - K u * L u)) := by
    funext u
    ring
  rw [hf]
  constructor
  · exact (hJH.sub hJL).sub ((hKH.sub hKL).const_mul q₀)
  · have h₁ := integral_sub (hJH.sub hJL) ((hKH.sub hKL).const_mul q₀)
    have h₂ := integral_sub hJH hJL
    have h₃ := integral_sub hKH hKL
    simp only [Pi.sub_apply, integral_const_mul] at h₁ h₂ h₃
    rw [h₁, h₂, h₃]

-- The absolute error is integrable because it is the absolute value of a CK difference.
private theorem shear_error_integrable (K L M : ℝ → ℝ) (hK : ∀ u, 0 ≤ K u)
    (hKL : Integrable (fun u => K u * L u))
    (hKM : Integrable (fun u => K u * M u)) :
    Integrable (fun u => K u * |M u - L u|) := by
  have h := (hKM.sub hKL).abs
  have he : (fun u => |(K u * M u) - K u * L u|) =
      (fun u => K u * |M u - L u|) := by
    funext u
    rw [← mul_sub, abs_mul, abs_of_nonneg (hK u)]
  exact he ▸ h

-- The upper-to-lower normalized profile ratio is monotone in terminal space.
private theorem shear_profile_ratio_monotone (g : GreensCDRP.NormalizedGreenFunction)
    (hg : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction g)
    (r s z w x : ℝ) (hrs : r < s) (hzw : z ≤ w) :
    Monotone (fun u =>
      (AppendixC.green g r w s u hrs / AppendixC.green g r w s x hrs) /
      (AppendixC.green g r z s u hrs / AppendixC.green g r z s x hrs)) := by
  rcases hzw.eq_or_lt with rfl | hzw
  · intro a b hab
    have ha : AppendixC.green g r z s a hrs / AppendixC.green g r z s x hrs ≠ 0 :=
      ne_of_gt (div_pos (shear_green_pos g hg r s hrs z a)
        (shear_green_pos g hg r s hrs z x))
    have hb : AppendixC.green g r z s b hrs / AppendixC.green g r z s x hrs ≠ 0 :=
      ne_of_gt (div_pos (shear_green_pos g hg r s hrs z b)
        (shear_green_pos g hg r s hrs z x))
    simp only [div_self ha, div_self hb, le_refl]
  · intro a b hab
    have hm := (shear_green_ratio_strictMono g hg r s hrs z w hzw).monotone hab
    have hc : 0 ≤ AppendixC.green g r z s x hrs / AppendixC.green g r w s x hrs :=
      le_of_lt (div_pos (shear_green_pos g hg r s hrs z x)
        (shear_green_pos g hg r s hrs w x))
    have he (u : ℝ) :
        (AppendixC.green g r w s u hrs / AppendixC.green g r w s x hrs) /
        (AppendixC.green g r z s u hrs / AppendixC.green g r z s x hrs) =
        (AppendixC.green g r w s u hrs / AppendixC.green g r z s u hrs) *
        (AppendixC.green g r z s x hrs / AppendixC.green g r w s x hrs) := by
      field_simp
    dsimp only
    rw [he a, he b]
    exact mul_le_mul_of_nonneg_right hm hc

-- The intermediate profile lies in the absolute bracket with the correct sign.
private theorem shear_bracket_orientation (l m h q q₀ : ℝ)
    (horder : (l ≤ m ∧ m ≤ h ∧ q₀ ≤ q) ∨
      (h ≤ m ∧ m ≤ l ∧ q ≤ q₀)) :
    |m - l| ≤ |h - l| ∧ 0 ≤ (q - q₀) * (h - l) := by
  rcases horder with ⟨hlm, hmh, hq⟩ | ⟨hhm, hml, hq⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hlm), abs_of_nonneg (by linarith)]
    exact ⟨by linarith, mul_nonneg (sub_nonneg.mpr hq) (by linarith)⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr hml), abs_of_nonpos (by linarith)]
    exact ⟨by linarith, mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hq) (by linarith)⟩


/-- The Green-kernel bracket transfers unequal-time limits in step 3 of
`cor:what->w` and `bus-shear`. -/
theorem green_shear_bracket_transfer
    (g : GreensCDRP.NormalizedGreenFunction)
    (hg : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction g)
    (hck : ∀ (r v d t y : ℝ) (hrd : r < d) (hdt : d < t),
      MeasureTheory.Integrable (fun u : ℝ =>
        AppendixC.green g d u t y hdt * AppendixC.green g r v d u hrd) ∧
      AppendixC.green g r v t y (hrd.trans hdt) =
        ∫ u : ℝ, AppendixC.green g d u t y hdt *
          AppendixC.green g r v d u hrd)
    (s t x y : ℝ) (hst : s < t)
    (a lo mid hi : ℕ → ℝ)
    (ha : ∀ n, a n < s)
    (hlm : ∀ n, lo n ≤ mid n) (hmh : ∀ n, mid n ≤ hi n)
    (Aminus Aplus T U : ℝ) (hAminus : 0 < Aminus) (hAplus : 0 < Aplus) :
    let D := fun n z => AppendixC.green g (a n) z s x (ha n)
    let P := fun n z u => AppendixC.green g (a n) z s u (ha n) / D n z
    let Q := fun n z v =>
      AppendixC.green g (a n) z t v ((ha n).trans hst) / D n z
    Tendsto (fun n => P n (lo n) (x - 1)) atTop (nhds Aminus) →
    Tendsto (fun n => P n (hi n) (x - 1)) atTop (nhds Aminus) →
    Tendsto (fun n => P n (lo n) (x + 1)) atTop (nhds Aplus) →
    Tendsto (fun n => P n (hi n) (x + 1)) atTop (nhds Aplus) →
    Tendsto (fun n => Q n (lo n) y) atTop (nhds T) →
    Tendsto (fun n => Q n (hi n) y) atTop (nhds T) →
    Tendsto (fun n => Q n (lo n) (y + 1)) atTop (nhds U) →
    Tendsto (fun n => Q n (hi n) (y + 1)) atTop (nhds U) →
    Tendsto (fun n => Q n (mid n) y) atTop (nhds T) := by
  dsimp only
  intro hLminus hHminus hLplus hHplus hLT hHT hLU hHU
  let P := fun n z u => AppendixC.green g (a n) z s u (ha n) /
    AppendixC.green g (a n) z s x (ha n)
  let Q := fun n z v => AppendixC.green g (a n) z t v ((ha n).trans hst) /
    AppendixC.green g (a n) z s x (ha n)
  let L := fun n u => P n (lo n) u
  let M := fun n u => P n (mid n) u
  let H := fun n u => P n (hi n) u
  let K := fun u => AppendixC.green g s u t y hst
  let J := fun u => AppendixC.green g s u t (y + 1) hst
  let q := fun u => J u / K u
  let q₀ := q x
  -- Positivity and crossing provide the oriented bracket and the exterior gap.
  have hK : ∀ u, 0 < K u := fun u => shear_green_pos g hg s t hst u y
  have hP : ∀ n z u, 0 < P n z u := fun n z u =>
    div_pos (shear_green_pos g hg (a n) s (ha n) z u)
      (shear_green_pos g hg (a n) s (ha n) z x)
  have hq : StrictMono q := shear_terminal_ratio_strictMono g hg s t y hst
  obtain ⟨δ, hδ, hgap⟩ := shear_exterior_gap q hq x
  have hnorm (n : ℕ) (z v : ℝ) :
      Integrable (fun u => AppendixC.green g s u t v hst * P n z u) ∧
      (∫ u, AppendixC.green g s u t v hst * P n z u) = Q n z v :=
    shear_normalized_integral g hck (a n) z s t x v (ha n) hst
  have hcross (n : ℕ) (u : ℝ) :
      |M n u - L n u| ≤ |H n u - L n u| ∧
        0 ≤ (q u - q₀) * (H n u - L n u) := by
    have h₁ := shear_profile_crossing g hg (a n) s (lo n) (mid n) x u (ha n) (hlm n)
    have h₂ := shear_profile_crossing g hg (a n) s (mid n) (hi n) x u (ha n) (hmh n)
    apply shear_bracket_orientation
    rcases le_total x u with hxu | hux
    · exact Or.inl ⟨h₁.1 hxu, h₂.1 hxu, hq.monotone hxu⟩
    · exact Or.inr ⟨h₂.2 hux, h₁.2 hux, hq.monotone hux⟩
  -- The outer spatial limits control the two endpoint ratio errors.
  let ε := fun n => max |H n (x - 1) / L n (x - 1) - 1|
    |H n (x + 1) / L n (x + 1) - 1|
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    have hm : Tendsto (fun n => |H n (x - 1) / L n (x - 1) - 1|) atTop (𝓝 0) := by
      simpa only [div_self (ne_of_gt hAminus), sub_self, abs_zero, Pi.div_apply, Pi.sub_apply] using
        ((hHminus.div hLminus (ne_of_gt hAminus)).sub (tendsto_const_nhds (x := (1 : ℝ)))).abs
    have hp : Tendsto (fun n => |H n (x + 1) / L n (x + 1) - 1|) atTop (𝓝 0) := by
      simpa only [div_self (ne_of_gt hAplus), sub_self, abs_zero, Pi.div_apply, Pi.sub_apply] using
        ((hHplus.div hLplus (ne_of_gt hAplus)).sub (tendsto_const_nhds (x := (1 : ℝ)))).abs
    simpa only [max_self] using hm.max hp
  -- Chapman–Kolmogorov turns the signed integral into terminal differences.
  have hD (n : ℕ) :
      Integrable (fun u => (J u - q₀ * K u) * (H n u - L n u)) ∧
      (∫ u, (J u - q₀ * K u) * (H n u - L n u)) =
        (Q n (hi n) (y + 1) - Q n (lo n) (y + 1)) -
          q₀ * (Q n (hi n) y - Q n (lo n) y) := by
    have h := shear_signed_integral K J (L n) (H n) q₀
      (hnorm n (lo n) y).1 (hnorm n (hi n) y).1
      (hnorm n (lo n) (y + 1)).1 (hnorm n (hi n) (y + 1)).1
    rw [(hnorm n (hi n) (y + 1)).2, (hnorm n (lo n) (y + 1)).2,
      (hnorm n (hi n) y).2, (hnorm n (lo n) y).2] at h
    exact h
  have hDlim : Tendsto (fun n => ∫ u, (J u - q₀ * K u) * (H n u - L n u))
      atTop (𝓝 0) := by
    have hlim := (hHU.sub hLU).sub ((tendsto_const_nhds (x := q₀)).mul (hHT.sub hLT))
    simp only [sub_self, mul_zero] at hlim
    exact hlim.congr' (Filter.Eventually.of_forall fun n => (hD n).2.symm)
  -- Restrict to a tail on which the base integral is bounded.
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hLT.eventually (eventually_lt_nhds (show T < T + 1 by linarith)))
  have htail : Tendsto (fun n : ℕ => n + N) atTop atTop := tendsto_atTop_mono' atTop (Filter.Eventually.of_forall (fun n => Nat.le_add_right n N)) tendsto_id
  have herrlim : Tendsto (fun n => ∫ u, K u * |M (n + N) u - L (n + N) u|)
      atTop (𝓝 0) := by
    apply green_ratio_integrated_error_tendsto_zero volume (x - 1) (x + 1) q₀ δ (T + 1)
      (by linarith) hδ (fun n => ε (n + N)) (fun _ => K) (fun _ => J) (fun _ => q)
      (fun n => L (n + N)) (fun n => M (n + N)) (fun n => H (n + N))
    · intro n; exact le_max_of_le_left (abs_nonneg _)
    · intro n u hu; exact hP _ _ _
    · intro n; exact (shear_profile_ratio_monotone g hg (a (n + N)) s
        (lo (n + N)) (hi (n + N)) x (ha (n + N))
        ((hlm (n + N)).trans (hmh (n + N)))).monotoneOn _
    · intro n; exact le_max_left _ _
    · intro n; exact le_max_right _ _
    · intro n; exact Filter.Eventually.of_forall fun u => (hcross (n + N) u).1
    · intro n; exact Filter.Eventually.of_forall fun u => le_of_lt (hK u)
    · intro n; exact Filter.Eventually.of_forall fun u => mul_nonneg (le_of_lt (hK u)) (le_of_lt (hP _ _ _))
    · intro n; exact Filter.Eventually.of_forall fun u => by dsimp [q]; exact (div_mul_cancel₀ (J u) (ne_of_gt (hK u))).symm
    · intro n; exact Filter.Eventually.of_forall fun u => (hcross (n + N) u).2
    · intro n; exact ae_restrict_of_forall_mem measurableSet_Icc.compl (fun u hu => hgap u hu)
    · intro n; exact shear_error_integrable K (L (n + N)) (M (n + N))
        (fun u => le_of_lt (hK u)) (hnorm _ _ y).1 (hnorm _ _ y).1
    · intro n; exact (hnorm _ _ y).1
    · intro n; exact (hD _).1
    · intro n; rw [(hnorm _ _ y).2]; exact le_of_lt (hN _ (Nat.le_add_left N n))
    · exact hεlim.comp htail
    · exact hDlim.comp htail
  -- Integrate the bracket error and restore the original sequence.
  have hdiff (n : ℕ) :
      |Q n (mid n) y - Q n (lo n) y| ≤ ∫ u, K u * |M n u - L n u| := by
    have he : (∫ u, K u * (M n u - L n u)) = Q n (mid n) y - Q n (lo n) y := by
      have hf : (fun u => K u * (M n u - L n u)) =
          (fun u => K u * M n u - K u * L n u) := by funext u; ring
      rw [hf, integral_sub (hnorm n (mid n) y).1 (hnorm n (lo n) y).1,
        (hnorm n (mid n) y).2, (hnorm n (lo n) y).2]
    rw [← he]
    calc
      |∫ u, K u * (M n u - L n u)| ≤ ∫ u, ‖K u * (M n u - L n u)‖ := by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun u => K u * (M n u - L n u))
      _ = ∫ u, K u * |M n u - L n u| := by
        congr 1; funext u; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hK u)]
  have hdiffLim : Tendsto (fun n => Q (n + N) (mid (n + N)) y - Q (n + N) (lo (n + N)) y)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm
    · intro n; simpa only [Real.norm_eq_abs] using hdiff (n + N)
    · exact herrlim
  have hmid := hdiffLim.add (hLT.comp htail)
  simp only [zero_add] at hmid
  apply (tendsto_add_atTop_iff_nat N).1
  convert hmid using 1
  funext n
  change Q (n + N) (mid (n + N)) y =
    Q (n + N) (mid (n + N)) y - Q (n + N) (lo (n + N)) y + Q (n + N) (lo (n + N)) y
  exact (sub_add_cancel _ _).symm

end KPZErgodicity
