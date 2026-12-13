module

public import KPZHorizon.OCY.PoissonWeighted
public import KPZHorizon.OCY.PoissonHeat
public import PathLaws.Measure.Scheffe

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace KPZHorizon

/-- H `lem:L1conv_bd`, KH-E51: the Poisson kernel vanishes strictly above the cutoff. -/
theorem boundary_pN_eq_zero (N : ℕ+) (t y x : ℝ)
    (hx : t * Real.sqrt (N : ℝ) + y < x) : pN N t y 0 x = 0 := by
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ N by positivity)
  have hneg := mul_neg_of_pos_of_neg (by positivity : 0 < Real.sqrt (N : ℝ))
    (sub_neg.mpr hx)
  have hL : (t - 0) * (N : ℝ) + Real.sqrt (N : ℝ) * (y - x) < 0 := by
    nlinarith only [hneg, congrArg (fun z : ℝ => t * z) hsq]
  unfold pN PathLaws.Poisson.q
  rw [dite_eq_right (fun h => (not_le_of_gt hL) h.2), mul_zero]

/-- H `lem:L1conv_bd`, KH-E51: weighted Poisson densities converge in whole-line L1,
with eventual integrability and the original two endpoint floors. -/
theorem boundary_weighted_poisson_mass (t y α : ℝ) (ht : 0 < t) (hα : 0 < α) :
    Integrable (fun x : ℝ => Real.exp (α * |x|) * GreensCDRP.heat t (y - x)) ∧
    (∀ᶠ N : ℕ+ in atTop,
      Integrable (fun x : ℝ => Real.exp (α * |x|) * pN N t y 0 x)) ∧
    Tendsto (fun N : ℕ+ => ∫ x : ℝ,
      Real.exp (α * |x|) * |pN N t y 0 x - GreensCDRP.heat t (y - x)|)
      atTop (𝓝 0) := by
  classical
  let f (N : ℕ+) (x : ℝ) := Real.exp (α * |x|) * pN N t y 0 x
  let g (x : ℝ) := Real.exp (α * |x|) * GreensCDRP.heat t (y - x)
  -- Extend the cutoff integrals by zero, using the negative-gap branch of q.
  have hz (N : ℕ+) (x : ℝ) (hx : x ∉ Iic (t * Real.sqrt (N : ℝ) + y)) :
      f N x = 0 := by
    dsimp [f]; rw [boundary_pN_eq_zero N t y x (lt_of_not_ge hx), mul_zero]
  have he (N : ℕ+) : (Iic (t * Real.sqrt (N : ℝ) + y)).indicator (f N) = f N := by
    ext x
    by_cases hx : x ∈ Iic (t * Real.sqrt (N : ℝ) + y)
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, hz N x hx]
  have hmass := PoissonWeighted.integral_exp_abs_mul_pN_pow_tendsto_impl t y α ht hα 1 le_rfl
  simp only [pow_one] at hmass
  have hi : ∀ᶠ N in atTop, Integrable (f N) := by
    filter_upwards [hmass.2.1] with N h
    exact h.2.integrable_of_forall_notMem_eq_zero (hz N)
  have hm : Tendsto (fun N => ∫ x, f N x) atTop (𝓝 (∫ x, g x)) := by
    have hh : Tendsto (fun N : ℕ+ => ∫ x in Iic (t * Real.sqrt (N : ℝ) + y), f N x) atTop (𝓝 (∫ x, g x)) := hmass.2.2
    simpa only [← integral_indicator measurableSet_Iic, he] using hh
  have hfp (N : ℕ+) (x : ℝ) : 0 ≤ f N x := by
    dsimp [f, pN, PathLaws.Poisson.q]
    split <;> positivity
  have hgp (x : ℝ) : 0 ≤ g x := by
    dsimp [g, GreensCDRP.heat]
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (by positivity)
      (indicator_nonneg (fun _ _ => zero_le_one) _))
  -- Replace the finitely many nonintegrable terms, and reindex by natural numbers.
  let F (N : ℕ+) := if Integrable (f N) then f N else g
  have hFe : F =ᶠ[atTop] f := hi.mono fun N h => ite_eq_left h
  have hFi (N : ℕ+) : Integrable (F N) := by
    dsimp [F]; split
    · assumption
    · exact hmass.1
  have hFp (N : ℕ+) (x : ℝ) : 0 ≤ F N x := by
    dsimp [F]; split
    · exact hfp N x
    · exact hgp x
  have hidx : Tendsto Nat.toPNat' atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b : ℕ)] with n hn
    have hn0 : 0 < n := lt_of_lt_of_le b.pos hn
    change (b : ℕ) ≤ (n.toPNat' : ℕ)
    rwa [PNat.toPNat'_coe hn0]
  have hpt (x : ℝ) : Tendsto (fun N => F N x) atTop (𝓝 (g x)) := by
    have h := (PoissonHeat.pN_tendsto_heat_impl 0 x t y ht).const_mul (Real.exp (α * |x|))
    simp only [sub_zero] at h
    exact h.congr' (hFe.mono fun N hN => (congrFun hN x).symm)
  have hFm : Tendsto (fun N => ∫ x, F N x) atTop (𝓝 (∫ x, g x)) :=
    hm.congr' (hFe.mono fun N hN => congrArg (fun k : ℝ → ℝ => ∫ x, k x) hN.symm)
  have hs := PathLaws.tendsto_integral_abs_sub_of_ae_tendsto_of_integral_tendsto
    volume (fun n => F n.toPNat') g (fun n => hFi _) hmass.1
    (fun n => Eventually.of_forall (hFp _)) (Eventually.of_forall hgp)
    (Eventually.of_forall fun x => (hpt x).comp hidx) (hFm.comp hidx)
  have hback := hs.2.comp tendsto_PNat_val_atTop_atTop
  simp only [Function.comp_def, PNat.coe_toPNat'] at hback
  refine ⟨hmass.1, hi, ?_⟩
  apply hback.congr'
  filter_upwards [hFe] with N hN
  rw [hN]
  congr 1
  ext x
  dsimp [f, g]
  rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]

end KPZHorizon
