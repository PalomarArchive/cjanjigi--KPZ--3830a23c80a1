module

public import KPZErgodicity.Main.Busemann.BrownianStartExitTilt
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace KPZErgodicity

/-- A finite family of sequences converging in measure admits one almost-everywhere
convergent subsequence. This is the finite-family step in the Brownian exit decay
run record, used with `brownian_start_exit_tilt_bounds` and
`brownian_exit_partition_certificates`. Mathlib’s subsequence theorem requires neither
finite measure nor measurability of the individual functions. -/
theorem brownian_exit_finite_subsequence {Ω I : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [Finite I] (f : I → ℕ → Ω → ℝ) (ρ : I → ℝ)
    (h : ∀ i, TendstoInMeasure P (f i) atTop (fun _ => ρ i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ ω ∂P, ∀ i, Tendsto (fun n => f i (φ n) ω) atTop (𝓝 (ρ i)) := by
  classical
  let : Fintype I := Fintype.ofFinite I
  have aux (s : Finset I) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ ω ∂P, ∀ i ∈ s, Tendsto (fun n => f i (φ n) ω) atTop (𝓝 (ρ i)) := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨id, strictMono_id, Filter.Eventually.of_forall (by simp)⟩
    | @insert i s hi ih =>
      obtain ⟨φ, hφ, hφae⟩ := ih
      -- Extract for the next coordinate and compose with the preceding subsequence.
      have hcomp : TendstoInMeasure P (fun n => f i (φ n)) atTop (fun _ => ρ i) :=
        fun ε hε => (h i ε hε).comp hφ.tendsto_atTop
      obtain ⟨ψ, hψ, hψae⟩ := hcomp.exists_seq_tendsto_ae
      refine ⟨φ ∘ ψ, hφ.comp hψ, ?_⟩
      filter_upwards [hφae, hψae] with ω hω hωi
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hωi
      · exact (hω j hj).comp hψ.tendsto_atTop
  obtain ⟨φ, hφ, hφae⟩ := aux Finset.univ
  exact ⟨φ, hφ, hφae.mono (fun _ hω i => hω i (Finset.mem_univ i))⟩


private theorem exit_log_ratio_bound (d p q : ℕ → ℝ) (k ρp ρq : ℝ)
    (hd : ∀ n, 0 < d n) (hp : ∀ n, 0 < p n) (hq : ∀ n, 0 < q n)
    (hp_lim : Tendsto (fun n => Real.log (p n) / d n) atTop (𝓝 ρp))
    (hq_lim : Tendsto (fun n => Real.log (q n) / d n) atTop (𝓝 ρq))
    (hgap : ρq - ρp < k) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      Real.exp (-k * d n) * q n / p n ≤ Real.exp (-c * d n) := by
  -- Reserve half of the strict rate gap for exponential decay.
  let c := (k - (ρq - ρp)) / 2
  have hc : 0 < c := by dsimp [c]; linarith
  have hlim : Tendsto (fun n => Real.log (q n) / d n - Real.log (p n) / d n)
      atTop (𝓝 (ρq - ρp)) := hq_lim.sub hp_lim
  have hevent : ∀ᶠ n in atTop,
      Real.log (q n) / d n - Real.log (p n) / d n < k - c :=
    (tendsto_order.mp hlim).2 _ (by dsimp [c]; linarith)
  refine ⟨c, hc, ?_⟩
  filter_upwards [hevent] with n hn
  have hmul := (div_lt_iff₀ (hd n)).mp (show
      (Real.log (q n) - Real.log (p n)) / d n < k - c by
        rw [sub_div]; exact hn)
  -- Rewrite the positive partition ratio using logarithms.
  have hexp : Real.exp (-k * d n) * q n / p n =
      Real.exp (-k * d n + Real.log (q n) - Real.log (p n)) := by
    rw [Real.exp_sub, Real.exp_add, Real.exp_log (hq n), Real.exp_log (hp n)]
  rw [hexp]
  apply Real.exp_le_exp.mpr
  nlinarith


/-- The exact closed Brownian-start tails have simultaneous exponential bounds
under strict log-rate gaps. The tilt comparison is `brownian_start_exit_tilt_bounds`
and positivity and integrability are `brownian_exit_partition_certificates`, as
in the Brownian exit decay run record. -/
theorem brownian_start_exit_tail_decay
    (z : ℕ → GreensCDRP.NormalizedGreenFunction) (B : ℕ → C(ℝ, ℝ))
    (S t x d : ℕ → ℝ) (hst : ∀ n, S n < t n)
    (u₀ um up : ℕ → BrownianStartSolution) (a δ ℓ r ρ₀ ρm ρp : ℝ)
    (hd : ∀ n, 0 < d n)
    (hz : ∀ n, GreensCDRP.HasStrictlyTotallyPositiveGreenFunction (z n))
    (hδ : 0 < δ)
    (h₀ : ∀ n, is_brownian_start_solution (z n) (B n) a (S n) (u₀ n))
    (hm : ∀ n, is_brownian_start_solution (z n) (B n) (a - δ) (S n) (um n))
    (hp : ∀ n, is_brownian_start_solution (z n) (B n) (a + δ) (S n) (up n))
    (hlim₀ : Tendsto (fun n => Real.log (brownianStartValue (S n) (u₀ n) (t n)
      (hst n).le (x n)) / d n) atTop (𝓝 ρ₀))
    (hlimm : Tendsto (fun n => Real.log (brownianStartValue (S n) (um n) (t n)
      (hst n).le (x n)) / d n) atTop (𝓝 ρm))
    (hlimp : Tendsto (fun n => Real.log (brownianStartValue (S n) (up n) (t n)
      (hst n).le (x n)) / d n) atTop (𝓝 ρp))
    (hgapr : ρp - ρ₀ < δ * r) (hgapl : ρm - ρ₀ < -δ * ℓ) :
    (∀ n, IntegrableOn (fun y => AppendixC.green (z n) (S n) y (t n) (x n) (hst n) *
      Real.exp (B n y + a*y)) (Set.Ici (r*d n)) ∧
      IntegrableOn (fun y => AppendixC.green (z n) (S n) y (t n) (x n) (hst n) *
      Real.exp (B n y + a*y)) (Set.Iic (ℓ*d n)) ∧
      0 < brownianStartValue (S n) (u₀ n) (t n) (hst n).le (x n) ∧
      0 ≤ (∫ y in Set.Ici (r*d n), AppendixC.green (z n) (S n) y (t n) (x n) (hst n) *
        Real.exp (B n y + a*y)) / brownianStartValue (S n) (u₀ n) (t n) (hst n).le (x n) ∧
      0 ≤ (∫ y in Set.Iic (ℓ*d n), AppendixC.green (z n) (S n) y (t n) (x n) (hst n) *
        Real.exp (B n y + a*y)) / brownianStartValue (S n) (u₀ n) (t n) (hst n).le (x n)) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      (∫ y in Set.Ici (r*d n), AppendixC.green (z n) (S n) y (t n) (x n) (hst n) *
        Real.exp (B n y + a*y)) / brownianStartValue (S n) (u₀ n) (t n) (hst n).le (x n) ≤ Real.exp (-c*d n) ∧
      (∫ y in Set.Iic (ℓ*d n), AppendixC.green (z n) (S n) y (t n) (x n) (hst n) *
        Real.exp (B n y + a*y)) / brownianStartValue (S n) (u₀ n) (t n) (hst n).le (x n) ≤ Real.exp (-c*d n) := by
  -- The accepted tilt bounds and pointwise positivity supply both closed tails.
  have hb n := brownian_start_exit_tilt_bounds (z n) (hz n) (B n) (S n) (t n) (x n)
    a δ (ℓ*d n) (r*d n) (hst n) hδ (u₀ n) (um n) (up n) (h₀ n) (hm n) (hp n)
  have hpos₀ n := (brownian_exit_partition_certificates (z n) (B n) a (S n) (t n) (x n)
    (hst n) (u₀ n) (h₀ n)).2.1
  have hposm n := (brownian_exit_partition_certificates (z n) (B n) (a-δ) (S n) (t n) (x n)
    (hst n) (um n) (hm n)).2.1
  have hposp n := (brownian_exit_partition_certificates (z n) (B n) (a+δ) (S n) (t n) (x n)
    (hst n) (up n) (hp n)).2.1
  have hnonneg n : ∀ y, 0 ≤ AppendixC.green (z n) (S n) y (t n) (x n) (hst n) *
      Real.exp (B n y + a*y) := fun y => mul_nonneg
        (brownian_exit_green_pos (z n) (hz n) (S n) (t n) (x n) y (hst n)).le (Real.exp_pos _).le
  refine ⟨?_, ?_⟩
  · intro n
    exact ⟨(hb n).1, (hb n).2.1, hpos₀ n,
      div_nonneg (integral_nonneg (hnonneg n)) (hpos₀ n).le,
      div_nonneg (integral_nonneg (hnonneg n)) (hpos₀ n).le⟩
  -- The log ratio limits and the two strict gaps give a common rate.
  obtain ⟨cr, hcr, hr⟩ := exit_log_ratio_bound d
    (fun n => brownianStartValue (S n) (u₀ n) (t n) (hst n).le (x n))
    (fun n => brownianStartValue (S n) (up n) (t n) (hst n).le (x n))
    (δ*r) ρ₀ ρp hd hpos₀ hposp hlim₀ hlimp hgapr
  obtain ⟨cl, hcl, hl⟩ := exit_log_ratio_bound d
    (fun n => brownianStartValue (S n) (u₀ n) (t n) (hst n).le (x n))
    (fun n => brownianStartValue (S n) (um n) (t n) (hst n).le (x n))
    (-δ*ℓ) ρ₀ ρm hd hpos₀ hposm hlim₀ hlimm hgapl
  refine ⟨min cr cl, lt_min hcr hcl, ?_⟩
  filter_upwards [hr, hl] with n hrn hln
  constructor
  · calc
      _ ≤ (Real.exp (-δ*(r*d n)) * brownianStartValue (S n) (up n) (t n) (hst n).le (x n)) /
        brownianStartValue (S n) (u₀ n) (t n) (hst n).le (x n) := (hb n).2.2.2.2.1
      _ ≤ Real.exp (-cr*d n) := by convert hrn using 1; ring_nf
      _ ≤ Real.exp (-(min cr cl)*d n) := Real.exp_le_exp.mpr (by nlinarith [min_le_left cr cl, hd n])
  · calc
      _ ≤ (Real.exp (δ*(ℓ*d n)) * brownianStartValue (S n) (um n) (t n) (hst n).le (x n)) /
        brownianStartValue (S n) (u₀ n) (t n) (hst n).le (x n) := (hb n).2.2.2.2.2
      _ ≤ Real.exp (-cl*d n) := by convert hln using 1; ring_nf
      _ ≤ Real.exp (-(min cr cl)*d n) := Real.exp_le_exp.mpr (by nlinarith [min_le_right cr cl, hd n])


/-- The exponential bounds of `brownian_start_exit_tail_decay`, obtained from
`brownian_start_exit_tilt_bounds` and `brownian_exit_partition_certificates` in
the Brownian exit decay run record, imply convergence to zero when the scale diverges. -/
theorem brownian_exit_bound_tendsto_zero (d f : ℕ → ℝ) (c : ℝ)
    (hc : 0 < c) (hd : Tendsto d atTop atTop)
    (hf : ∀ᶠ n in atTop, 0 ≤ f n ∧ f n ≤ Real.exp (-c*d n)) :
    Tendsto f atTop (𝓝 0) := by
  -- A negative multiple of the diverging scale tends to minus infinity.
  have he : Tendsto (fun n => Real.exp (-c*d n)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hc)).2 hd)
  exact squeeze_zero' (hf.mono fun _ h => h.1) (hf.mono fun _ h => h.2) he


/-- A single subsequence gives almost-sure decay of both exact closed tails at
all finitely many endpoints. The samplewise step uses
`brownian_start_exit_tilt_bounds` and `brownian_exit_partition_certificates`, as
specified in the Brownian exit decay run record. -/
theorem brownian_start_exit_tail_decay_ae
    {Ω I : Type*} [MeasurableSpace Ω] (P : Measure Ω) [Finite I]
    (z : I → ℕ → Ω → GreensCDRP.NormalizedGreenFunction)
    (B : I → ℕ → Ω → C(ℝ, ℝ)) (S t x : I → ℕ → ℝ)
    (hst : ∀ i n, S i n < t i n) (d : ℕ → ℝ)
    (u : I → Fin 3 → ℕ → Ω → BrownianStartSolution)
    (a δ : ℝ) (ℓ r : I → ℝ) (ρ : I → Fin 3 → ℝ)
    (hd : ∀ n, 0 < d n) (hdlim : Tendsto d atTop atTop) (hδ : 0 < δ)
    (hgapr : ∀ i, ρ i 2 - ρ i 0 < δ * r i)
    (hgapl : ∀ i, ρ i 1 - ρ i 0 < -δ * ℓ i)
    (hcert : ∀ᵐ ω ∂P, ∀ i n,
      GreensCDRP.HasStrictlyTotallyPositiveGreenFunction (z i n ω) ∧
      is_brownian_start_solution (z i n ω) (B i n ω) a (S i n) (u i 0 n ω) ∧
      is_brownian_start_solution (z i n ω) (B i n ω) (a-δ) (S i n) (u i 1 n ω) ∧
      is_brownian_start_solution (z i n ω) (B i n ω) (a+δ) (S i n) (u i 2 n ω))
    (hmeasure : ∀ i j, TendstoInMeasure P
      (fun n ω => Real.log (brownianStartValue (S i n) (u i j n ω) (t i n)
        (hst i n).le (x i n)) / d n) atTop (fun _ => ρ i j)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P, ∀ i,
      Tendsto (fun n => (∫ y in Set.Ici (r i*d (φ n)),
        AppendixC.green (z i (φ n) ω) (S i (φ n)) y (t i (φ n)) (x i (φ n)) (hst i (φ n)) *
          Real.exp (B i (φ n) ω y + a*y)) /
        brownianStartValue (S i (φ n)) (u i 0 (φ n) ω) (t i (φ n)) (hst i (φ n)).le (x i (φ n))) atTop (𝓝 0) ∧
      Tendsto (fun n => (∫ y in Set.Iic (ℓ i*d (φ n)),
        AppendixC.green (z i (φ n) ω) (S i (φ n)) y (t i (φ n)) (x i (φ n)) (hst i (φ n)) *
          Real.exp (B i (φ n) ω y + a*y)) /
        brownianStartValue (S i (φ n)) (u i 0 (φ n) ω) (t i (φ n)) (hst i (φ n)).le (x i (φ n))) atTop (𝓝 0) := by
  -- Select one subsequence for all three tilts and every endpoint.
  obtain ⟨φ, hφ, hφae⟩ := brownian_exit_finite_subsequence P
    (fun (ij : I × Fin 3) n ω => Real.log (brownianStartValue (S ij.1 n)
      (u ij.1 ij.2 n ω) (t ij.1 n) (hst ij.1 n).le (x ij.1 n)) / d n)
    (fun ij => ρ ij.1 ij.2) (fun ij => hmeasure ij.1 ij.2)
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hφae, hcert] with ω hω hc
  intro i
  -- Apply the deterministic tail comparison to this sample along the same subsequence.
  have hdecay := brownian_start_exit_tail_decay
    (fun n => z i (φ n) ω) (fun n => B i (φ n) ω)
    (fun n => S i (φ n)) (fun n => t i (φ n)) (fun n => x i (φ n))
    (fun n => d (φ n)) (fun n => hst i (φ n))
    (fun n => u i 0 (φ n) ω) (fun n => u i 1 (φ n) ω) (fun n => u i 2 (φ n) ω)
    a δ (ℓ i) (r i) (ρ i 0) (ρ i 1) (ρ i 2)
    (fun n => hd (φ n)) (fun n => (hc i (φ n)).1) hδ
    (fun n => (hc i (φ n)).2.1) (fun n => (hc i (φ n)).2.2.1)
    (fun n => (hc i (φ n)).2.2.2) (hω (i, 0)) (hω (i, 1)) (hω (i, 2))
    (hgapr i) (hgapl i)
  obtain ⟨c, hcp, hbound⟩ := hdecay.2
  have hdφ : Tendsto (fun n => d (φ n)) atTop atTop := hdlim.comp hφ.tendsto_atTop
  constructor
  · apply brownian_exit_bound_tendsto_zero _ _ c hcp hdφ
    filter_upwards [hbound] with n hn
    exact ⟨(hdecay.1 n).2.2.2.1, hn.1⟩
  · apply brownian_exit_bound_tendsto_zero _ _ c hcp hdφ
    filter_upwards [hbound] with n hn
    exact ⟨(hdecay.1 n).2.2.2.2, hn.2⟩

end KPZErgodicity

end
