module

public import KPZHorizon.OCY.ScaledChaosTailBounds
public import PathLaws.Frozen.KH.SemiDiscreteKernel.InverseTemperature

/-! Common small L² tails for H, Zbsumsmall and N_term_tail, with KH-E48. -/

@[expose] public section

open MeasureTheory Filter
open PathLaws.Polymer.SemiDiscrete
open scoped Topology ENNReal

namespace KPZHorizon.ScaledChaos

/-- H, N_term_tail: a summable norm majorant constructs the positive-order
tail itself, with the same shifted indexing as the chaos expansion. -/
theorem hasSum_tail_of_norm_le {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (a : ℕ → ℝ) (ha : Summable a) (u : ℕ → E)
    (hu : ∀ k : ℕ, 1 ≤ k → ‖u k‖ ≤ a k) (K : ℕ) :
    ∃ U : E, HasSum (fun j : ℕ => u (K + 1 + j)) U ∧
      ‖U‖ ≤ ∑' j : ℕ, a (K + 1 + j) := by
  have ha' : Summable (fun j : ℕ => a (K + 1 + j)) :=
    ((summable_nat_add_iff (K + 1)).2 ha).congr
      (fun j => congrArg a (Nat.add_comm j (K + 1)))
  have hbound (j : ℕ) : ‖u (K + 1 + j)‖ ≤ a (K + 1 + j) := hu _ (by omega)
  have hs : Summable (fun j : ℕ => u (K + 1 + j)) :=
    Summable.of_norm_bounded ha' hbound
  exact ⟨_, hs.hasSum, tsum_of_norm_bounded ha'.hasSum hbound⟩

/-- H, Zbsumsmall and N_term_tail: two summable majorants admit one shared
strict tail cutoff for every later truncation. -/
theorem exists_common_tail_cutoff (a b : ℕ → ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
      (∑' j : ℕ, a (K + 1 + j)) < ε ∧ (∑' j : ℕ, b (K + 1 + j)) < ε := by
  have ha := (tendsto_sum_nat_add a).eventually_lt_const hε
  have hb := (tendsto_sum_nat_add b).eventually_lt_const hε
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (ha.and hb)
  refine ⟨K₀, fun K hK => ?_⟩
  have h := hK₀ (K + 1) (by omega)
  simpa only [Nat.add_comm _ (K + 1)] using h

/-- H, N_term_tail and KH-E48: the real squared integral of an L² tail is
its squared norm; a strict norm bound gives the required squared tolerance. -/
theorem integral_sq_lt_of_norm_lt {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Lp ℝ 2 P) (ε : ℝ) (hε : 0 < ε) (hU : ‖U‖ < ε) :
    Integrable (fun ω => U ω ^ 2) P ∧ (∫ ω, U ω ^ 2 ∂P) < ε ^ 2 := by
  refine ⟨(Lp.memLp U).integrable_sq, ?_⟩
  have hn : (∫ ω, U ω ^ 2 ∂P) = ‖U‖ ^ 2 := by
    simpa only [L2.inner_def, RCLike.inner_apply, conj_trivial, ← sq] using
      (real_inner_self_eq_norm_sq U)
  rw [hn]
  exact (sq_lt_sq₀ (norm_nonneg U) hε.le).2 hU

/-- H, Zbsumsmall and N_term_tail, with KH-E28 and KH-E48: the individual
ordered isometries and Gamma bounds give common small tails eventually in N. -/
theorem uniform_tails_impl {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W)
    (I : (k : ℕ) → Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (hI : ∀ k, GreensCDRP.IsMultipleWienerIntegral P W k (I k))
    (β : ℝ) (hβ : 0 < β) (βN : ℕ+ → InverseTemperature)
    (hβN : Tendsto (fun N : ℕ+ => (N : ℝ) ^ (1 / 4 : ℝ) * (βN N).1) atTop (𝓝 β))
    (p : ↥GreensCDRP.strictTimeOrderedQuadruples) :
    ∃ hK : ∀ (k : ℕ) (N : ℕ+), MemLp (scaledChaosKernel k N p) 2 volume,
    ∃ hR : ∀ k : ℕ,
        MemLp (GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2) 2 volume,
      ∀ ε : ℝ, 0 < ε → ∃ K₀ : ℕ, ∃ N₀ : ℕ+, ∀ N : ℕ+, N₀ ≤ N →
        0 < ⌊p.1.2.2.1 * (N : ℝ)⌋ - ⌊p.1.1 * (N : ℝ)⌋ ∧
        ocyBrownianCoordinate N p.1.1 p.1.2.1 <
          ocyBrownianCoordinate N p.1.2.2.1 p.1.2.2.2 ∧
        ∃ U V : Lp ℝ 2 P,
          HasSum (fun j : ℕ =>
            ((N : ℝ) ^ (1 / 4 : ℝ) * (βN N).1) ^ (K₀ + 1 + j) •
              scaledChaosTerm P (K₀ + 1 + j) (I (K₀ + 1 + j)) N p
                (hK (K₀ + 1 + j) N)) U ∧
          HasSum (fun j : ℕ => β ^ (K₀ + 1 + j) •
            greenChaosTerm P (K₀ + 1 + j) (I (K₀ + 1 + j)) p (hR (K₀ + 1 + j))) V ∧
          Integrable (fun ω => U ω ^ 2) P ∧ Integrable (fun ω => V ω ^ 2) P ∧
          (∫ ω, U ω ^ 2 ∂P) < ε ^ 2 ∧ (∫ ω, V ω ^ 2 ∂P) < ε ^ 2 := by
  -- Membership is retained for all scales and all orders, including zero.
  let hK := fun k N => kernel_memLp k N p
  let hR := fun k => green_kernel_memLp k p
  refine ⟨hK, hR, ?_⟩
  -- The prelimit bound and coefficient bound share one eventual N cutoff.
  obtain ⟨M, B, hM, hB, hpre⟩ := eventual_term_norm_bound P W hW I hI p
  have hcoef : ∀ᶠ N : ℕ+ in atTop,
      |(N : ℝ) ^ (1 / 4 : ℝ) * (βN N).1| ≤ β + 1 :=
    (hβN.abs.eventually_lt_const (by rw [abs_of_pos hβ]; exact lt_add_one β)).mono
      (fun _ h => h.le)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hpre.and hcoef)
  let a (k : ℕ) := Real.sqrt (Real.sqrt Real.pi /
    ((2 : ℝ) ^ k * Real.Gamma (((k : ℝ) + 1) / 2)))
  let ρ := GreensCDRP.heat (p.1.2.2.1 - p.1.1) (p.1.2.2.2 - p.1.2.1)
  let l := β * (p.1.2.2.1 - p.1.1) ^ (1 / 4 : ℝ)
  let A (k : ℕ) := M * (a k * ((β + 1) * B) ^ k)
  let D (k : ℕ) := ρ * (a k * l ^ k)
  -- The existing entire Gamma-coefficient series sums both norm majorants.
  have hA : Summable A := by
    have hs : Summable (fun k => a k * ((β + 1) * B) ^ k) := by
      simpa only [pow_zero, one_mul] using
        GreensCDRP.summable_sqrt_rhoK_norm_coefficient 0 ((β + 1) * B)
    exact hs.mul_left M
  have hD : Summable D := by
    have hs : Summable (fun k => a k * l ^ k) := by
      simpa only [pow_zero, one_mul] using
        GreensCDRP.summable_sqrt_rhoK_norm_coefficient 0 l
    exact hs.mul_left ρ
  have hpreterm (N : ℕ+) (hN : N₀ ≤ N) (k : ℕ) (hk : 1 ≤ k) :
      ‖((N : ℝ) ^ (1 / 4 : ℝ) * (βN N).1) ^ k •
        scaledChaosTerm P k (I k) N p (hK k N)‖ ≤ A k := by
    have hb := hN₀ N hN
    rw [norm_smul, norm_pow, Real.norm_eq_abs]
    calc
      _ ≤ (β + 1) ^ k * (M * a k * B ^ k) :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hb.2 k)
          (hb.1.2.2 k hk (hK k N)) (norm_nonneg _) (by positivity)
      _ = A k := by dsimp only [A]; rw [mul_pow]; ring
  have hgreen (k : ℕ) : ‖β ^ k • greenChaosTerm P k (I k) p (hR k)‖ ≤ D k := by
    rw [norm_smul, norm_pow, Real.norm_of_nonneg hβ.le,
      green_term_norm P W hW I hI p k (hR k)]
    exact le_of_eq (by dsimp only [D, a, l, ρ]; rw [mul_pow]; ring)
  intro ε hε
  -- Choose K once for both series; it remains independent of N.
  obtain ⟨K₀, hK₀⟩ := exists_common_tail_cutoff A D ε hε
  refine ⟨K₀, N₀, fun N hN => ?_⟩
  obtain ⟨U, hU, hUn⟩ := hasSum_tail_of_norm_le A hA
    (fun k => ((N : ℝ) ^ (1 / 4 : ℝ) * (βN N).1) ^ k •
      scaledChaosTerm P k (I k) N p (hK k N)) (hpreterm N hN) K₀
  obtain ⟨V, hV, hVn⟩ := hasSum_tail_of_norm_le D hD
    (fun k => β ^ k • greenChaosTerm P k (I k) p (hR k)) (fun k _ => hgreen k) K₀
  have hsmall := hK₀ K₀ le_rfl
  have hUi := integral_sq_lt_of_norm_lt P U ε hε (hUn.trans_lt hsmall.1)
  have hVi := integral_sq_lt_of_norm_lt P V ε hε (hVn.trans_lt hsmall.2)
  exact ⟨(hN₀ N hN).1.1, (hN₀ N hN).1.2.1,
    U, V, hU, hV, hUi.1, hVi.1, hUi.2, hVi.2⟩

end KPZHorizon.ScaledChaos

end
