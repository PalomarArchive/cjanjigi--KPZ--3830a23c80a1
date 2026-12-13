module

public import GreensCDRP.MeasureTheory.FinSnoc
public import GreensCDRP.WalshChaos.MultipleIntegralZero
public import GreensCDRP.Frozen.Assumptions.MultipleWienerIntegral
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Function.L2Space
import GreensCDRP.MeasureTheory.BoxDensity
import GreensCDRP.Noise.PastNoiseCompatible
import GreensCDRP.Walsh.IntegralExistsUnique
import GreensCDRP.Walsh.MeanZeroDeterministic
import GreensCDRP.WalshChaos.MultipleIntegralSucc
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Isometry and orthogonality of multiple integrals on time-ordered kernels

Interface of helper item X4a (Run 035 plan revision 2.1, §4.3, row X4a), which delivers the
queued helpers H2 and H3 of the Run 033 reconciliation (§5) for time-ordered kernels. Let `W` be a
white noise and `(I_k)` a family of multiple Wiener–Itô integrals (the symmetric integrals of
`IsMultipleWienerIntegral`, as in `IsNormalizedGreenField`). For kernels vanishing almost everywhere off the
time-ordered set `{t_1 < ⋯ < t_k}` (time first in each pair):
* H2: `⟪I_k f, I_k g⟫ = ⟪f, g⟫`, with no `k!`;
* H3 (time-ordered kernels): `⟪I_j f, I_k g⟫ = 0` for `j ≠ k`.

Proof (route): for kernels vanishing off `{s < t_1 < ⋯ < t_k}`, by induction on the order with
X3b for the past-noise family from `s` (W4a) and its Walsh integral (W6): `I_{k+1} F = J X` with
sections `X(·, y) = I_k(F_y)`, so `⟪I_{j+1} f, I_{k+1} g⟫ = ⟪X_f, X_g⟫ = ∫ ⟪I_j f_y, I_k g_y⟫ dy`;
the base cases are `I_0 c = c` and `𝔼[J X] = 0` (W7). A box inside the time-ordered set lies in
such a set for some `s`, and these boxes span a dense subspace of the kernels vanishing off the
time-ordered set (X1b), so both identities extend by continuity.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

/-- An almost-everywhere identity on `α × ℝ²` holds on almost every section `a ↦ · (a, y)`. -/
private lemma ae_section_of_ae_eq {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    {f g : α × (ℝ × ℝ) → ℝ} (h : f =ᵐ[μ.prod (volume : Measure (ℝ × ℝ))] g) :
    ∀ᵐ y ∂(volume : Measure (ℝ × ℝ)), (fun a => f (a, y)) =ᵐ[μ] fun a => g (a, y) := by
  have h2 := (Measure.measurePreserving_swap (μ := (volume : Measure (ℝ × ℝ)))
    (ν := μ)).quasiMeasurePreserving.ae h
  filter_upwards [Measure.ae_ae_of_ae_prod h2] with y hy
  exact hy

/-- The inner product in `L²(μ ⊗ dy)` is the integral of the inner products of the sections. -/
private lemma inner_eq_integral_inner_section {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [SFinite μ] (Z Z' : Lp ℝ 2 (μ.prod (volume : Measure (ℝ × ℝ))))
    (A B : ℝ × ℝ → Lp ℝ 2 μ)
    (hA : ∀ᵐ y ∂(volume : Measure (ℝ × ℝ)),
      (fun a => (Z : α × (ℝ × ℝ) → ℝ) (a, y)) =ᵐ[μ] (A y : α → ℝ))
    (hB : ∀ᵐ y ∂(volume : Measure (ℝ × ℝ)),
      (fun a => (Z' : α × (ℝ × ℝ) → ℝ) (a, y)) =ᵐ[μ] (B y : α → ℝ)) :
    inner ℝ Z Z' = ∫ y, inner ℝ (A y) (B y) ∂(volume : Measure (ℝ × ℝ)) := by
  rw [L2.inner_def, integral_prod_symm _ (L2.integrable_inner Z Z')]
  refine integral_congr_ae ?_
  filter_upwards [hA, hB] with y h1 h2
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h1, h2] with a e1 e2
  rw [e1, e2]

/-- The kernel side: `⟪f, g⟫ = ∫ ⟪f_y, g_y⟫ dy` for the sections along `Fin.snoc`. -/
private lemma inner_eq_integral_inner_snoc (k : ℕ)
    (f g : Lp ℝ 2 (volume : Measure (Fin (k + 1) → ℝ × ℝ)))
    (A B : ℝ × ℝ → Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)))
    (hA : ∀ᵐ y ∂(volume : Measure (ℝ × ℝ)), (A y : (Fin k → ℝ × ℝ) → ℝ) =ᵐ[volume]
      fun u => (f : (Fin (k + 1) → ℝ × ℝ) → ℝ) (Fin.snoc (α := fun _ => ℝ × ℝ) u y))
    (hB : ∀ᵐ y ∂(volume : Measure (ℝ × ℝ)), (B y : (Fin k → ℝ × ℝ) → ℝ) =ᵐ[volume]
      fun u => (g : (Fin (k + 1) → ℝ × ℝ) → ℝ) (Fin.snoc (α := fun _ => ℝ × ℝ) u y)) :
    inner ℝ f g = ∫ y, inner ℝ (A y) (B y) ∂(volume : Measure (ℝ × ℝ)) := by
  have hψ := measurePreserving_snoc k
  rw [← LinearIsometry.inner_map_map (Lp.compMeasurePreservingₗᵢ ℝ _ hψ) f g]
  refine inner_eq_integral_inner_section _ _ _ A B ?_ ?_
  · filter_upwards [ae_section_of_ae_eq _ (Lp.coeFn_compMeasurePreserving f hψ), hA]
      with y h1 h2
    exact h1.trans h2.symm
  · filter_upwards [ae_section_of_ae_eq _ (Lp.coeFn_compMeasurePreserving g hψ), hB]
      with y h1 h2
    exact h1.trans h2.symm

/-- An almost-everywhere existence gives an almost-everywhere choice. -/
private lemma exists_ae_choice {α β : Type*} [MeasurableSpace α] {μ : Measure α} [Nonempty β]
    {p : α → β → Prop} (h : ∀ᵐ a ∂μ, ∃ b, p a b) : ∃ F : α → β, ∀ᵐ a ∂μ, p a (F a) := by
  classical
  refine ⟨fun a => if hb : ∃ b, p a b then hb.choose else Classical.arbitrary β, ?_⟩
  filter_upwards [h] with a ha
  simp only [ha, ↓reduceDIte]
  exact ha.choose_spec

/-- The chronological condition at `Fin.snoc u y` gives it at `u`. -/
private lemma chrono_of_snoc {k : ℕ} (s : ℝ) (u : Fin k → ℝ × ℝ) (y : ℝ × ℝ)
    (h : StrictMono (fun i => (Fin.snoc (α := fun _ => ℝ × ℝ) u y i).1) ∧
      ∀ i, s < (Fin.snoc (α := fun _ => ℝ × ℝ) u y i).1) :
    StrictMono (fun i => (u i).1) ∧ ∀ i, s < (u i).1 := by
  refine ⟨fun a b hab => ?_, fun i => ?_⟩
  · have h1 := h.1 (Fin.castSucc_lt_castSucc_iff.2 hab)
    simp only [Fin.snoc_castSucc] at h1
    exact h1
  · have h1 := h.2 (Fin.castSucc i)
    simp only [Fin.snoc_castSucc] at h1
    exact h1

/-- H2 and H3 for kernels vanishing off the chronological set `{s < t_1 < ⋯ < t_k}`. -/
private lemma inner_multipleWienerIntegral_of_chrono {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P))
    (hI : ∀ k : ℕ, IsMultipleWienerIntegral P W k (I k)) (s : ℝ) :
    (∀ (k : ℕ) (f g : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ))),
      (∀ᵐ p ∂(volume : Measure (Fin k → ℝ × ℝ)),
        ¬ (StrictMono (fun i => (p i).1) ∧ ∀ i, s < (p i).1) → f p = 0) →
      (∀ᵐ p ∂(volume : Measure (Fin k → ℝ × ℝ)),
        ¬ (StrictMono (fun i => (p i).1) ∧ ∀ i, s < (p i).1) → g p = 0) →
      inner ℝ (I k f) (I k g) = inner ℝ f g) ∧
    (∀ (j k : ℕ), j ≠ k → ∀ (f : Lp ℝ 2 (volume : Measure (Fin j → ℝ × ℝ)))
      (g : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ))),
      (∀ᵐ p ∂(volume : Measure (Fin j → ℝ × ℝ)),
        ¬ (StrictMono (fun i => (p i).1) ∧ ∀ i, s < (p i).1) → f p = 0) →
      (∀ᵐ p ∂(volume : Measure (Fin k → ℝ × ℝ)),
        ¬ (StrictMono (fun i => (p i).1) ∧ ∀ i, s < (p i).1) → g p = 0) →
      inner ℝ (I j f) (I k g) = 0) := by
  have hP : IsProbabilityMeasure P := hW.2.1.isProbabilityMeasure
  have hG := isNoiseCompatible_noiseSigma_bot P W hW s
  obtain ⟨J, hJ⟩ := (existsUnique_isWalshIntegral_of_isNoiseCompatible Ω P W hW s _ hG).exists
  obtain ⟨one, hone, hI0⟩ := exists_multipleWienerIntegral_zero_eq_smul P W (I 0) (hI 0)
  -- `⟪1, h⟫ = 𝔼[h]` and `⟪1, 1⟫ = 1`.
  have hint : ∀ h : Lp ℝ 2 P, inner ℝ one h = ∫ ω, (h : Ω → ℝ) ω ∂P := by
    intro h
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hone] with ω hω
    rw [hω]
    simp [RCLike.inner_apply]
  have hone1 : inner ℝ one one = 1 := by
    rw [hint, integral_congr_ae hone, integral_const, probReal_univ, one_smul]
  -- The `0`-th order: constants.
  have hd : ∀ F : Lp ℝ 2 (volume : Measure (Fin 0 → ℝ × ℝ)),
      I 0 F = (F : (Fin 0 → ℝ × ℝ) → ℝ) (fun i => i.elim0) • one := fun F =>
    hI0 F _ (ae_of_all _ fun p => by rw [Subsingleton.elim p (fun i => i.elim0)])
  have hvol0 : (volume : Measure (Fin 0 → ℝ × ℝ)).real Set.univ = 1 := by
    rw [measureReal_def, ← Set.pi_univ, volume_pi_pi]
    simp
  have hinner0 : ∀ F F' : Lp ℝ 2 (volume : Measure (Fin 0 → ℝ × ℝ)),
      inner ℝ F F' = (F : (Fin 0 → ℝ × ℝ) → ℝ) (fun i => i.elim0) *
        (F' : (Fin 0 → ℝ × ℝ) → ℝ) (fun i => i.elim0) := by
    intro F F'
    rw [L2.inner_def]
    have hc : (fun p => inner ℝ ((F : (Fin 0 → ℝ × ℝ) → ℝ) p)
        ((F' : (Fin 0 → ℝ × ℝ) → ℝ) p)) = fun _ =>
        inner ℝ ((F : (Fin 0 → ℝ × ℝ) → ℝ) (fun i => i.elim0))
          ((F' : (Fin 0 → ℝ × ℝ) → ℝ) (fun i => i.elim0)) := by
      funext p
      rw [Subsingleton.elim p (fun i => i.elim0)]
    rw [hc, integral_const, hvol0, one_smul]
    simp [RCLike.inner_apply, mul_comm]
  -- The `(k + 1)`-th order through the Walsh integral (X3b).
  have hsucc : ∀ (k : ℕ) (f : Lp ℝ 2 (volume : Measure (Fin (k + 1) → ℝ × ℝ))),
      (∀ᵐ p ∂(volume : Measure (Fin (k + 1) → ℝ × ℝ)),
        ¬ (StrictMono (fun i => (p i).1) ∧ ∀ i, s < (p i).1) → f p = 0) →
      ∃ X : walshDomain P s (fun t _ => noiseSigma P W ⊥ (t : EReal) (EReal.bot_lt_coe t)),
        J X = I (k + 1) f ∧ ∃ A : ℝ × ℝ → Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)),
          (∀ᵐ y ∂(volume : Measure (ℝ × ℝ)), ∀ᵐ u ∂(volume : Measure (Fin k → ℝ × ℝ)),
            ¬ (StrictMono (fun i => (u i).1) ∧ ∀ i, s < (u i).1) →
              (A y : (Fin k → ℝ × ℝ) → ℝ) u = 0) ∧
          (∀ᵐ y ∂(volume : Measure (ℝ × ℝ)), (A y : (Fin k → ℝ × ℝ) → ℝ) =ᵐ[volume]
            fun u => (f : (Fin (k + 1) → ℝ × ℝ) → ℝ) (Fin.snoc (α := fun _ => ℝ × ℝ) u y)) ∧
          (∀ᵐ y ∂(volume : Measure (ℝ × ℝ)),
            (fun ω => ((X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) :
              Ω × (ℝ × ℝ) → ℝ) (ω, y)) =ᵐ[P] (I k (A y) : Ω → ℝ)) := by
    intro k f hf
    have hF : ∀ᵐ p ∂(volume : Measure (Fin (k + 1) → ℝ × ℝ)),
        ¬ (s < (p 0).1 ∧ StrictMono fun i => (p i).1) → f p = 0 := by
      filter_upwards [hf] with p hp hnot
      exact hp fun h => hnot ⟨h.2 0, h.1⟩
    obtain ⟨X, hXsec, hXJ⟩ := exists_walsh_eq_multipleWienerIntegral_succ P W s _ hG J hJ k
      (I k) (hI k) (I (k + 1)) (hI (k + 1)) f hF
    obtain ⟨A, hA⟩ := exists_ae_choice hXsec
    refine ⟨X, hXJ, A, ?_, ?_, ?_⟩
    · filter_upwards [hA, ae_ae_snoc hf] with y hy hfy
      filter_upwards [hy.1, hfy] with u h1 h2 hnot
      rw [h1]
      exact h2 fun h => hnot (chrono_of_snoc s u y h)
    · filter_upwards [hA] with y hy
      exact hy.1
    · filter_upwards [hA] with y hy
      exact hy.2
  -- Mean zero of the chaos of positive order (W7).
  have hmean : ∀ (k : ℕ) (f : Lp ℝ 2 (volume : Measure (Fin (k + 1) → ℝ × ℝ))),
      (∀ᵐ p ∂(volume : Measure (Fin (k + 1) → ℝ × ℝ)),
        ¬ (StrictMono (fun i => (p i).1) ∧ ∀ i, s < (p i).1) → f p = 0) →
      inner ℝ one (I (k + 1) f) = 0 := by
    intro k f hf
    obtain ⟨X, hXJ, -⟩ := hsucc k f hf
    rw [← hXJ, hint]
    exact (integrable_and_integral_walsh_eq_zero P W hW s _ hG J hJ X).2
  -- The inner product of two chaos values of positive order, through the sections.
  have hstep : ∀ (j k : ℕ) (f : Lp ℝ 2 (volume : Measure (Fin (j + 1) → ℝ × ℝ)))
      (g : Lp ℝ 2 (volume : Measure (Fin (k + 1) → ℝ × ℝ))),
      (∀ᵐ p ∂(volume : Measure (Fin (j + 1) → ℝ × ℝ)),
        ¬ (StrictMono (fun i => (p i).1) ∧ ∀ i, s < (p i).1) → f p = 0) →
      (∀ᵐ p ∂(volume : Measure (Fin (k + 1) → ℝ × ℝ)),
        ¬ (StrictMono (fun i => (p i).1) ∧ ∀ i, s < (p i).1) → g p = 0) →
      ∃ (A : ℝ × ℝ → Lp ℝ 2 (volume : Measure (Fin j → ℝ × ℝ)))
        (B : ℝ × ℝ → Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ))),
        (∀ᵐ y ∂(volume : Measure (ℝ × ℝ)), ∀ᵐ u ∂(volume : Measure (Fin j → ℝ × ℝ)),
          ¬ (StrictMono (fun i => (u i).1) ∧ ∀ i, s < (u i).1) →
            (A y : (Fin j → ℝ × ℝ) → ℝ) u = 0) ∧
        (∀ᵐ y ∂(volume : Measure (ℝ × ℝ)), ∀ᵐ u ∂(volume : Measure (Fin k → ℝ × ℝ)),
          ¬ (StrictMono (fun i => (u i).1) ∧ ∀ i, s < (u i).1) →
            (B y : (Fin k → ℝ × ℝ) → ℝ) u = 0) ∧
        (∀ᵐ y ∂(volume : Measure (ℝ × ℝ)), (A y : (Fin j → ℝ × ℝ) → ℝ) =ᵐ[volume]
          fun u => (f : (Fin (j + 1) → ℝ × ℝ) → ℝ) (Fin.snoc (α := fun _ => ℝ × ℝ) u y)) ∧
        (∀ᵐ y ∂(volume : Measure (ℝ × ℝ)), (B y : (Fin k → ℝ × ℝ) → ℝ) =ᵐ[volume]
          fun u => (g : (Fin (k + 1) → ℝ × ℝ) → ℝ) (Fin.snoc (α := fun _ => ℝ × ℝ) u y)) ∧
        inner ℝ (I (j + 1) f) (I (k + 1) g) =
          ∫ y, inner ℝ (I j (A y)) (I k (B y)) ∂(volume : Measure (ℝ × ℝ)) := by
    intro j k f g hf hg
    obtain ⟨X, hXJ, A, hAc, hAf, hXA⟩ := hsucc j f hf
    obtain ⟨X', hX'J, B, hBc, hBg, hX'B⟩ := hsucc k g hg
    refine ⟨A, B, hAc, hBc, hAf, hBg, ?_⟩
    rw [← hXJ, ← hX'J, LinearIsometry.inner_map_map, Submodule.coe_inner]
    exact inner_eq_integral_inner_section P _ _ (fun y => I j (A y)) (fun y => I k (B y)) hXA
      hX'B
  refine ⟨fun k => ?_, fun j => ?_⟩
  · induction k with
    | zero =>
      intro f g _ _
      rw [hd f, hd g, real_inner_smul_left, real_inner_smul_right, hone1, hinner0]
      ring
    | succ k ih =>
      intro f g hf hg
      obtain ⟨A, B, hAc, hBc, hAf, hBg, heq⟩ := hstep k k f g hf hg
      rw [heq, inner_eq_integral_inner_snoc k f g A B hAf hBg]
      refine integral_congr_ae ?_
      filter_upwards [hAc, hBc] with y h1 h2
      exact ih (A y) (B y) h1 h2
  · induction j with
    | zero =>
      intro k hk f g _ hg
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := Nat.exists_eq_add_one.2 (Nat.pos_of_ne_zero hk.symm)
      rw [hd f, real_inner_smul_left, hmean k g hg, mul_zero]
    | succ j ih =>
      intro k hk f g hf hg
      cases k with
      | zero =>
        rw [hd g, real_inner_smul_right, real_inner_comm, hmean j f hf, mul_zero]
      | succ k =>
        obtain ⟨A, B, hAc, hBc, -, -, heq⟩ := hstep j k f g hf hg
        rw [heq]
        refine (integral_congr_ae ?_).trans (integral_zero (ℝ × ℝ) ℝ)
        filter_upwards [hAc, hBc] with y h1 h2
        exact ih k (fun h => hk (congrArg (· + 1) h)) (A y) (B y) h1 h2

/-- The time-ordered set `{t_1 < ⋯ < t_k}` is open. -/
private lemma isOpen_strictMono (k : ℕ) :
    IsOpen {p : Fin k → ℝ × ℝ | StrictMono fun i => (p i).1} := by
  have h : {p : Fin k → ℝ × ℝ | StrictMono fun i => (p i).1} =
      ⋂ ij : Fin k × Fin k, {p | ij.1 < ij.2 → (p ij.1).1 < (p ij.2).1} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h ij hij => h hij, fun h a b hab => h (a, b) hab⟩
  rw [h]
  refine isOpen_iInter_of_finite fun ij => ?_
  by_cases hij : ij.1 < ij.2
  · simp only [hij, true_imp_iff]
    exact isOpen_lt (by fun_prop) (by fun_prop)
  · simp only [hij, false_imp_iff, Set.ofPred_true, isOpen_univ]

/-- A box inside the time-ordered set lies in the chronological set from any `s` below its lower
time corners. -/
private lemma chrono_of_box {k : ℕ} (s : ℝ) (a b : Fin k → ℝ × ℝ)
    (g : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)))
    (hsub : (Set.univ.pi fun i => Set.Ioc (a i).1 (b i).1 ×ˢ Set.Ioc (a i).2 (b i).2) ⊆
      {p | StrictMono fun i => (p i).1})
    (hg : (g : (Fin k → ℝ × ℝ) → ℝ) =ᵐ[volume]
      (Set.univ.pi fun i => Set.Ioc (a i).1 (b i).1 ×ˢ Set.Ioc (a i).2 (b i).2).indicator
        (fun _ => (1 : ℝ)))
    (hs : ∀ i, s ≤ (a i).1) :
    ∀ᵐ p ∂(volume : Measure (Fin k → ℝ × ℝ)),
      ¬ (StrictMono (fun i => (p i).1) ∧ ∀ i, s < (p i).1) → g p = 0 := by
  filter_upwards [hg] with p hp hnot
  rw [hp]
  refine Set.indicator_of_notMem (fun hpb => hnot ⟨hsub hpb, fun i => ?_⟩) _
  exact (hs i).trans_lt (Set.mem_univ_pi.1 hpb i).1.1

/-- A real number below every lower time corner of two boxes. -/
private lemma exists_le_corners {j k : ℕ} (a : Fin j → ℝ × ℝ) (a' : Fin k → ℝ × ℝ) :
    ∃ s : ℝ, (∀ i, s ≤ (a i).1) ∧ ∀ i, s ≤ (a' i).1 := by
  refine ⟨-(∑ i, |(a i).1|) - ∑ i, |(a' i).1|, fun i => ?_, fun i => ?_⟩
  · have h1 : |(a i).1| ≤ ∑ i, |(a i).1| :=
      Finset.single_le_sum (fun i _ => abs_nonneg (a i).1) (Finset.mem_univ i)
    have h2 : 0 ≤ ∑ i, |(a' i).1| := Finset.sum_nonneg fun i _ => abs_nonneg (a' i).1
    linarith [neg_abs_le (a i).1]
  · have h1 : |(a' i).1| ≤ ∑ i, |(a' i).1| :=
      Finset.single_le_sum (fun i _ => abs_nonneg (a' i).1) (Finset.mem_univ i)
    have h2 : 0 ≤ ∑ i, |(a i).1| := Finset.sum_nonneg fun i _ => abs_nonneg (a i).1
    linarith [neg_abs_le (a' i).1]

/-- A continuous linear functional vanishing on a set vanishes on the closure of its span. -/
private lemma eq_zero_of_mem_topologicalClosure_span {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : E →L[ℝ] ℝ) (S : Set E) (hS : ∀ g ∈ S, L g = 0) {f : E}
    (hf : f ∈ (Submodule.span ℝ S).topologicalClosure) : L f = 0 :=
  LinearMap.mem_ker.1 (Submodule.topologicalClosure_minimal _
    (Submodule.span_le.2 fun g hg => LinearMap.mem_ker.2 (hS g hg)) L.isClosed_ker hf)

/-- X4a, H2 for time-ordered kernels: for a white noise `W`, a family `(I_k)` of multiple
Wiener–Itô integrals and `f, g ∈ L²((ℝ²)^k)` vanishing almost everywhere off `{t_1 < ⋯ < t_k}`,
`⟪I_k f, I_k g⟫ = ⟪f, g⟫` (`eq:SHEchaos`). -/
theorem inner_multipleWienerIntegral_of_strictMono {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P))
    (hI : ∀ k : ℕ, IsMultipleWienerIntegral P W k (I k)) (k : ℕ)
    (f g : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)))
    (hf : ∀ᵐ p ∂(volume : Measure (Fin k → ℝ × ℝ)), ¬ StrictMono (fun i => (p i).1) → f p = 0)
    (hg : ∀ᵐ p ∂(volume : Measure (Fin k → ℝ × ℝ)), ¬ StrictMono (fun i => (p i).1) → g p = 0) :
    inner ℝ (I k f) (I k g) = inner ℝ f g := by
  -- On two boxes.
  have hbox : ∀ (a b a' b' : Fin k → ℝ × ℝ) (f₀ g₀ : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ))),
      (Set.univ.pi fun i => Set.Ioc (a i).1 (b i).1 ×ˢ Set.Ioc (a i).2 (b i).2) ⊆
        {p | StrictMono fun i => (p i).1} →
      (f₀ : (Fin k → ℝ × ℝ) → ℝ) =ᵐ[volume]
        (Set.univ.pi fun i => Set.Ioc (a i).1 (b i).1 ×ˢ Set.Ioc (a i).2 (b i).2).indicator
          (fun _ => (1 : ℝ)) →
      (Set.univ.pi fun i => Set.Ioc (a' i).1 (b' i).1 ×ˢ Set.Ioc (a' i).2 (b' i).2) ⊆
        {p | StrictMono fun i => (p i).1} →
      (g₀ : (Fin k → ℝ × ℝ) → ℝ) =ᵐ[volume]
        (Set.univ.pi fun i => Set.Ioc (a' i).1 (b' i).1 ×ˢ Set.Ioc (a' i).2 (b' i).2).indicator
          (fun _ => (1 : ℝ)) →
      inner ℝ (I k f₀) (I k g₀) = inner ℝ f₀ g₀ := by
    intro a b a' b' f₀ g₀ hsub hf₀ hsub' hg₀
    obtain ⟨s, hs, hs'⟩ := exists_le_corners a a'
    exact (inner_multipleWienerIntegral_of_chrono P W hW I hI s).1 k f₀ g₀
      (chrono_of_box s a b f₀ hsub hf₀ hs) (chrono_of_box s a' b' g₀ hsub' hg₀ hs')
  -- Extend in the first argument, then in the second.
  have hfirst : ∀ (a' b' : Fin k → ℝ × ℝ) (g₀ : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ))),
      (Set.univ.pi fun i => Set.Ioc (a' i).1 (b' i).1 ×ˢ Set.Ioc (a' i).2 (b' i).2) ⊆
        {p | StrictMono fun i => (p i).1} →
      (g₀ : (Fin k → ℝ × ℝ) → ℝ) =ᵐ[volume]
        (Set.univ.pi fun i => Set.Ioc (a' i).1 (b' i).1 ×ˢ Set.Ioc (a' i).2 (b' i).2).indicator
          (fun _ => (1 : ℝ)) →
      inner ℝ (I k f) (I k g₀) = inner ℝ f g₀ := by
    intro a' b' g₀ hsub' hg₀
    have h := eq_zero_of_mem_topologicalClosure_span
      ((innerSL ℝ (I k g₀)).comp (I k) - innerSL ℝ g₀) _ ?_
      (mem_topologicalClosure_span_box_indicator k _ (isOpen_strictMono k) f hf)
    · rw [sub_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        innerSL_apply_apply, sub_eq_zero, real_inner_comm (I k f) (I k g₀),
        real_inner_comm f g₀] at h
      exact h
    · rintro f₀ ⟨a, b, hsub, hf₀⟩
      rw [sub_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        innerSL_apply_apply, sub_eq_zero, real_inner_comm (I k f₀) (I k g₀),
        real_inner_comm f₀ g₀]
      exact hbox a b a' b' f₀ g₀ hsub hf₀ hsub' hg₀
  have h := eq_zero_of_mem_topologicalClosure_span
    ((innerSL ℝ (I k f)).comp (I k) - innerSL ℝ f) _ ?_
    (mem_topologicalClosure_span_box_indicator k _ (isOpen_strictMono k) g hg)
  · rw [sub_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      innerSL_apply_apply, sub_eq_zero] at h
    exact h
  · rintro g₀ ⟨a', b', hsub', hg₀⟩
    rw [sub_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      innerSL_apply_apply, sub_eq_zero]
    exact hfirst a' b' g₀ hsub' hg₀

/-- X4a, H3 for time-ordered kernels: for a white noise `W`, a family `(I_k)` of multiple
Wiener–Itô integrals, `j ≠ k`, and `f ∈ L²((ℝ²)^j)`, `g ∈ L²((ℝ²)^k)` vanishing almost
everywhere off the time-ordered sets, `⟪I_j f, I_k g⟫ = 0` (`eq:SHEchaos`). -/
theorem inner_multipleWienerIntegral_eq_zero_of_ne {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P))
    (hI : ∀ k : ℕ, IsMultipleWienerIntegral P W k (I k)) (j k : ℕ) (hjk : j ≠ k)
    (f : Lp ℝ 2 (volume : Measure (Fin j → ℝ × ℝ)))
    (g : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)))
    (hf : ∀ᵐ p ∂(volume : Measure (Fin j → ℝ × ℝ)), ¬ StrictMono (fun i => (p i).1) → f p = 0)
    (hg : ∀ᵐ p ∂(volume : Measure (Fin k → ℝ × ℝ)), ¬ StrictMono (fun i => (p i).1) → g p = 0) :
    inner ℝ (I j f) (I k g) = 0 := by
  -- On two boxes.
  have hbox : ∀ (a b : Fin j → ℝ × ℝ) (a' b' : Fin k → ℝ × ℝ)
      (f₀ : Lp ℝ 2 (volume : Measure (Fin j → ℝ × ℝ)))
      (g₀ : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ))),
      (Set.univ.pi fun i => Set.Ioc (a i).1 (b i).1 ×ˢ Set.Ioc (a i).2 (b i).2) ⊆
        {p | StrictMono fun i => (p i).1} →
      (f₀ : (Fin j → ℝ × ℝ) → ℝ) =ᵐ[volume]
        (Set.univ.pi fun i => Set.Ioc (a i).1 (b i).1 ×ˢ Set.Ioc (a i).2 (b i).2).indicator
          (fun _ => (1 : ℝ)) →
      (Set.univ.pi fun i => Set.Ioc (a' i).1 (b' i).1 ×ˢ Set.Ioc (a' i).2 (b' i).2) ⊆
        {p | StrictMono fun i => (p i).1} →
      (g₀ : (Fin k → ℝ × ℝ) → ℝ) =ᵐ[volume]
        (Set.univ.pi fun i => Set.Ioc (a' i).1 (b' i).1 ×ˢ Set.Ioc (a' i).2 (b' i).2).indicator
          (fun _ => (1 : ℝ)) →
      inner ℝ (I j f₀) (I k g₀) = 0 := by
    intro a b a' b' f₀ g₀ hsub hf₀ hsub' hg₀
    obtain ⟨s, hs, hs'⟩ := exists_le_corners a a'
    exact (inner_multipleWienerIntegral_of_chrono P W hW I hI s).2 j k hjk f₀ g₀
      (chrono_of_box s a b f₀ hsub hf₀ hs) (chrono_of_box s a' b' g₀ hsub' hg₀ hs')
  -- Extend in the first argument, then in the second.
  have hfirst : ∀ (a' b' : Fin k → ℝ × ℝ) (g₀ : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ))),
      (Set.univ.pi fun i => Set.Ioc (a' i).1 (b' i).1 ×ˢ Set.Ioc (a' i).2 (b' i).2) ⊆
        {p | StrictMono fun i => (p i).1} →
      (g₀ : (Fin k → ℝ × ℝ) → ℝ) =ᵐ[volume]
        (Set.univ.pi fun i => Set.Ioc (a' i).1 (b' i).1 ×ˢ Set.Ioc (a' i).2 (b' i).2).indicator
          (fun _ => (1 : ℝ)) →
      inner ℝ (I j f) (I k g₀) = 0 := by
    intro a' b' g₀ hsub' hg₀
    have h := eq_zero_of_mem_topologicalClosure_span ((innerSL ℝ (I k g₀)).comp (I j)) _ ?_
      (mem_topologicalClosure_span_box_indicator j _ (isOpen_strictMono j) f hf)
    · rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm] at h
      exact h
    · rintro f₀ ⟨a, b, hsub, hf₀⟩
      rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm]
      exact hbox a b a' b' f₀ g₀ hsub hf₀ hsub' hg₀
  have h := eq_zero_of_mem_topologicalClosure_span ((innerSL ℝ (I j f)).comp (I k)) _ ?_
    (mem_topologicalClosure_span_box_indicator k _ (isOpen_strictMono k) g hg)
  · rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply] at h
    exact h
  · rintro g₀ ⟨a', b', hsub', hg₀⟩
    rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    exact hfirst a' b' g₀ hsub' hg₀

end GreensCDRP

end
