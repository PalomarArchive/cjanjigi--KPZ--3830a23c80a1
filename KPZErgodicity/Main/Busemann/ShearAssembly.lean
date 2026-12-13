module
public import KPZErgodicity.Main.Busemann.ShearSlopeDiagonal
public import KPZErgodicity.Main.Busemann.GreenShearTransfer
public import KPZErgodicity.Main.Busemann.GreenRealLimit
public import KPZErgodicity.Main.Busemann.ShearRatio
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
public import KPZErgodicity.Frozen.Main.BusemannCovariance.SignedCocycleShear
import GreensCDRP.KMG.Provider.StrictTotalPositivity
import HermiteSobolev.Symmetry.Invariance
/-! Assembly of the Busemann shear covariance on a common event. -/
@[expose] public section
namespace KPZErgodicity
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
-- Intersect the reconstruction, strict positivity, CK and finite shear events.
private theorem shear_common_event
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) (r c : ℝ) :
    ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
      (∀ e ∈ ({ω, HermiteSobolev.dualSymmetry R (.shear r c) ω} : Set _),
        (∀ lam : ℚ, is_dense_green_ratio_limit (Z e) lam (B e (lam : ℝ) .minus)) ∧
        (∀ (lam : ℝ) (sig : BusemannSign) (q : (ℝ × ℝ) × (ℝ × ℝ)),
          dense_signed_limit rationalBusemannSlopes
            (fun mu => B e mu.1 .minus) lam sig q (B e lam sig q)) ∧
        GreensCDRP.HasStrictlyTotallyPositiveGreenFunction (Z e) ∧
        ∀ (a v d t y : ℝ) (had : a < d) (hdt : d < t),
          Integrable (fun u : ℝ => AppendixC.green (Z e) d u t y hdt *
            AppendixC.green (Z e) a v d u had) ∧
          AppendixC.green (Z e) a v t y (had.trans hdt) =
            ∫ u : ℝ, AppendixC.green (Z e) d u t y hdt *
              AppendixC.green (Z e) a v d u had) ∧
      ∀ (a z s x t y v : ℝ),
        is_point_source_ratio (Z ω) a z s x t y v ↔
        is_point_source_ratio (Z (HermiteSobolev.dualSymmetry R (.shear r c) ω))
          a (z - c * (a - r)) s (x - c * (s - r)) t (y - c * (t - r))
          (Real.exp (c * (y - x) - c ^ 2 / 2 * (t - s)) * v) := by
  let : IsProbabilityMeasure P.1 := P.property.1
  obtain ⟨G, hG, _⟩ := HermiteSobolev.TestActions.exists_unique_dualAutomorphisms ι U R
  have hcoe : (G (.shear r c) : HermiteSobolev.HDual → HermiteSobolev.HDual) =
      HermiteSobolev.dualSymmetry R (.shear r c) :=
    congrArg (fun T : HermiteSobolev.HDual →L[ℝ] HermiteSobolev.HDual =>
      (T : HermiteSobolev.HDual → HermiteSobolev.HDual)) (hG (.shear r c))
  have hmp : MeasurePreserving (HermiteSobolev.dualSymmetry R (.shear r c)) P.1 P.1 := by
    have hp := HermiteSobolev.generated_dual_group_measurePreserving
      ι U R P G hG _ (Subgroup.subset_closure ⟨.shear r c, rfl⟩)
    change MeasurePreserving (G (.shear r c) : HermiteSobolev.HDual → HermiteSobolev.HDual) P.1 P.1 at hp
    rw [hcoe] at hp
    exact hp
  have hreg := hB.2.2.2
  have hpos : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
      GreensCDRP.HasStrictlyTotallyPositiveGreenFunction (Z ω) :=
    GreensCDRP.Provider.greenFunction_strict_total_positivity_ae _ P.1 W hW Z hZ
  have hck := green_chapman_kolmogorov_ae _ P.1 W hW Z hZ
  have hall := hreg.and (hpos.and hck)
  filter_upwards [hall, hmp.completion_self.quasiMeasurePreserving.ae hall,
    is_point_source_ratio_shear_ae ι U R P W hW hrecall Z hZ r c] with ω hω hσω hshear
  refine ⟨?_, hshear⟩
  intro e he
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with rfl | rfl
  · exact ⟨hω.1.1, hω.1.2, hω.2.1, hω.2.2⟩
  · exact ⟨hσω.1.1, hσω.1.2, hσω.2.1, hσω.2.2⟩
-- Dense signed limits give the one-sided limits needed by the common diagonal.
private theorem shear_dense_side_limit
    (b : SignedCocycle) (lam : ℝ) (sig : BusemannSign)
    (q : (ℝ × ℝ) × (ℝ × ℝ))
    (h : dense_signed_limit rationalBusemannSlopes
      (fun mu => b mu.1 .minus) lam sig q (b lam sig q))
    (p : ℕ → ℚ)
    (hp : ∀ n, 0 < (match sig with | .minus => (-1 : ℝ) | .plus => 1) *
      ((p n : ℝ) - lam))
    (ht : Tendsto (fun n => (p n : ℝ)) atTop (𝓝 lam)) :
    Tendsto (fun n => Real.exp (b (p n : ℝ) .minus q)) atTop
      (𝓝 (Real.exp (b lam sig q))) := by
  let pD : ℕ → DenseSlopeIndex rationalBusemannSlopes :=
    fun n => ⟨(p n : ℝ), ⟨p n, rfl⟩⟩
  cases sig with
  | minus =>
    have hside : ∀ n, (p n : ℝ) < lam := by
      intro n
      have hn := hp n
      dsimp only at hn
      linarith
    have hpD : Tendsto pD atTop
        (comap (fun mu : DenseSlopeIndex rationalBusemannSlopes => (mu : ℝ)) (𝓝[<] lam)) :=
      tendsto_comap_iff.mpr (tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall hside⟩)
    exact Real.continuous_exp.continuousAt.tendsto.comp (h.comp hpD)
  | plus =>
    have hside : ∀ n, lam < (p n : ℝ) := by
      intro n
      have hn := hp n
      dsimp only at hn
      linarith
    have hpD : Tendsto pD atTop
        (comap (fun mu : DenseSlopeIndex rationalBusemannSlopes => (mu : ℝ)) (𝓝[>] lam)) :=
      tendsto_comap_iff.mpr (tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall hside⟩)
    exact Real.continuous_exp.continuousAt.tendsto.comp (h.comp hpD)
-- Reindex the rational-slope limits from source time -(n+1) to source time -m.
private theorem shear_physical_ratio_limits
    (g : GreensCDRP.NormalizedGreenFunction)
    (hg : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction g)
    (hck : ∀ (r v d t y : ℝ) (hrd : r < d) (hdt : d < t),
      Integrable (fun u : ℝ => AppendixC.green g d u t y hdt *
        AppendixC.green g r v d u hrd) ∧
      AppendixC.green g r v t y (hrd.trans hdt) =
        ∫ u : ℝ, AppendixC.green g d u t y hdt * AppendixC.green g r v d u hrd)
    (b : SignedCocycle)
    (hlim : ∀ p : ℚ, is_dense_green_ratio_limit g p (b (p : ℝ) .minus))
    (s : ℚ) (x : ℝ) (t : Fin 4 → ℚ) (y : Fin 4 → ℝ) :
    ∃ F : ℚ → ℕ → Fin 4 → ℝ,
      (∀ (p : ℚ) j, ∀ᶠ m : ℕ in atTop,
        is_point_source_ratio g (-(m : ℝ)) ((p : ℝ) * (m : ℝ))
          (s : ℝ) x (t j : ℝ) (y j) (F p m j)) ∧
      ∀ (p : ℚ) j, Tendsto (fun m => F p m j) atTop
        (𝓝 (Real.exp (b (p : ℝ) .minus (((s : ℝ), x), ((t j : ℝ), y j))))) := by
  classical
  have hex (p : ℚ) (j : Fin 4) :=
    green_ratio_limit_real_space g hg hck p (b (p : ℝ) .minus) (hlim p) s (t j) x (y j)
  choose v hv ht using hex
  refine ⟨fun p m j => v p j (m - 1), ?_, ?_⟩
  · intro p j
    obtain ⟨k, hk⟩ := eventually_atTop.1 (hv p j)
    apply eventually_atTop.2
    refine ⟨k + 1, ?_⟩
    intro m hm
    have hm1 : 1 ≤ m := by omega
    have hkm : k ≤ m - 1 := by omega
    have h := hk (m - 1) hkm
    have he : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hm1
    simpa only [he] using h
  · intro p j
    apply (tendsto_add_atTop_iff_nat 1).1
    simpa only [Nat.add_sub_cancel] using ht p j
-- A sentinel makes every sufficiently accurate diagonal choice physically valid.
private theorem shear_guard_ratio_sequence
    (F : ℚ → ℕ → Fin 4 → ℝ) (B : ℚ → Fin 4 → ℝ)
    (P : ℚ → ℕ → Fin 4 → Prop)
    (hP : ∀ p j, ∀ᶠ m in atTop, P p m j)
    (hF : ∀ p j, Tendsto (fun m => F p m j) atTop (𝓝 (B p j))) :
    ∃ G : ℚ → ℕ → Fin 4 → ℝ,
      (∀ p j, Tendsto (fun m => G p m j) atTop (𝓝 (B p j))) ∧
      (∀ p m j, dist (G p m j) (B p j) < 1 → P p m j ∧ G p m j = F p m j) := by
  classical
  let G := fun p m j => if P p m j then F p m j else B p j + 2
  refine ⟨G, ?_, ?_⟩
  · intro p j
    apply (hF p j).congr'
    filter_upwards [hP p j] with m hm
    simp only [G, ite_eq_left hm]
  · intro p m j hd
    by_cases hp : P p m j
    · exact ⟨hp, ite_eq_left hp⟩
    · have he : dist (G p m j) (B p j) = 2 := by
        simp only [G, ite_eq_right hp, Real.dist_eq]
        ring_nf
        norm_num
      rw [he] at hd
      linarith
-- Matching limits put the selected guarded values inside the validity radius.
private theorem shear_guard_eventually_valid
    (G : ℚ → ℕ → Fin 4 → ℝ) (B : ℚ → Fin 4 → ℝ)
    (P : ℚ → ℕ → Fin 4 → Prop)
    (hguard : ∀ p m j, dist (G p m j) (B p j) < 1 → P p m j)
    (p : ℕ → ℚ) (N : ℕ → ℕ) (A : Fin 4 → ℝ)
    (hG : ∀ j, Tendsto (fun n => G (p n) (N n) j) atTop (𝓝 (A j)))
    (hB : ∀ j, Tendsto (fun n => B (p n) j) atTop (𝓝 (A j))) :
    ∀ᶠ n in atTop, ∀ j, P (p n) (N n) j := by
  apply Filter.eventually_all.2
  intro j
  have hd : Tendsto (fun n => dist (G (p n) (N n) j) (B (p n) j)) atTop (𝓝 0) := by
    simpa only [dist_self] using (hG j).dist (hB j)
  filter_upwards [hd.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num))] with n hn
  exact hguard (p n) (N n) j hn
-- Select a common source time for all four tests in both environments.
private theorem shear_physical_diagonal
    (g₀ g₁ : GreensCDRP.NormalizedGreenFunction)
    (hg₀ : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction g₀)
    (hg₁ : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction g₁)
    (hck₀ : ∀ (r v d t y : ℝ) (hrd : r < d) (hdt : d < t),
      Integrable (fun u : ℝ => AppendixC.green g₀ d u t y hdt *
        AppendixC.green g₀ r v d u hrd) ∧
      AppendixC.green g₀ r v t y (hrd.trans hdt) =
        ∫ u : ℝ, AppendixC.green g₀ d u t y hdt * AppendixC.green g₀ r v d u hrd)
    (hck₁ : ∀ (r v d t y : ℝ) (hrd : r < d) (hdt : d < t),
      Integrable (fun u : ℝ => AppendixC.green g₁ d u t y hdt *
        AppendixC.green g₁ r v d u hrd) ∧
      AppendixC.green g₁ r v t y (hrd.trans hdt) =
        ∫ u : ℝ, AppendixC.green g₁ d u t y hdt * AppendixC.green g₁ r v d u hrd)
    (b₀ b₁ : SignedCocycle)
    (hr₀ : ∀ p : ℚ, is_dense_green_ratio_limit g₀ p (b₀ (p : ℝ) .minus))
    (hr₁ : ∀ p : ℚ, is_dense_green_ratio_limit g₁ p (b₁ (p : ℝ) .minus))
    (hs₀ : ∀ (lam : ℝ) (sig : BusemannSign) q,
      dense_signed_limit rationalBusemannSlopes (fun mu => b₀ mu.1 .minus)
        lam sig q (b₀ lam sig q))
    (hs₁ : ∀ (lam : ℝ) (sig : BusemannSign) q,
      dense_signed_limit rationalBusemannSlopes (fun mu => b₁ mu.1 .minus)
        lam sig q (b₁ lam sig q))
    (s : ℚ) (x₀ x₁ : ℝ) (t : Fin 4 → ℚ) (y₀ y₁ : Fin 4 → ℝ)
    (lam c r : ℝ) (sig : BusemannSign) :
    ∃ (p lo hi : ℕ → ℚ) (N : ℕ → ℕ) (v₀ vL vH : ℕ → Fin 4 → ℝ),
      (∀ n, -(N n : ℝ) < (s : ℝ)) ∧
      (∀ n, (lo n : ℝ) * (N n : ℝ) ≤
          ((p n : ℝ) + c) * (N n : ℝ) + c * r ∧
        ((p n : ℝ) + c) * (N n : ℝ) + c * r ≤ (hi n : ℝ) * (N n : ℝ)) ∧
      (∀ᶠ n in atTop, ∀ j,
        is_point_source_ratio g₀ (-(N n : ℝ)) ((p n : ℝ) * (N n : ℝ))
          (s : ℝ) x₀ (t j : ℝ) (y₀ j) (v₀ n j) ∧
        is_point_source_ratio g₁ (-(N n : ℝ)) ((lo n : ℝ) * (N n : ℝ))
          (s : ℝ) x₁ (t j : ℝ) (y₁ j) (vL n j) ∧
        is_point_source_ratio g₁ (-(N n : ℝ)) ((hi n : ℝ) * (N n : ℝ))
          (s : ℝ) x₁ (t j : ℝ) (y₁ j) (vH n j)) ∧
      (∀ j, Tendsto (fun n => v₀ n j) atTop
        (𝓝 (Real.exp (b₀ lam sig (((s : ℝ), x₀), ((t j : ℝ), y₀ j)))))) ∧
      (∀ j, Tendsto (fun n => vL n j) atTop
        (𝓝 (Real.exp (b₁ (lam + c) sig (((s : ℝ), x₁), ((t j : ℝ), y₁ j)))))) ∧
      (∀ j, Tendsto (fun n => vH n j) atTop
        (𝓝 (Real.exp (b₁ (lam + c) sig (((s : ℝ), x₁), ((t j : ℝ), y₁ j)))))) := by
  -- The four rational-time tests have real spatial endpoints.
  obtain ⟨F₀, hv₀, hf₀⟩ := shear_physical_ratio_limits g₀ hg₀ hck₀ b₀ hr₀ s x₀ t y₀
  obtain ⟨F₁, hv₁, hf₁⟩ := shear_physical_ratio_limits g₁ hg₁ hck₁ b₁ hr₁ s x₁ t y₁
  let B₀ : ℚ → Fin 4 → ℝ := fun p j =>
    Real.exp (b₀ (p : ℝ) .minus (((s : ℝ), x₀), ((t j : ℝ), y₀ j)))
  let B₁ : ℚ → Fin 4 → ℝ := fun p j =>
    Real.exp (b₁ (p : ℝ) .minus (((s : ℝ), x₁), ((t j : ℝ), y₁ j)))
  let A₀ : Fin 4 → ℝ := fun j =>
    Real.exp (b₀ lam sig (((s : ℝ), x₀), ((t j : ℝ), y₀ j)))
  let A₁ : Fin 4 → ℝ := fun j =>
    Real.exp (b₁ (lam + c) sig (((s : ℝ), x₁), ((t j : ℝ), y₁ j)))
  let P₀ : ℚ → ℕ → Fin 4 → Prop := fun p m j => is_point_source_ratio g₀ (-(m : ℝ)) ((p : ℝ) * (m : ℝ))
    (s : ℝ) x₀ (t j : ℝ) (y₀ j) (F₀ p m j)
  let P₁ : ℚ → ℕ → Fin 4 → Prop := fun p m j => is_point_source_ratio g₁ (-(m : ℝ)) ((p : ℝ) * (m : ℝ))
    (s : ℝ) x₁ (t j : ℝ) (y₁ j) (F₁ p m j)
  obtain ⟨G₀, hg₀', hguard₀⟩ := shear_guard_ratio_sequence F₀ B₀ P₀ hv₀ hf₀
  obtain ⟨G₁, hg₁', hguard₁⟩ := shear_guard_ratio_sequence F₁ B₁ P₁ hv₁ hf₁
  let σ : ℝ := match sig with | .minus => -1 | .plus => 1
  have hσ : σ = 1 ∨ σ = -1 := by cases sig <;> simp only [σ, or_true, true_or]
  have hside₀ : ∀ p : ℕ → ℚ, (∀ n, 0 < σ * ((p n : ℝ) - lam)) →
      Tendsto (fun n => (p n : ℝ)) atTop (𝓝 lam) →
      ∀ j, Tendsto (fun n => B₀ (p n) j) atTop (𝓝 (A₀ j)) := by
    intro p hp ht j
    apply shear_dense_side_limit b₀ lam sig _ (hs₀ lam sig _) p _ ht
    cases sig <;> simpa only [σ] using hp
  have hside₁ : ∀ p : ℕ → ℚ, (∀ n, 0 < σ * ((p n : ℝ) - (lam + c))) →
      Tendsto (fun n => (p n : ℝ)) atTop (𝓝 (lam + c)) →
      ∀ j, Tendsto (fun n => B₁ (p n) j) atTop (𝓝 (A₁ j)) := by
    intro p hp ht j
    apply shear_dense_side_limit b₁ (lam + c) sig _ (hs₁ (lam + c) sig _) p _ ht
    cases sig <;> simpa only [σ] using hp
  -- A single diagonal simultaneously selects all twelve numerical limits.
  obtain ⟨p, lo, hi, N, _, htime, hp, hlo, hhi, hpconv, hloconv, hhiconv,
    hbr, hG₀, hGL, hGH⟩ := shear_slope_common_diagonal lam c r (s : ℝ) σ hσ
      G₀ G₁ B₀ B₁ A₀ A₁ hg₀' hg₁' hside₀ hside₁
  have hvalid₀ := shear_guard_eventually_valid G₀ B₀
    (fun p m j => P₀ p m j ∧ G₀ p m j = F₀ p m j) hguard₀ p N A₀ hG₀
    (hside₀ p hp hpconv)
  have hvalidL := shear_guard_eventually_valid G₁ B₁
    (fun p m j => P₁ p m j ∧ G₁ p m j = F₁ p m j) hguard₁ lo N A₁ hGL
    (hside₁ lo hlo hloconv)
  have hvalidH := shear_guard_eventually_valid G₁ B₁
    (fun p m j => P₁ p m j ∧ G₁ p m j = F₁ p m j) hguard₁ hi N A₁ hGH
    (hside₁ hi hhi hhiconv)
  refine ⟨p, lo, hi, N, (fun n j => G₀ (p n) (N n) j),
    (fun n j => G₁ (lo n) (N n) j), (fun n j => G₁ (hi n) (N n) j),
    htime, hbr, ?_, hG₀, hGL, hGH⟩
  filter_upwards [hvalid₀, hvalidL, hvalidH] with n h₀ hL hH
  intro j
  have h0 := h₀ j
  have hL' := hL j
  have hH' := hH j
  dsimp only [P₀] at h0
  dsimp only [P₁] at hL' hH'
  rw [h0.2, hL'.2, hH'.2]
  exact ⟨h0.1, hL'.1, hH'.1⟩
-- The four physical tests supply all eight limits in the bracket transfer.
private theorem shear_physical_transfer
    (g : GreensCDRP.NormalizedGreenFunction)
    (hg : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction g)
    (hck : ∀ (r v d t y : ℝ) (hrd : r < d) (hdt : d < t),
      Integrable (fun u : ℝ => AppendixC.green g d u t y hdt *
        AppendixC.green g r v d u hrd) ∧
      AppendixC.green g r v t y (hrd.trans hdt) =
        ∫ u : ℝ, AppendixC.green g d u t y hdt * AppendixC.green g r v d u hrd)
    (s t x y : ℝ) (hst : s < t) (a lo mid hi : ℕ → ℝ)
    (ha : ∀ n, a n < s) (hlm : ∀ n, lo n ≤ mid n) (hmh : ∀ n, mid n ≤ hi n)
    (vL vH : ℕ → Fin 4 → ℝ) (Aminus Aplus T U : ℝ)
    (hAminus : 0 < Aminus) (hAplus : 0 < Aplus)
    (hphysical : ∀ᶠ n in atTop, ∀ j,
      is_point_source_ratio g (a n) (lo n) s x (![s,s,t,t] j)
        (![x - 1,x + 1,y,y + 1] j) (vL n j) ∧
      is_point_source_ratio g (a n) (hi n) s x (![s,s,t,t] j)
        (![x - 1,x + 1,y,y + 1] j) (vH n j))
    (hL : ∀ j, Tendsto (fun n => vL n j) atTop (𝓝 (![Aminus,Aplus,T,U] j)))
    (hH : ∀ j, Tendsto (fun n => vH n j) atTop (𝓝 (![Aminus,Aplus,T,U] j))) :
    Tendsto (fun n => AppendixC.green g (a n) (mid n) t y ((ha n).trans hst) /
      AppendixC.green g (a n) (mid n) s x (ha n)) atTop (𝓝 T) := by
  have hL0 : Tendsto (fun n => AppendixC.green g (a n) (lo n) s (x - 1) (ha n) /
      AppendixC.green g (a n) (lo n) s x (ha n)) atTop (𝓝 Aminus) := by
    apply (hL 0).congr'
    filter_upwards [hphysical] with n hn
    exact (hn 0).1.2.2.2
  have hH0 : Tendsto (fun n => AppendixC.green g (a n) (hi n) s (x - 1) (ha n) /
      AppendixC.green g (a n) (hi n) s x (ha n)) atTop (𝓝 Aminus) := by
    apply (hH 0).congr'
    filter_upwards [hphysical] with n hn
    exact (hn 0).2.2.2.2
  have hL1 : Tendsto (fun n => AppendixC.green g (a n) (lo n) s (x + 1) (ha n) /
      AppendixC.green g (a n) (lo n) s x (ha n)) atTop (𝓝 Aplus) := by
    apply (hL 1).congr'
    filter_upwards [hphysical] with n hn
    exact (hn 1).1.2.2.2
  have hH1 : Tendsto (fun n => AppendixC.green g (a n) (hi n) s (x + 1) (ha n) /
      AppendixC.green g (a n) (hi n) s x (ha n)) atTop (𝓝 Aplus) := by
    apply (hH 1).congr'
    filter_upwards [hphysical] with n hn
    exact (hn 1).2.2.2.2
  have hL2 : Tendsto (fun n => AppendixC.green g (a n) (lo n) t y ((ha n).trans hst) /
      AppendixC.green g (a n) (lo n) s x (ha n)) atTop (𝓝 T) := by
    apply (hL 2).congr'
    filter_upwards [hphysical] with n hn
    exact (hn 2).1.2.2.2
  have hH2 : Tendsto (fun n => AppendixC.green g (a n) (hi n) t y ((ha n).trans hst) /
      AppendixC.green g (a n) (hi n) s x (ha n)) atTop (𝓝 T) := by
    apply (hH 2).congr'
    filter_upwards [hphysical] with n hn
    exact (hn 2).2.2.2.2
  have hL3 : Tendsto (fun n => AppendixC.green g (a n) (lo n) t (y + 1) ((ha n).trans hst) /
      AppendixC.green g (a n) (lo n) s x (ha n)) atTop (𝓝 U) := by
    apply (hL 3).congr'
    filter_upwards [hphysical] with n hn
    exact (hn 3).1.2.2.2
  have hH3 : Tendsto (fun n => AppendixC.green g (a n) (hi n) t (y + 1) ((ha n).trans hst) /
      AppendixC.green g (a n) (hi n) s x (ha n)) atTop (𝓝 U) := by
    apply (hH 3).congr'
    filter_upwards [hphysical] with n hn
    exact (hn 3).2.2.2.2
  exact green_shear_bracket_transfer g hg hck s t x y hst a lo mid hi ha hlm hmh
    Aminus Aplus T U hAminus hAplus hL0 hH0 hL1 hH1 hL2 hH2 hL3 hH3
-- At ordered rational times, compare the finite shear ratio with the transferred limit.
private theorem shear_ordered_rational
    (g₀ g₁ : GreensCDRP.NormalizedGreenFunction)
    (hg₀ : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction g₀)
    (hg₁ : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction g₁)
    (hck₀ : ∀ (r v d t y : ℝ) (hrd : r < d) (hdt : d < t),
      Integrable (fun u : ℝ => AppendixC.green g₀ d u t y hdt *
        AppendixC.green g₀ r v d u hrd) ∧
      AppendixC.green g₀ r v t y (hrd.trans hdt) =
        ∫ u : ℝ, AppendixC.green g₀ d u t y hdt * AppendixC.green g₀ r v d u hrd)
    (hck₁ : ∀ (r v d t y : ℝ) (hrd : r < d) (hdt : d < t),
      Integrable (fun u : ℝ => AppendixC.green g₁ d u t y hdt *
        AppendixC.green g₁ r v d u hrd) ∧
      AppendixC.green g₁ r v t y (hrd.trans hdt) =
        ∫ u : ℝ, AppendixC.green g₁ d u t y hdt * AppendixC.green g₁ r v d u hrd)
    (b₀ b₁ : SignedCocycle)
    (hr₀ : ∀ p : ℚ, is_dense_green_ratio_limit g₀ p (b₀ (p : ℝ) .minus))
    (hr₁ : ∀ p : ℚ, is_dense_green_ratio_limit g₁ p (b₁ (p : ℝ) .minus))
    (hs₀ : ∀ (lam : ℝ) (sig : BusemannSign) q,
      dense_signed_limit rationalBusemannSlopes (fun mu => b₀ mu.1 .minus)
        lam sig q (b₀ lam sig q))
    (hs₁ : ∀ (lam : ℝ) (sig : BusemannSign) q,
      dense_signed_limit rationalBusemannSlopes (fun mu => b₁ mu.1 .minus)
        lam sig q (b₁ lam sig q))
    (r c : ℝ)
    (hshear : ∀ (a z s x t y v : ℝ),
      is_point_source_ratio g₀ a z s x t y v ↔
      is_point_source_ratio g₁ a (z - c * (a - r)) s (x - c * (s - r))
        t (y - c * (t - r))
        (Real.exp (c * (y - x) - c ^ 2 / 2 * (t - s)) * v))
    (s t : ℚ) (hst : (s : ℝ) < (t : ℝ)) (x y lam : ℝ) (sig : BusemannSign) :
    b₁ (lam + c) sig (((s : ℝ), x - c * ((s : ℝ) - r)),
        ((t : ℝ), y - c * ((t : ℝ) - r))) =
      b₀ lam sig (((s : ℝ), x), ((t : ℝ), y)) +
        (c * (y - x) - c ^ 2 / 2 * ((t : ℝ) - (s : ℝ))) := by
  let x' := x - c * ((s : ℝ) - r)
  let y' := y - c * ((t : ℝ) - r)
  let ts : Fin 4 → ℚ := ![s,s,t,t]
  let ys₀ : Fin 4 → ℝ := ![x - 1,x + 1,y,y + 1]
  let ys₁ : Fin 4 → ℝ := ![x' - 1,x' + 1,y',y' + 1]
  obtain ⟨p, lo, hi, N, v₀, vL, vH, htime, hbr, hv, hv₀, hvL, hvH⟩ :=
    shear_physical_diagonal g₀ g₁ hg₀ hg₁ hck₀ hck₁ b₀ b₁ hr₀ hr₁ hs₀ hs₁
      s x x' ts ys₀ ys₁ lam c r sig
  let a : ℕ → ℝ := fun n => -(N n : ℝ)
  let L : ℕ → ℝ := fun n => (lo n : ℝ) * (N n : ℝ)
  let M : ℕ → ℝ := fun n => ((p n : ℝ) + c) * (N n : ℝ) + c * r
  let H : ℕ → ℝ := fun n => (hi n : ℝ) * (N n : ℝ)
  let am := Real.exp (b₁ (lam + c) sig (((s : ℝ), x'), ((s : ℝ), x' - 1)))
  let ap := Real.exp (b₁ (lam + c) sig (((s : ℝ), x'), ((s : ℝ), x' + 1)))
  let T := Real.exp (b₁ (lam + c) sig (((s : ℝ), x'), ((t : ℝ), y')))
  let U := Real.exp (b₁ (lam + c) sig (((s : ℝ), x'), ((t : ℝ), y' + 1)))
  have hphysical : ∀ᶠ n in atTop, ∀ j,
      is_point_source_ratio g₁ (a n) (L n) (s : ℝ) x' (![ (s : ℝ), (s : ℝ), (t : ℝ), (t : ℝ)] j)
        (![x' - 1,x' + 1,y',y' + 1] j) (vL n j) ∧
      is_point_source_ratio g₁ (a n) (H n) (s : ℝ) x' (![ (s : ℝ), (s : ℝ), (t : ℝ), (t : ℝ)] j)
        (![x' - 1,x' + 1,y',y' + 1] j) (vH n j) := by
    filter_upwards [hv] with n hn
    intro j
    have h := hn j
    fin_cases j <;> simpa only [a, L, H, ts, ys₁, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three] using ⟨h.2.1, h.2.2⟩
  have hL : ∀ j, Tendsto (fun n => vL n j) atTop (𝓝 (![am,ap,T,U] j)) := by
    intro j
    have h := hvL j
    fin_cases j <;> simpa [ts, ys₁, am, ap, T, U] using h
  have hH : ∀ j, Tendsto (fun n => vH n j) atTop (𝓝 (![am,ap,T,U] j)) := by
    intro j
    have h := hvH j
    fin_cases j <;> simpa [ts, ys₁, am, ap, T, U] using h
  have hmid := shear_physical_transfer g₁ hg₁ hck₁ (s : ℝ) (t : ℝ) x' y' hst
    a L M H htime (fun n => (hbr n).1) (fun n => (hbr n).2)
    vL vH am ap T U (Real.exp_pos _) (Real.exp_pos _) hphysical hL hH
  have hevent : (fun n => Real.exp (c * (y - x) - c ^ 2 / 2 * ((t : ℝ) - (s : ℝ))) * v₀ n 2) =ᶠ[atTop]
      (fun n => AppendixC.green g₁ (a n) (M n) (t : ℝ) y' ((htime n).trans hst) /
        AppendixC.green g₁ (a n) (M n) (s : ℝ) x' (htime n)) := by
    filter_upwards [hv] with n hn
    have h := (hshear (a n) ((p n : ℝ) * (N n : ℝ)) (s : ℝ) x (t : ℝ) y (v₀ n 2)).mp
      (by simpa [a, ts, ys₀] using (hn 2).1)
    have hsource : (p n : ℝ) * (N n : ℝ) - c * (a n - r) = M n := by
      dsimp only [a, M]; ring
    simpa only [hsource, x', y'] using h.2.2.2
  have horig := hv₀ 2
  have hscale := (tendsto_const_nhds (x := Real.exp (c * (y - x) -
    c ^ 2 / 2 * ((t : ℝ) - (s : ℝ))))).mul horig
  have heq := tendsto_nhds_unique (hscale.congr' hevent) hmid
  apply Real.exp_injective
  rw [Real.exp_add]
  simpa [T, ts, ys₀, x', y', mul_comm] using heq.symm
-- Reversing two physical ratios gives the signed cocycle's endpoint antisymmetry.
private theorem shear_rational_antisymm
    (g : GreensCDRP.NormalizedGreenFunction)
    (hg : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction g)
    (hck : ∀ (r v d t y : ℝ) (hrd : r < d) (hdt : d < t),
      Integrable (fun u : ℝ => AppendixC.green g d u t y hdt *
        AppendixC.green g r v d u hrd) ∧
      AppendixC.green g r v t y (hrd.trans hdt) =
        ∫ u : ℝ, AppendixC.green g d u t y hdt * AppendixC.green g r v d u hrd)
    (b : SignedCocycle)
    (hr : ∀ p : ℚ, is_dense_green_ratio_limit g p (b (p : ℝ) .minus))
    (hs : ∀ (lam : ℝ) (sig : BusemannSign) q,
      dense_signed_limit rationalBusemannSlopes (fun mu => b mu.1 .minus)
        lam sig q (b lam sig q))
    (s t : ℚ) (x y lam : ℝ) (sig : BusemannSign) :
    b lam sig (((s : ℝ), x), ((t : ℝ), y)) +
      b lam sig (((t : ℝ), y), ((s : ℝ), x)) = 0 := by
  have hrat (p : ℚ) :
      Real.exp (b (p : ℝ) .minus (((s : ℝ), x), ((t : ℝ), y))) *
        Real.exp (b (p : ℝ) .minus (((t : ℝ), y), ((s : ℝ), x))) = 1 := by
    obtain ⟨v, hv, hvl⟩ := green_ratio_limit_real_space g hg hck p _ (hr p) s t x y
    obtain ⟨w, hw, hwl⟩ := green_ratio_limit_real_space g hg hck p _ (hr p) t s y x
    have he : (fun n => v n * w n) =ᶠ[atTop] (fun _ => (1 : ℝ)) := by
      filter_upwards [hv, hw] with n hn hm
      obtain ⟨_, _, hp, hvn⟩ := hn
      obtain ⟨_, _, hq, hwn⟩ := hm
      rw [hvn, hwn]
      rw [div_mul_div_cancel₀ (ne_of_gt hp), div_self (ne_of_gt hq)]
    have hconst : Tendsto (fun n => v n * w n) atTop (𝓝 (1 : ℝ)) :=
      tendsto_const_nhds.congr' he.symm
    exact tendsto_nhds_unique (hvl.mul hwl) hconst
  have hex : ∃ p : ℕ → ℚ,
      (∀ n, 0 < (match sig with | .minus => (-1 : ℝ) | .plus => 1) *
        ((p n : ℝ) - lam)) ∧ Tendsto (fun n => (p n : ℝ)) atTop (𝓝 lam) := by
    cases sig with
    | minus =>
      obtain ⟨p, _, hp, ht⟩ := Real.exists_seq_rat_strictMono_tendsto lam
      exact ⟨p, (fun n => by simpa only [neg_one_mul, neg_sub, sub_pos] using hp n), ht⟩
    | plus =>
      obtain ⟨p, _, hp, ht⟩ := Real.exists_seq_rat_strictAnti_tendsto lam
      exact ⟨p, (fun n => by simpa only [one_mul, sub_pos] using hp n), ht⟩
  obtain ⟨p, hp, ht⟩ := hex
  have h₁ := shear_dense_side_limit b lam sig (((s : ℝ), x), ((t : ℝ), y))
    (hs lam sig _) p (by cases sig <;> simpa using hp) ht
  have h₂ := shear_dense_side_limit b lam sig (((t : ℝ), y), ((s : ℝ), x))
    (hs lam sig _) p (by cases sig <;> simpa using hp) ht
  have hprod := h₁.mul h₂
  have he : (fun n => Real.exp (b (p n : ℝ) .minus (((s : ℝ), x), ((t : ℝ), y))) *
      Real.exp (b (p n : ℝ) .minus (((t : ℝ), y), ((s : ℝ), x)))) =ᶠ[atTop]
      (fun _ => (1 : ℝ)) := Eventually.of_forall (fun n => hrat (p n))
  have hconst : Tendsto _ atTop (𝓝 (1 : ℝ)) := tendsto_const_nhds.congr' he.symm
  have h := tendsto_nhds_unique hprod hconst
  apply Real.exp_injective
  rw [Real.exp_add, h, Real.exp_zero]
/-- CDRP Busemann shear covariance on one completed full-measure event
(`thm:bcov`, `bus-shear`). -/
theorem busemann_shear_covariance_assembly
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) (r c : ℝ) :
    ∃ E : Set HermiteSobolev.HDual,
      @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
      HermiteSobolev.completedMeasure P.1 E = 1 ∧
      ∀ (s x t y lam : ℝ) (sig : BusemannSign) (ω : HermiteSobolev.HDual), ω ∈ E →
        signedCocycleShear r c (B (HermiteSobolev.dualSymmetry R (.shear r c) ω))
          lam sig ((s,x),(t,y)) = B ω lam sig ((s,x),(t,y)) := by
  have hall : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
      ∀ (s x t y lam : ℝ) (sig : BusemannSign),
        signedCocycleShear r c (B (HermiteSobolev.dualSymmetry R (.shear r c) ω))
          lam sig ((s,x),(t,y)) = B ω lam sig ((s,x),(t,y)) := by
    filter_upwards [shear_common_event ι U R P W hW hrecall Z hZ B hB r c] with ω hω
    let e := HermiteSobolev.dualSymmetry R (.shear r c) ω
    have h₀ := hω.1 ω (by simp)
    have h₁ := hω.1 e (by simp [e])
    intro s x t y lam sig
    have hord (u v : ℚ) (huv : (u : ℝ) < (v : ℝ)) :
        signedCocycleShear r c (B e) lam sig (((u : ℝ), x), ((v : ℝ), y)) =
          B ω lam sig (((u : ℝ), x), ((v : ℝ), y)) := by
      have h := shear_ordered_rational (Z ω) (Z e) h₀.2.2.1 h₁.2.2.1
        h₀.2.2.2 h₁.2.2.2 (B ω) (B e) h₀.1 h₁.1 h₀.2.1 h₁.2.1
        r c hω.2 u v huv x y lam sig
      change B e (lam + c) sig (((u : ℝ), x - c * ((u : ℝ) - r)),
          ((v : ℝ), y - c * ((v : ℝ) - r))) -
          (c * (y - x) - c ^ 2 / 2 * ((v : ℝ) - (u : ℝ))) = _
      linarith only [h]
    have hrat (u v : ℚ) :
        signedCocycleShear r c (B e) lam sig (((u : ℝ), x), ((v : ℝ), y)) =
          B ω lam sig (((u : ℝ), x), ((v : ℝ), y)) := by
      rcases lt_trichotomy (u : ℝ) (v : ℝ) with huv | huv | huv
      · exact hord u v huv
      · obtain ⟨q, _, hq, hqconv⟩ := Real.exists_seq_rat_strictAnti_tendsto (u : ℝ)
        have hleft : Tendsto (fun n => signedCocycleShear r c (B e) lam sig
            (((u : ℝ), x), (((q n : ℚ) : ℝ), y))) atTop
            (𝓝 (signedCocycleShear r c (B e) lam sig (((u : ℝ), x), ((u : ℝ), y)))) := by
          exact ((signedCocycleShear r c (B e) lam sig).continuous.tendsto _).comp
            ((tendsto_const_nhds.prodMk_nhds tendsto_const_nhds).prodMk_nhds
              (hqconv.prodMk_nhds tendsto_const_nhds))
        have hright : Tendsto (fun n => B ω lam sig
            (((u : ℝ), x), (((q n : ℚ) : ℝ), y))) atTop
            (𝓝 (B ω lam sig (((u : ℝ), x), ((u : ℝ), y)))) := by
          exact ((B ω lam sig).continuous.tendsto _).comp
            ((tendsto_const_nhds.prodMk_nhds tendsto_const_nhds).prodMk_nhds
              (hqconv.prodMk_nhds tendsto_const_nhds))
        have he : (fun n => signedCocycleShear r c (B e) lam sig
            (((u : ℝ), x), (((q n : ℚ) : ℝ), y))) =ᶠ[atTop]
            (fun n => B ω lam sig (((u : ℝ), x), (((q n : ℚ) : ℝ), y))) :=
          Eventually.of_forall (fun n => hord u (q n) (hq n))
        have h := tendsto_nhds_unique (hleft.congr' he) hright
        simpa only [← huv] using h
      · have h := shear_ordered_rational (Z ω) (Z e) h₀.2.2.1 h₁.2.2.1
          h₀.2.2.2 h₁.2.2.2 (B ω) (B e) h₀.1 h₁.1 h₀.2.1 h₁.2.1
          r c hω.2 v u huv y x lam sig
        have ha := shear_rational_antisymm (Z ω) h₀.2.2.1 h₀.2.2.2 (B ω)
          h₀.1 h₀.2.1 u v x y lam sig
        have hb := shear_rational_antisymm (Z e) h₁.2.2.1 h₁.2.2.2 (B e)
          h₁.1 h₁.2.1 u v (x - c * ((u : ℝ) - r))
          (y - c * ((v : ℝ) - r)) (lam + c) sig
        change B e (lam + c) sig (((u : ℝ), x - c * ((u : ℝ) - r)),
          ((v : ℝ), y - c * ((v : ℝ) - r))) -
          (c * (y - x) - c ^ 2 / 2 * ((v : ℝ) - (u : ℝ))) = _
        linarith only [h, ha, hb]
    -- Continuity extends the countable rational time grid to all real times.
    let f : ℝ × ℝ → ℝ := fun z => signedCocycleShear r c (B e) lam sig ((z.1,x),(z.2,y))
    let g : ℝ × ℝ → ℝ := fun z => B ω lam sig ((z.1,x),(z.2,y))
    have hf : Continuous f := (signedCocycleShear r c (B e) lam sig).continuous.comp (by fun_prop)
    have hg : Continuous g := (B ω lam sig).continuous.comp (by fun_prop)
    have hd : DenseRange (fun z : ℚ × ℚ => ((z.1 : ℝ), (z.2 : ℝ))) :=
      Rat.denseRange_cast.prodMap Rat.denseRange_cast
    have heq := hd.equalizer hf hg (funext (fun z => hrat z.1 z.2))
    exact congrFun heq (s,t)
  -- Completion supplies a measurable full-measure subset of the good event.
  let : IsProbabilityMeasure P.1 := P.property.1
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) := ⟨measure_univ (μ := P.1)⟩
  obtain ⟨N, hN, hmN, hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hall)
  refine ⟨Nᶜ, hmN.compl, (prob_compl_eq_one_iff hmN).mpr hnull, ?_⟩
  intro s x t y lam sig ω hω
  have hgood : ∀ (s x t y lam : ℝ) (sig : BusemannSign),
      signedCocycleShear r c (B (HermiteSobolev.dualSymmetry R (.shear r c) ω))
        lam sig ((s,x),(t,y)) = B ω lam sig ((s,x),(t,y)) := by
    by_contra hbad
    exact hω (hN hbad)
  exact hgood s x t y lam sig
end KPZErgodicity
end
