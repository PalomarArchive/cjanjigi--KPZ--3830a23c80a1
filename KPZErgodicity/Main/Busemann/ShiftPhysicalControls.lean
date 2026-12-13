module

public import KPZErgodicity.Main.Busemann.ShiftCommonEvent
public import KPZErgodicity.Main.Busemann.ShiftSlopeDiagonal

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace KPZErgodicity

/-- The real-time ratio clause of `busemann_shift_common_event` remains physical
and retains its limit after a fixed source-index shift. This is the reindexing
used in source-time plan step 3 before `shift_slope_countable_diagonal`. -/
theorem shift_physical_ratio_reindex
    (g : GreensCDRP.NormalizedGreenFunction) (b : SignedCocycle)
    (hrec : ∀ p : ℚ, is_dense_green_ratio_limit g p (b (p : ℝ) .minus))
    (hratio : ∀ (p : ℚ) (c : ContinuousCocycle),
      is_dense_green_ratio_limit g p c → ∀ s t x y : ℝ,
      ∃ v : ℕ → ℝ,
        (∀ᶠ n : ℕ in atTop, is_point_source_ratio g (-((n : ℝ) + 1))
          ((p : ℝ) * ((n : ℝ) + 1)) s x t y (v n)) ∧
        Tendsto v atTop (𝓝 (Real.exp (c ((s,x),(t,y))))))
    (K : ℕ) (s x t y : ℝ) :
    ∃ v : ℚ → ℕ → ℝ,
      (∀ p : ℚ, ∀ᶠ n : ℕ in atTop,
        is_point_source_ratio g (-(((n + K : ℕ) : ℝ) + 1))
          ((p : ℝ) * (((n + K : ℕ) : ℝ) + 1)) s x t y (v p n)) ∧
      ∀ p : ℚ, Tendsto (v p) atTop
        (𝓝 (Real.exp (b (p : ℝ) .minus ((s,x),(t,y))))) := by
  classical
  -- Choose the common-event witnesses at each rational slope.
  choose w hw ht using fun p => hratio p (b (p : ℝ) .minus) (hrec p) s t x y
  refine ⟨fun p n => w p (n + K), ?_, ?_⟩
  · intro p
    exact (tendsto_add_atTop_nat K).eventually (hw p)
  · intro p
    exact (ht p).comp (tendsto_add_atTop_nat K)


-- Signed reconstruction supplies the moving rational-slope limits.
private theorem shift_dense_side_limit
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

/-- At a fixed rational slope, the real-time ratio clause of
`busemann_shift_common_event` controls any finite initial family of endpoints
simultaneously. This is the finite selection used in source-time plan step 3,
before applying `shift_slope_countable_diagonal`. -/
theorem shift_physical_ratio_finite_family
    (g : GreensCDRP.NormalizedGreenFunction) (b : SignedCocycle)
    (hrec : ∀ p : ℚ, is_dense_green_ratio_limit g p (b (p : ℝ) .minus))
    (hratio : ∀ (p : ℚ) (c : ContinuousCocycle),
      is_dense_green_ratio_limit g p c → ∀ s t x y : ℝ,
      ∃ v : ℕ → ℝ,
        (∀ᶠ n : ℕ in atTop, is_point_source_ratio g (-((n : ℝ) + 1))
          ((p : ℝ) * ((n : ℝ) + 1)) s x t y (v n)) ∧
        Tendsto v atTop (𝓝 (Real.exp (c ((s,x),(t,y))))))
    (K : ℕ) (s x : ℝ) (t y : ℕ → ℝ) :
    ∃ v : ℚ → ℕ → ℕ → ℝ, ∀ (p : ℚ) (j : ℕ) (ε : ℝ), 0 < ε →
      ∀ᶠ n : ℕ in atTop, ∀ k ≤ j,
        is_point_source_ratio g (-(((n + K : ℕ) : ℝ) + 1))
          ((p : ℝ) * (((n + K : ℕ) : ℝ) + 1)) s x (t k) (y k) (v p n k) ∧
        |v p n k - Real.exp (b (p : ℝ) .minus ((s,x),(t k,y k)))| < ε := by
  classical
  -- Choose one witness sequence for each endpoint and rational slope.
  have hw k := shift_physical_ratio_reindex g b hrec hratio K s x (t k) (y k)
  choose v hv ht using hw
  refine ⟨fun p n k => v k p n, ?_⟩
  intro p j ε hε
  -- Intersect the validity and error events over the finite family.
  have hfin : ∀ᶠ n : ℕ in atTop, ∀ k ∈ Finset.range (j + 1),
      is_point_source_ratio g (-(((n + K : ℕ) : ℝ) + 1))
        ((p : ℝ) * (((n + K : ℕ) : ℝ) + 1)) s x (t k) (y k) (v k p n) ∧
      |v k p n - Real.exp (b (p : ℝ) .minus ((s,x),(t k,y k)))| < ε := by
    apply (eventually_all_finset _).2
    intro k _
    have he := Metric.tendsto_nhds.1 (ht k p) ε hε
    filter_upwards [hv k p, he] with n hn he
    exact ⟨hn, by simpa only [Real.dist_eq] using he⟩
  filter_upwards [hfin] with n hn k hk
  exact hn k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))


/-- The ratio part of source-time plan step 3: the real-time ratio and signed
reconstruction clauses of `busemann_shift_common_event`, together with
`shift_slope_countable_diagonal`, give two physical outer rays controlled at
all endpoints in a growing finite family. -/
theorem shift_physical_outer_ratio_diagonal
    (g : GreensCDRP.NormalizedGreenFunction) (b : SignedCocycle)
    (hrec : ∀ p : ℚ, is_dense_green_ratio_limit g p (b (p : ℝ) .minus))
    (hratio : ∀ (p : ℚ) (c : ContinuousCocycle),
      is_dense_green_ratio_limit g p c → ∀ s t x y : ℝ,
      ∃ v : ℕ → ℝ,
        (∀ᶠ n : ℕ in atTop, is_point_source_ratio g (-((n : ℝ) + 1))
          ((p : ℝ) * ((n : ℝ) + 1)) s x t y (v n)) ∧
        Tendsto v atTop (𝓝 (Real.exp (c ((s,x),(t,y))))))
    (hsigned : ∀ (lam : ℝ) (sig : BusemannSign) q,
      dense_signed_limit rationalBusemannSlopes (fun mu => b mu.1 .minus)
        lam sig q (b lam sig q))
    (K : ℕ) (s x : ℝ) (t y : ℕ → ℝ) (lam : ℝ) (sig : BusemannSign)
    (G : ℚ → ℚ → ℚ → ℕ → ℕ → Prop)
    (hG : ∀ l p h, l < p → p < h → ∀ j, ∀ᶠ n in atTop, G l p h j n) :
    ∃ (lo p hi : ℕ → ℚ) (N : ℕ → ℕ) (v : ℚ → ℕ → ℕ → ℝ),
      StrictMono N ∧ (∀ j, j ≤ N j ∧ G (lo j) (p j) (hi j) j (N j)) ∧
      (∀ j, lo j < p j ∧ p j < hi j ∧
        0 < (match sig with | .minus => (-1 : ℝ) | .plus => 1) * ((lo j : ℝ) - lam) ∧
        0 < (match sig with | .minus => (-1 : ℝ) | .plus => 1) * ((p j : ℝ) - lam) ∧
        0 < (match sig with | .minus => (-1 : ℝ) | .plus => 1) * ((hi j : ℝ) - lam)) ∧
      Tendsto (fun j => (lo j : ℝ)) atTop (𝓝 lam) ∧
      Tendsto (fun j => (p j : ℝ)) atTop (𝓝 lam) ∧
      Tendsto (fun j => (hi j : ℝ)) atTop (𝓝 lam) ∧
      (∀ j k, k ≤ 4 * (j + 1) + 4 → ∀ q ∈ ({lo j, hi j} : Set ℚ),
        is_point_source_ratio g (-(((N j + K : ℕ) : ℝ) + 1))
          ((q : ℝ) * (((N j + K : ℕ) : ℝ) + 1)) s x (t k) (y k) (v q (N j) k) ∧
        |v q (N j) k - Real.exp (b (q : ℝ) .minus ((s,x),(t k,y k)))| <
          1 / ((j : ℝ) + 1)) ∧
      (∀ k, Tendsto (fun j => v (lo j) (N j) k) atTop
        (𝓝 (Real.exp (b lam sig ((s,x),(t k,y k)))))) ∧
      ∀ k, Tendsto (fun j => v (hi j) (N j) k) atTop
        (𝓝 (Real.exp (b lam sig ((s,x),(t k,y k))))) := by
  classical
  obtain ⟨v, hv⟩ := shift_physical_ratio_finite_family g b hrec hratio K s x t y
  let σ : ℝ := match sig with | .minus => -1 | .plus => 1
  have hσ : σ = 1 ∨ σ = -1 := by cases sig <;> simp only [σ, or_true, true_or]
  -- Pick rational triples before choosing the source indices.
  obtain ⟨lo, p, hi, horder, hlo, hp, hhi, hdiag⟩ :=
    shift_slope_countable_diagonal lam σ hσ
  let good : ℕ → ℕ → Prop := fun j n => G (lo j) (p j) (hi j) j n ∧ ∀ k ≤ 4 * (j + 1) + 4,
    ∀ q ∈ ({lo j, hi j} : Set ℚ),
      is_point_source_ratio g (-(((n + K : ℕ) : ℝ) + 1))
        ((q : ℝ) * (((n + K : ℕ) : ℝ) + 1)) s x (t k) (y k) (v q n k) ∧
      |v q n k - Real.exp (b (q : ℝ) .minus ((s,x),(t k,y k)))| <
        1 / ((j : ℝ) + 1)
  have hgood : ∀ j, ∀ᶠ n in atTop, good j n := by
    intro j
    have he : 0 < 1 / ((j : ℝ) + 1) := by positivity
    filter_upwards [hG (lo j) (p j) (hi j) (horder j).1 (horder j).2.1 j,
      hv (lo j) (4 * (j + 1) + 4) _ he, hv (hi j) (4 * (j + 1) + 4) _ he] with n hg hl hh
    refine ⟨hg, ?_⟩
    intro k hk q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl
    · exact hl k hk
    · exact hh k hk
  -- The finite family is included in the diagonal's eventual good predicate.
  obtain ⟨N, hmono, hN, _, _⟩ := hdiag (fun _ _ _ _ _ => 0)
    (fun _ _ _ _ => 0) (fun _ => 0) good
    (by intros; exact tendsto_const_nhds) (by intros; exact tendsto_const_nhds) hgood
  have hcontrols : ∀ j k, k ≤ 4 * (j + 1) + 4 → ∀ q ∈ ({lo j, hi j} : Set ℚ),
      is_point_source_ratio g (-(((N j + K : ℕ) : ℝ) + 1))
        ((q : ℝ) * (((N j + K : ℕ) : ℝ) + 1)) s x (t k) (y k) (v q (N j) k) ∧
      |v q (N j) k - Real.exp (b (q : ℝ) .minus ((s,x),(t k,y k)))| <
        1 / ((j : ℝ) + 1) := fun j => (hN j).2.2
  have hconv (q : ℕ → ℚ) (hq : ∀ j, q j ∈ ({lo j, hi j} : Set ℚ))
      (hside : ∀ j, 0 < σ * ((q j : ℝ) - lam))
      (ht : Tendsto (fun j => (q j : ℝ)) atTop (𝓝 lam)) (k : ℕ) :
      Tendsto (fun j => v (q j) (N j) k) atTop
        (𝓝 (Real.exp (b lam sig ((s,x),(t k,y k))))) := by
    have hb := shift_dense_side_limit b lam sig ((s,x),(t k,y k))
      (hsigned lam sig _) q (by cases sig <;> simpa [σ] using hside) ht
    have hd : Tendsto (fun j => |v (q j) (N j) k -
        Real.exp (b (q j : ℝ) .minus ((s,x),(t k,y k)))|) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat
      · exact Eventually.of_forall (fun _ => abs_nonneg _)
      · filter_upwards [eventually_ge_atTop k] with j hj
        exact ((hcontrols j k (by omega) (q j) (hq j)).2).le
    have hsub : Tendsto (fun j => v (q j) (N j) k -
        Real.exp (b (q j : ℝ) .minus ((s,x),(t k,y k)))) atTop (𝓝 0) := by
      apply tendsto_iff_dist_tendsto_zero.2
      simpa only [Real.dist_eq, sub_zero] using hd
    simpa only [zero_add, sub_add_cancel] using hsub.add hb
  refine ⟨lo, p, hi, N, v, hmono, (fun j => ⟨(hN j).1, (hN j).2.1⟩), ?_, hlo, hp, hhi,
    hcontrols, ?_, ?_⟩
  · cases sig <;> simpa [σ] using horder
  · intro k
    exact hconv lo (fun _ => Set.mem_insert _ _) (fun j => (horder j).2.2.1) hlo k
  · intro k
    exact hconv hi (fun _ => Set.mem_insert_of_mem _ (Set.mem_singleton _))
      (fun j => (horder j).2.2.2.2) hhi k


/-- The two-field ratio selection in source-time plan step 3. The rational
reconstruction, signed reconstruction and real-time ratio clauses of
`busemann_shift_common_event` give a central physical ratio in the original
field and a growing family of outer physical ratios in the shifted field.
`shift_slope_countable_diagonal` also retains any further eventual control of
the same rational triple and source index. -/
theorem shift_physical_two_field_ratio_diagonal
    (g₀ g₁ : GreensCDRP.NormalizedGreenFunction) (b₀ b₁ : SignedCocycle)
    (hrec₀ : ∀ p : ℚ, is_dense_green_ratio_limit g₀ p (b₀ (p : ℝ) .minus))
    (hrec₁ : ∀ p : ℚ, is_dense_green_ratio_limit g₁ p (b₁ (p : ℝ) .minus))
    (hratio₀ : ∀ (p : ℚ) (c : ContinuousCocycle),
      is_dense_green_ratio_limit g₀ p c → ∀ s t x y : ℝ,
      ∃ v : ℕ → ℝ,
        (∀ᶠ n : ℕ in atTop, is_point_source_ratio g₀ (-((n : ℝ) + 1))
          ((p : ℝ) * ((n : ℝ) + 1)) s x t y (v n)) ∧
        Tendsto v atTop (𝓝 (Real.exp (c ((s,x),(t,y))))))
    (hratio₁ : ∀ (p : ℚ) (c : ContinuousCocycle),
      is_dense_green_ratio_limit g₁ p c → ∀ s t x y : ℝ,
      ∃ v : ℕ → ℝ,
        (∀ᶠ n : ℕ in atTop, is_point_source_ratio g₁ (-((n : ℝ) + 1))
          ((p : ℝ) * ((n : ℝ) + 1)) s x t y (v n)) ∧
        Tendsto v atTop (𝓝 (Real.exp (c ((s,x),(t,y))))))
    (hsigned₀ : ∀ (lam : ℝ) (sig : BusemannSign) q,
      dense_signed_limit rationalBusemannSlopes (fun mu => b₀ mu.1 .minus)
        lam sig q (b₀ lam sig q))
    (hsigned₁ : ∀ (lam : ℝ) (sig : BusemannSign) q,
      dense_signed_limit rationalBusemannSlopes (fun mu => b₁ mu.1 .minus)
        lam sig q (b₁ lam sig q))
    (K m : ℕ) (s x t y r z : ℝ) (T Y : ℕ → ℝ) (lam : ℝ) (sig : BusemannSign)
    (G : ℚ → ℚ → ℚ → ℕ → ℕ → Prop)
    (hG : ∀ l p h, l < p → p < h → ∀ j, ∀ᶠ n in atTop, G l p h j n) :
    ∃ (lo p hi : ℕ → ℚ) (N : ℕ → ℕ) (v₀ : ℚ → ℕ → ℝ)
      (v₁ : ℚ → ℕ → ℕ → ℝ),
      StrictMono N ∧ (∀ j, j ≤ N j ∧ G (lo j) (p j) (hi j) j (N j)) ∧
      (∀ j, lo j < p j ∧ p j < hi j ∧
        0 < (match sig with | .minus => (-1 : ℝ) | .plus => 1) * ((lo j : ℝ) - lam) ∧
        0 < (match sig with | .minus => (-1 : ℝ) | .plus => 1) * ((p j : ℝ) - lam) ∧
        0 < (match sig with | .minus => (-1 : ℝ) | .plus => 1) * ((hi j : ℝ) - lam)) ∧
      Tendsto (fun j => (lo j : ℝ)) atTop (𝓝 lam) ∧
      Tendsto (fun j => (p j : ℝ)) atTop (𝓝 lam) ∧
      Tendsto (fun j => (hi j : ℝ)) atTop (𝓝 lam) ∧
      (∀ j, is_point_source_ratio g₀ (-(((N j + (K + m) : ℕ) : ℝ) + 1))
        ((p j : ℝ) * (((N j + (K + m) : ℕ) : ℝ) + 1))
        (s-r) (x-z) (t-r) (y-z) (v₀ (p j) (N j)) ∧
        |v₀ (p j) (N j) - Real.exp (b₀ (p j : ℝ) .minus
          (((s-r,x-z),(t-r,y-z))))| < 1 / ((j : ℝ) + 1)) ∧
      Tendsto (fun j => v₀ (p j) (N j)) atTop
        (𝓝 (Real.exp (b₀ lam sig (((s-r,x-z),(t-r,y-z)))))) ∧
      (∀ j k, k ≤ 4 * (j + 1) + 4 → ∀ q ∈ ({lo j, hi j} : Set ℚ),
        is_point_source_ratio g₁ (-(((N j + K : ℕ) : ℝ) + 1))
          ((q : ℝ) * (((N j + K : ℕ) : ℝ) + 1)) s x (T k) (Y k) (v₁ q (N j) k) ∧
        |v₁ q (N j) k - Real.exp (b₁ (q : ℝ) .minus ((s,x),(T k,Y k)))| <
          1 / ((j : ℝ) + 1)) ∧
      (∀ k, Tendsto (fun j => v₁ (lo j) (N j) k) atTop
        (𝓝 (Real.exp (b₁ lam sig ((s,x),(T k,Y k)))))) ∧
      ∀ k, Tendsto (fun j => v₁ (hi j) (N j) k) atTop
        (𝓝 (Real.exp (b₁ lam sig ((s,x),(T k,Y k))))) := by
  classical
  -- Choose the translated original-field ratio witnesses with offset K + m.
  obtain ⟨v₀, hv₀, ht₀⟩ := shift_physical_ratio_reindex g₀ b₀ hrec₀ hratio₀
    (K + m) (s-r) (x-z) (t-r) (y-z)
  let H : ℚ → ℚ → ℚ → ℕ → ℕ → Prop := fun l p h j n =>
    G l p h j n ∧
    is_point_source_ratio g₀ (-(((n + (K + m) : ℕ) : ℝ) + 1))
      ((p : ℝ) * (((n + (K + m) : ℕ) : ℝ) + 1))
      (s-r) (x-z) (t-r) (y-z) (v₀ p n) ∧
    |v₀ p n - Real.exp (b₀ (p : ℝ) .minus (((s-r,x-z),(t-r,y-z))))| <
      1 / ((j : ℝ) + 1)
  have hH : ∀ l p h, l < p → p < h → ∀ j, ∀ᶠ n in atTop, H l p h j n := by
    intro l p h hl hh j
    have he : 0 < 1 / ((j : ℝ) + 1) := by positivity
    have hc := Metric.tendsto_nhds.1 (ht₀ p) _ he
    filter_upwards [hG l p h hl hh j, hv₀ p, hc] with n hg hv hc
    exact ⟨hg, hv, by simpa only [Real.dist_eq] using hc⟩
  -- The outer diagonal retains the original ratio and the remaining controls.
  obtain ⟨lo, p, hi, N, v₁, hmono, hN, horder, hlo, hp, hhi, houter, hL, hU⟩ :=
    shift_physical_outer_ratio_diagonal g₁ b₁ hrec₁ hratio₁ hsigned₁
      K s x T Y lam sig H hH
  have hcentral : ∀ j, is_point_source_ratio g₀ (-(((N j + (K + m) : ℕ) : ℝ) + 1))
      ((p j : ℝ) * (((N j + (K + m) : ℕ) : ℝ) + 1))
      (s-r) (x-z) (t-r) (y-z) (v₀ (p j) (N j)) ∧
      |v₀ (p j) (N j) - Real.exp (b₀ (p j : ℝ) .minus
        (((s-r,x-z),(t-r,y-z))))| < 1 / ((j : ℝ) + 1) := fun j => (hN j).2.2
  -- Signed reconstruction gives the central moving-slope limit.
  have hb := shift_dense_side_limit b₀ lam sig (((s-r,x-z),(t-r,y-z)))
    (hsigned₀ lam sig _) p (by cases sig <;> exact fun j => (horder j).2.2.2.1) hp
  have hd : Tendsto (fun j => |v₀ (p j) (N j) -
      Real.exp (b₀ (p j : ℝ) .minus (((s-r,x-z),(t-r,y-z))))|) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
    · exact Eventually.of_forall (fun _ => abs_nonneg _)
    · exact Eventually.of_forall (fun j => (hcentral j).2.le)
  have hsub : Tendsto (fun j => v₀ (p j) (N j) -
      Real.exp (b₀ (p j : ℝ) .minus (((s-r,x-z),(t-r,y-z))))) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.2
    simpa only [Real.dist_eq, sub_zero] using hd
  have hlimit : Tendsto (fun j => v₀ (p j) (N j)) atTop
      (𝓝 (Real.exp (b₀ lam sig (((s-r,x-z),(t-r,y-z)))))) := by
    simpa only [zero_add, sub_add_cancel] using hsub.add hb
  exact ⟨lo, p, hi, N, v₀, v₁, hmono, (fun j => ⟨(hN j).1, (hN j).2.1⟩),
    (by cases sig <;> exact horder), hlo, hp, hhi, hcentral, hlimit, houter, hL, hU⟩


/-- The fixed-gap bridge clause of `busemann_shift_common_event` supplies
simultaneous physical exterior controls at both testing endpoints. This is the
bridge threshold selection in source-time plan step 3, to be retained by the
extra predicate of `shift_slope_countable_diagonal`. -/
theorem shift_physical_bridge_finite_controls
    (g : GreensCDRP.NormalizedGreenFunction) (m : ℕ) (r z : ℝ)
    (hm : r < (m : ℝ))
    (hbridge : ∀ (ℓ p h t y : ℚ) (N : ℕ) (hℓp : (ℓ : ℝ) < p) (hph : (p : ℝ) < h)
          (ht : -((N : ℝ) + 1) < (t : ℝ)),
        let L : ℕ → ℝ := fun n => (n : ℝ) + (N : ℝ) + 1
        let d : ℕ → ℝ := fun n => -L n
        let a : ℕ → ℝ := fun n => d n - ((m : ℝ) - r)
        let v : ℕ → ℝ := fun n => (p : ℝ) * L n + ((p : ℝ) * (m : ℝ) + z)
        let F : ℕ → Set ℝ := fun n => (Set.Ioo ((ℓ : ℝ) * L n) ((h : ℝ) * L n))ᶜ
        let had : ∀ n, a n < d n := fun n => by dsimp [a]; linarith
        let hdt : ∀ n, d n < (t : ℝ) := fun n => by
          have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          dsimp [d, L]; linarith only [ht, hn]
        (∀ n, Integrable (fun u => AppendixC.green
          g (d n) u t y (hdt n) *
          AppendixC.green g
            (a n) (v n) (d n) u (had n))) ∧
        (∀ n, 0 < AppendixC.green g
          (a n) (v n) t y ((had n).trans (hdt n))) ∧
        Tendsto (fun n => (∫ u in F n, AppendixC.green
          g (d n) u t y (hdt n) *
          AppendixC.green g
            (a n) (v n) (d n) u (had n)) /
          AppendixC.green g
            (a n) (v n) t y ((had n).trans (hdt n))) atTop (nhds 0))
    (s x t y : ℚ) (K : ℕ)
    (hs : -((K : ℝ) + 1) < (s : ℝ))
    (ht : -((K : ℝ) + 1) < (t : ℝ)) :
    ∀ (ℓ p h : ℚ), ℓ < p → p < h → ∀ j : ℕ,
      ∀ᶠ n : ℕ in atTop,
      let L : ℝ := (n : ℝ) + (K : ℝ) + 1
      let d : ℝ := -L
      let a : ℝ := d - ((m : ℝ) - r)
      let v : ℝ := (p : ℝ) * L + ((p : ℝ) * (m : ℝ) + z)
      let F : Set ℝ := (Set.Ioo ((ℓ : ℝ) * L) ((h : ℝ) * L))ᶜ
      let had : a < d := by dsimp [a]; linarith only [hm]
      ∀ q ∈ ({(s,x), (t,y)} : Finset (ℚ × ℚ)),
        ∃ hdt : d < (q.1 : ℝ),
          MeasureTheory.Integrable (fun u => AppendixC.green g d u q.1 q.2 hdt *
            AppendixC.green g a v d u had) ∧
          0 < AppendixC.green g a v q.1 q.2 (had.trans hdt) ∧
          |(∫ u in F, AppendixC.green g d u q.1 q.2 hdt *
            AppendixC.green g a v d u had) /
            AppendixC.green g a v q.1 q.2 (had.trans hdt)| <
            1 / ((j : ℝ) + 1) := by
  classical
  intro ℓ p h hℓp hph j
  -- Both endpoints use the same offset, before the finite intersection.
  have htime : ∀ q ∈ ({(s,x), (t,y)} : Finset (ℚ × ℚ)),
      -((K : ℝ) + 1) < (q.1 : ℝ) := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact hs
    · exact ht
  apply (eventually_all_finset _).2
  intro q hq
  have he : 0 < 1 / ((j : ℝ) + 1) := by positivity
  obtain ⟨hi, hp, hc⟩ := hbridge ℓ p h q.1 q.2 K
    (by exact_mod_cast hℓp) (by exact_mod_cast hph) (htime q hq)
  -- Fixed-triple convergence gives a threshold; no slope uniformity is used.
  have herr := Metric.tendsto_nhds.1 hc _ he
  filter_upwards [herr] with n hn
  have hdt : -((n : ℝ) + (K : ℝ) + 1) < (q.1 : ℝ) := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith only [htime q hq, hn0]
  refine ⟨hdt, hi n, hp n, ?_⟩
  simpa only [Real.dist_eq, sub_zero] using hn

/-- A single offset makes both bridge terminal times physical, and the
original source index `n + K + m` translates to the bridge source. These are
the source-coordinate identities in source-time plan step 3 for
`busemann_shift_common_event` and `shift_slope_countable_diagonal`. -/
theorem shift_physical_source_offsets (s t r z : ℝ) (m : ℕ) :
    ∃ K : ℕ, -((K : ℝ) + 1) < s ∧ -((K : ℝ) + 1) < t ∧
      ∀ (n : ℕ) (p : ℚ),
        -(((n + K + m : ℕ) : ℝ) + 1) + r =
          -((n : ℝ) + (K : ℝ) + 1) - ((m : ℝ) - r) ∧
        (p : ℝ) * (((n + K + m : ℕ) : ℝ) + 1) + z =
          (p : ℝ) * ((n : ℝ) + (K : ℝ) + 1) + (p : ℝ) * (m : ℝ) + z ∧
        (((n + K : ℕ) : ℝ) + 1) = (n : ℝ) + (K : ℝ) + 1 := by
  -- Choose the offset once, before either endpoint is used.
  obtain ⟨K, hK⟩ := exists_nat_gt (max (-s) (-t))
  have hs : -((K : ℝ) + 1) < s := by
    have hk := lt_of_le_of_lt (le_max_left (-s) (-t)) hK
    linarith only [hk]
  have ht : -((K : ℝ) + 1) < t := by
    have hk := lt_of_le_of_lt (le_max_right (-s) (-t)) hK
    linarith only [hk]
  refine ⟨K, hs, ht, ?_⟩
  intro n p
  -- Nat source indices and real physical coordinates agree exactly.
  push_cast
  constructor
  · ring
  constructor
  · ring
  · rfl

/-- Endpoint enumeration for source-time plan step 3. Indices zero and one
are the testing endpoints; indices `2 * R` and `2 * R + 1` are the negative
and positive integer endpoints used with `shift_physical_two_field_ratio_diagonal`,
which applies `shift_slope_countable_diagonal` to `busemann_shift_common_event`. -/
def shiftPhysicalEndpoint (s t y e : ℚ) (k : ℕ) : ℚ × ℚ :=
  if k = 0 then (t,y) else if k = 1 then (e,0)
  else (s, if k % 2 = 0 then -((k / 2 : ℕ) : ℚ) else ((k / 2 : ℕ) : ℚ))

/-- The endpoint enumeration covers both testing endpoints and the full growing
integer family within the finite bound of `shift_physical_two_field_ratio_diagonal`.
This verifies the finite indexing in source-time plan step 3 for
`busemann_shift_common_event` and `shift_slope_countable_diagonal`. -/
theorem shift_physical_endpoint_family (s t y e : ℚ) :
    shiftPhysicalEndpoint s t y e 0 = (t,y) ∧
    shiftPhysicalEndpoint s t y e 1 = (e,0) ∧
    ∀ R : ℕ, 1 ≤ R →
      shiftPhysicalEndpoint s t y e (2 * R) = (s,-(R : ℚ)) ∧
      shiftPhysicalEndpoint s t y e (2 * R + 1) = (s,(R : ℚ)) ∧
      ∀ j : ℕ, R ≤ j + 1 →
        2 * R ≤ 4 * (j + 1) + 4 ∧ 2 * R + 1 ≤ 4 * (j + 1) + 4 := by
  refine ⟨by simp only [shiftPhysicalEndpoint, ↓reduceIte],
    by norm_num [shiftPhysicalEndpoint], ?_⟩
  intro R hR
  have h0 : 2 * R ≠ 0 := by omega
  have h1 : 2 * R ≠ 1 := by omega
  have h2 : 2 * R + 1 ≠ 0 := by omega
  have h3 : 2 * R + 1 ≠ 1 := by omega
  have hmod0 : (2 * R) % 2 = 0 := by omega
  have hmod1 : (2 * R + 1) % 2 ≠ 0 := by omega
  have hdiv0 : 2 * R / 2 = R := by omega
  have hdiv1 : (2 * R + 1) / 2 = R := by omega
  -- Each radius uses two indices; both are in the selected finite family.
  refine ⟨?_, ?_, ?_⟩
  · simp only [shiftPhysicalEndpoint, h0, h1, hmod0, hdiv0, ↓reduceIte]
  · simp only [shiftPhysicalEndpoint, h2, h3, hmod1, hdiv1, ↓reduceIte]
  · intro j hj
    omega

/-- The real-time ratio clause of `busemann_shift_common_event` controls both
testing endpoints and every integer endpoint up to the current radius at one
source index. This is the explicit finite family needed in source-time plan
step 3 by `shift_slope_countable_diagonal`. -/
theorem shift_physical_endpoint_thresholds
    (g : GreensCDRP.NormalizedGreenFunction) (b : SignedCocycle)
    (hrec : ∀ p : ℚ, is_dense_green_ratio_limit g p (b (p : ℝ) .minus))
    (hratio : ∀ (p : ℚ) (c : ContinuousCocycle),
      is_dense_green_ratio_limit g p c → ∀ s t x y : ℝ,
      ∃ v : ℕ → ℝ,
        (∀ᶠ n : ℕ in atTop, is_point_source_ratio g (-((n : ℝ) + 1))
          ((p : ℝ) * ((n : ℝ) + 1)) s x t y (v n)) ∧
        Tendsto v atTop (𝓝 (Real.exp (c ((s,x),(t,y))))))
    (K : ℕ) (s x t y e : ℚ) :
    ∃ v : ℚ → ℕ → ℕ → ℝ, ∀ (p : ℚ) (j : ℕ) (ε : ℝ), 0 < ε →
      ∀ᶠ n : ℕ in atTop,
        ∀ k ≤ 4 * (j + 1) + 4,
          let q := shiftPhysicalEndpoint s t y e k
          is_point_source_ratio g (-(((n + K : ℕ) : ℝ) + 1))
            ((p : ℝ) * (((n + K : ℕ) : ℝ) + 1)) s x q.1 q.2 (v p n k) ∧
          |v p n k - Real.exp (b (p : ℝ) .minus
            (((s : ℝ),(x : ℝ)),((q.1 : ℝ),(q.2 : ℝ))))| < ε := by
  -- Instantiate the accepted finite-family selection with the physical endpoints.
  obtain ⟨v, hv⟩ := shift_physical_ratio_finite_family g b hrec hratio K s x
    (fun k => (shiftPhysicalEndpoint s t y e k).1)
    (fun k => (shiftPhysicalEndpoint s t y e k).2)
  exact ⟨v, fun p j ε hε => hv p (4 * (j + 1) + 4) ε hε⟩

/-- Every positive integer radius is represented by the endpoint family,
including its two simultaneous stage bounds. This is the integer-radius form
of `shift_physical_endpoint_family` used in source-time plan step 3 with
`busemann_shift_common_event` and `shift_slope_countable_diagonal`. -/
theorem shift_physical_integer_endpoint_family (s t y e : ℚ)
    (R : ℤ) (hR : 1 ≤ R) :
    shiftPhysicalEndpoint s t y e (2 * R.toNat) = (s,-(R : ℚ)) ∧
    shiftPhysicalEndpoint s t y e (2 * R.toNat + 1) = (s,(R : ℚ)) ∧
    ∀ j : ℕ, R ≤ (j : ℤ) + 1 →
      2 * R.toNat ≤ 4 * (j + 1) + 4 ∧
      2 * R.toNat + 1 ≤ 4 * (j + 1) + 4 := by
  have hc : (R.toNat : ℚ) = (R : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ R)
  obtain ⟨hn, hp, hb⟩ := (shift_physical_endpoint_family s t y e).2.2
    R.toNat (by omega)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hc] using hn
  · simpa only [hc] using hp
  · intro j hj
    exact hb j (by omega)

end KPZErgodicity
end
