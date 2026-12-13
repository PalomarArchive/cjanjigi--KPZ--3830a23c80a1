module

public import KPZErgodicity.Main.Busemann.ShiftPhysicalControls
public import KPZErgodicity.Main.Busemann.ShiftCommonEvent
public import KPZErgodicity.Main.Busemann.ShiftSlopeDiagonal

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace KPZErgodicity

/-- Physical diagonal controls for the two CDRP fields in source-time plan step 3
of `runs/KM-PROVE-BUSEMANN-SHIFT-ASSEMBLY/source-time-plan.md`.
The hypotheses are the rational reconstruction, signed reconstruction, real-time
ratio and literal bridge clauses of `busemann_shift_common_event` at the actual
two samples. The accepted `shift_physical_two_field_ratio_diagonal`, using
`shift_slope_countable_diagonal`, retains both bridge errors and all physical
ratio witnesses. Endpoint indices zero and one test `(t,y)` and `(e,0)`;
the integer endpoint controls are also stated explicitly. The selection works
for arbitrary rational endpoints, hence in particular when `s < t < e < s+1`.
This theorem stops before the normalized-band comparison. -/
theorem busemann_shift_physical_controls
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (r z : ℝ) (m : ℕ) (hm : r < (m : ℝ)) (ω : HermiteSobolev.HDual)
    (hrec : ∀ η ∈ ({ω, HermiteSobolev.dualSymmetry R (.shift (-r) (-z)) ω} : Set _),
      ∀ p : ℚ, is_dense_green_ratio_limit (Z η) p (B η (p : ℝ) .minus))
    (hsigned : ∀ η ∈ ({ω, HermiteSobolev.dualSymmetry R (.shift (-r) (-z)) ω} : Set _),
      ∀ (lam : ℝ) (sig : BusemannSign) q,
        dense_signed_limit rationalBusemannSlopes (fun mu => B η mu.1 .minus)
          lam sig q (B η lam sig q))
    (hratio : ∀ η ∈ ({ω, HermiteSobolev.dualSymmetry R (.shift (-r) (-z)) ω} : Set _),
      ∀ (p : ℚ) (c : ContinuousCocycle),
        is_dense_green_ratio_limit (Z η) p c → ∀ s t x y : ℝ,
        ∃ v : ℕ → ℝ,
          (∀ᶠ n : ℕ in atTop, is_point_source_ratio (Z η) (-((n : ℝ) + 1))
            ((p : ℝ) * ((n : ℝ) + 1)) s x t y (v n)) ∧
          Tendsto v atTop (𝓝 (Real.exp (c ((s,x),(t,y))))))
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
          (Z (HermiteSobolev.dualSymmetry R (.shift (-r) (-z)) ω)) (d n) u t y (hdt n) *
          AppendixC.green (Z (HermiteSobolev.dualSymmetry R (.shift (-r) (-z)) ω))
            (a n) (v n) (d n) u (had n))) ∧
        (∀ n, 0 < AppendixC.green (Z (HermiteSobolev.dualSymmetry R (.shift (-r) (-z)) ω))
          (a n) (v n) t y ((had n).trans (hdt n))) ∧
        Tendsto (fun n => (∫ u in F n, AppendixC.green
          (Z (HermiteSobolev.dualSymmetry R (.shift (-r) (-z)) ω)) (d n) u t y (hdt n) *
          AppendixC.green (Z (HermiteSobolev.dualSymmetry R (.shift (-r) (-z)) ω))
            (a n) (v n) (d n) u (had n)) /
          AppendixC.green (Z (HermiteSobolev.dualSymmetry R (.shift (-r) (-z)) ω))
            (a n) (v n) t y ((had n).trans (hdt n))) atTop (nhds 0))
    (lam : ℝ) (sig : BusemannSign) (s x t y e : ℚ) :
    ∃ (K : ℕ) (lo p hi : ℕ → ℚ) (N : ℕ → ℕ)
      (v₀ : ℚ → ℕ → ℝ) (v₁ : ℚ → ℕ → ℕ → ℝ),
      -((K : ℝ) + 1) < (s : ℝ) ∧ -((K : ℝ) + 1) < (t : ℝ) ∧
      StrictMono N ∧ (∀ j, j ≤ N j) ∧
      (∀ j, lo j < p j ∧ p j < hi j ∧
        0 < (match sig with | .minus => (-1 : ℝ) | .plus => 1) * ((lo j : ℝ) - lam) ∧
        0 < (match sig with | .minus => (-1 : ℝ) | .plus => 1) * ((p j : ℝ) - lam) ∧
        0 < (match sig with | .minus => (-1 : ℝ) | .plus => 1) * ((hi j : ℝ) - lam)) ∧
      Tendsto (fun j => (lo j : ℝ)) atTop (𝓝 lam) ∧
      Tendsto (fun j => (p j : ℝ)) atTop (𝓝 lam) ∧
      Tendsto (fun j => (hi j : ℝ)) atTop (𝓝 lam) ∧
      let L : ℕ → ℝ := fun j => (N j : ℝ) + (K : ℝ) + 1
      let d : ℕ → ℝ := fun j => -L j
      let a : ℕ → ℝ := fun j => d j - ((m : ℝ) - r)
      let b : ℕ → ℝ := fun j => (p j : ℝ) * L j + ((p j : ℝ) * (m : ℝ) + z)
      let F : ℕ → Set ℝ := fun j => (Set.Ioo ((lo j : ℝ) * L j) ((hi j : ℝ) * L j))ᶜ
      let had : ∀ j, a j < d j := fun j => sub_lt_self _ (sub_pos.mpr hm)
      (∀ j, -(((N j + K + m : ℕ) : ℝ) + 1) = -(L j + (m : ℝ)) ∧
        -(((N j + K + m : ℕ) : ℝ) + 1) + r = a j ∧
        (p j : ℝ) * (((N j + K + m : ℕ) : ℝ) + 1) + z = b j ∧
        (((N j + K : ℕ) : ℝ) + 1) = L j) ∧
      (∃ hdt : ∀ j q, q ∈ ({(s,x), (t,y)} : Finset (ℚ × ℚ)) → d j < (q.1 : ℝ),
        ∀ q hq,
          (∀ j, Integrable (fun u => AppendixC.green
            (Z (HermiteSobolev.dualSymmetry R (.shift (-r) (-z)) ω))
              (d j) u q.1 q.2 (hdt j q hq) *
            AppendixC.green (Z (HermiteSobolev.dualSymmetry R (.shift (-r) (-z)) ω))
              (a j) (b j) (d j) u (had j)) ∧
            0 < AppendixC.green (Z (HermiteSobolev.dualSymmetry R (.shift (-r) (-z)) ω))
              (a j) (b j) q.1 q.2 ((had j).trans (hdt j q hq)) ∧
            |(∫ u in F j, AppendixC.green
              (Z (HermiteSobolev.dualSymmetry R (.shift (-r) (-z)) ω))
                (d j) u q.1 q.2 (hdt j q hq) *
              AppendixC.green (Z (HermiteSobolev.dualSymmetry R (.shift (-r) (-z)) ω))
                (a j) (b j) (d j) u (had j)) /
              AppendixC.green (Z (HermiteSobolev.dualSymmetry R (.shift (-r) (-z)) ω))
                (a j) (b j) q.1 q.2 ((had j).trans (hdt j q hq))| < 1 / ((j : ℝ) + 1)) ∧
          Tendsto (fun j => (∫ u in F j, AppendixC.green
            (Z (HermiteSobolev.dualSymmetry R (.shift (-r) (-z)) ω))
              (d j) u q.1 q.2 (hdt j q hq) *
            AppendixC.green (Z (HermiteSobolev.dualSymmetry R (.shift (-r) (-z)) ω))
              (a j) (b j) (d j) u (had j)) /
            AppendixC.green (Z (HermiteSobolev.dualSymmetry R (.shift (-r) (-z)) ω))
              (a j) (b j) q.1 q.2 ((had j).trans (hdt j q hq))) atTop (𝓝 0)) ∧
      (∀ j, is_point_source_ratio (Z ω) (-(L j + (m : ℝ)))
        ((p j : ℝ) * (L j + (m : ℝ)))
        ((s : ℝ)-r) ((x : ℝ)-z) ((t : ℝ)-r) ((y : ℝ)-z) (v₀ (p j) (N j)) ∧
        |v₀ (p j) (N j) - Real.exp (B ω (p j : ℝ) .minus
          ((((s : ℝ)-r,(x : ℝ)-z),((t : ℝ)-r,(y : ℝ)-z))))| < 1 / ((j : ℝ) + 1)) ∧
      Tendsto (fun j => v₀ (p j) (N j)) atTop
        (𝓝 (Real.exp (B ω lam sig ((((s : ℝ)-r,(x : ℝ)-z),((t : ℝ)-r,(y : ℝ)-z)))))) ∧
      (∀ j k, k ≤ 4 * (j + 1) + 4 → ∀ q ∈ ({lo j, hi j} : Set ℚ),
        let w := shiftPhysicalEndpoint s t y e k
        is_point_source_ratio (Z (HermiteSobolev.dualSymmetry R (.shift (-r) (-z)) ω))
          (d j) ((q : ℝ) * L j) s x w.1 w.2 (v₁ q (N j) k) ∧
        |v₁ q (N j) k - Real.exp (B (HermiteSobolev.dualSymmetry R (.shift (-r) (-z)) ω)
          (q : ℝ) .minus (((s : ℝ),(x : ℝ)),((w.1 : ℝ),(w.2 : ℝ))))| < 1 / ((j : ℝ) + 1)) ∧
      (∀ k, let w := shiftPhysicalEndpoint s t y e k
        Tendsto (fun j => v₁ (lo j) (N j) k) atTop
          (𝓝 (Real.exp (B (HermiteSobolev.dualSymmetry R (.shift (-r) (-z)) ω)
            lam sig (((s : ℝ),(x : ℝ)),((w.1 : ℝ),(w.2 : ℝ)))))) ∧
        Tendsto (fun j => v₁ (hi j) (N j) k) atTop
          (𝓝 (Real.exp (B (HermiteSobolev.dualSymmetry R (.shift (-r) (-z)) ω)
            lam sig (((s : ℝ),(x : ℝ)),((w.1 : ℝ),(w.2 : ℝ))))))) ∧
      (∀ (j : ℕ) (R₀ : ℤ), 1 ≤ R₀ → R₀ ≤ (j : ℤ) + 1 → ∀ q ∈ ({lo j, hi j} : Set ℚ),
        (is_point_source_ratio (Z (HermiteSobolev.dualSymmetry R (.shift (-r) (-z)) ω))
          (d j) ((q : ℝ) * L j) s x s (-(R₀ : ℝ)) (v₁ q (N j) (2 * R₀.toNat)) ∧
          |v₁ q (N j) (2 * R₀.toNat) - Real.exp
            (B (HermiteSobolev.dualSymmetry R (.shift (-r) (-z)) ω) (q : ℝ) .minus
              (((s : ℝ),(x : ℝ)),((s : ℝ),-(R₀ : ℝ))))| < 1 / ((j : ℝ) + 1)) ∧
        (is_point_source_ratio (Z (HermiteSobolev.dualSymmetry R (.shift (-r) (-z)) ω))
          (d j) ((q : ℝ) * L j) s x s (R₀ : ℝ) (v₁ q (N j) (2 * R₀.toNat + 1)) ∧
          |v₁ q (N j) (2 * R₀.toNat + 1) - Real.exp
            (B (HermiteSobolev.dualSymmetry R (.shift (-r) (-z)) ω) (q : ℝ) .minus
              (((s : ℝ),(x : ℝ)),((s : ℝ),(R₀ : ℝ))))| < 1 / ((j : ℝ) + 1))) ∧
      ∀ (R₀ : ℤ), 1 ≤ R₀ → ∀ k ∈ ({2 * R₀.toNat, 2 * R₀.toNat + 1} : Finset ℕ),
        let Y : ℝ := if k = 2 * R₀.toNat then -(R₀ : ℝ) else (R₀ : ℝ)
        Tendsto (fun j => v₁ (lo j) (N j) k) atTop
          (𝓝 (Real.exp (B (HermiteSobolev.dualSymmetry R (.shift (-r) (-z)) ω)
            lam sig (((s : ℝ),(x : ℝ)),((s : ℝ),Y))))) ∧
        Tendsto (fun j => v₁ (hi j) (N j) k) atTop
          (𝓝 (Real.exp (B (HermiteSobolev.dualSymmetry R (.shift (-r) (-z)) ω)
            lam sig (((s : ℝ),(x : ℝ)),((s : ℝ),Y))))) := by
  classical
  let θω := HermiteSobolev.dualSymmetry R (.shift (-r) (-z)) ω
  -- Choose one source offset for both bridge endpoints.
  obtain ⟨K, hKs, hKt, hoff⟩ := shift_physical_source_offsets s t r z m
  let G : ℚ → ℚ → ℚ → ℕ → ℕ → Prop := fun l p h j n =>
    let L : ℝ := (n : ℝ) + (K : ℝ) + 1
    let d : ℝ := -L
    let a : ℝ := d - ((m : ℝ) - r)
    let b : ℝ := (p : ℝ) * L + ((p : ℝ) * (m : ℝ) + z)
    let F : Set ℝ := (Set.Ioo ((l : ℝ) * L) ((h : ℝ) * L))ᶜ
    let had : a < d := sub_lt_self _ (sub_pos.mpr hm)
    ∀ q ∈ ({(s,x), (t,y)} : Finset (ℚ × ℚ)), ∃ hdt : d < (q.1 : ℝ),
      Integrable (fun u => AppendixC.green (Z θω) d u q.1 q.2 hdt *
        AppendixC.green (Z θω) a b d u had) ∧
      0 < AppendixC.green (Z θω) a b q.1 q.2 (had.trans hdt) ∧
      |(∫ u in F, AppendixC.green (Z θω) d u q.1 q.2 hdt *
        AppendixC.green (Z θω) a b d u had) /
        AppendixC.green (Z θω) a b q.1 q.2 (had.trans hdt)| < 1 / ((j : ℝ) + 1)
  -- Discharge the extra diagonal predicate using the literal event bridge clause.
  have hG : ∀ l p h, l < p → p < h → ∀ j, ∀ᶠ n in atTop, G l p h j n :=
    shift_physical_bridge_finite_controls (Z θω) m r z hm hbridge s x t y K hKs hKt
  let T : ℕ → ℝ := fun k => (shiftPhysicalEndpoint s t y e k).1
  let Y : ℕ → ℝ := fun k => (shiftPhysicalEndpoint s t y e k).2
  obtain ⟨lo, p, hi, N, v₀, v₁, hmono, hN, horder, hlo, hp, hhi, hcentral, hc, hout, hL, hH⟩ :=
    shift_physical_two_field_ratio_diagonal (Z ω) (Z θω) (B ω) (B θω)
      (hrec ω (Set.mem_insert _ _))
      (hrec θω (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      (hratio ω (Set.mem_insert _ _))
      (hratio θω (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      (hsigned ω (Set.mem_insert _ _))
      (hsigned θω (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      K m s x t y r z T Y lam sig G hG
  let L : ℕ → ℝ := fun j => (N j : ℝ) + (K : ℝ) + 1
  let d : ℕ → ℝ := fun j => -L j
  let a : ℕ → ℝ := fun j => d j - ((m : ℝ) - r)
  let b : ℕ → ℝ := fun j => (p j : ℝ) * L j + ((p j : ℝ) * (m : ℝ) + z)
  let F : ℕ → Set ℝ := fun j => (Set.Ioo ((lo j : ℝ) * L j) ((hi j : ℝ) * L j))ᶜ
  let had : ∀ j, a j < d j := fun j => sub_lt_self _ (sub_pos.mpr hm)
  have hb j := (hN j).2
  -- Extract the strict time proofs; proof irrelevance preserves the actual kernels.
  choose hdt hbridgeCtl using fun j => hb j
  have hbridgeLimit q hq : Tendsto (fun j => (∫ u in F j,
      AppendixC.green (Z θω) (d j) u q.1 q.2 (hdt j q hq) *
      AppendixC.green (Z θω) (a j) (b j) (d j) u (had j)) /
      AppendixC.green (Z θω) (a j) (b j) q.1 q.2 ((had j).trans (hdt j q hq)))
      atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.2
    simp only [Real.dist_eq, sub_zero]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
    · exact Eventually.of_forall (fun _ => abs_nonneg _)
    · exact Eventually.of_forall (fun j => (hbridgeCtl j q hq).2.2.le)
  -- Rewrite both index offsets to the displayed physical source coordinates.
  have hindex j : (((N j + (K + m) : ℕ) : ℝ) + 1) = L j + (m : ℝ) := by
    dsimp only [L]
    push_cast
    ring
  have hcentral' j := hcentral j
  simp_rw [hindex] at hcentral'
  have houter j k hk q hq := hout j k hk q hq
  simp_rw [show ∀ j, (((N j + K : ℕ) : ℝ) + 1) = L j from
    fun j => (hoff (N j) (p j)).2.2] at houter
  refine ⟨K, lo, p, hi, N, v₀, v₁, hKs, hKt, hmono, (fun j => (hN j).1),
    (by cases sig <;> exact horder), hlo, hp, hhi, ?_, ?_, hcentral', hc, houter, ?_, ?_, ?_⟩
  · intro j
    exact ⟨by simpa only [Nat.add_assoc] using congrArg Neg.neg (hindex j),
      (hoff (N j) (p j)).1,
      by simpa only [b, add_assoc] using (hoff (N j) (p j)).2.1,
      (hoff (N j) (p j)).2.2⟩
  · exact ⟨hdt, fun q hq => ⟨fun j => hbridgeCtl j q hq, hbridgeLimit q hq⟩⟩
  · exact fun k => ⟨hL k, hH k⟩
  · -- Each integer radius uses two indices, both inside the stage's finite family.
    intro j R₀ hR hj q hq
    obtain ⟨hn, hpos, hbnd⟩ := shift_physical_integer_endpoint_family s t y e R₀ hR
    have hneg := houter j (2 * R₀.toNat) (hbnd j hj).1 q hq
    have hpos' := houter j (2 * R₀.toNat + 1) (hbnd j hj).2 q hq
    exact ⟨by simpa only [T, Y, hn, Rat.cast_neg, Rat.cast_intCast] using hneg,
      by simpa only [T, Y, hpos, Rat.cast_intCast] using hpos'⟩
  · -- Fixed radii inherit both signed limits from the same endpoint witnesses.
    intro R₀ hR k hk
    obtain ⟨hn, hpos, _⟩ := shift_physical_integer_endpoint_family s t y e R₀ hR
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · simpa only [T, Y, hn, Rat.cast_neg, Rat.cast_intCast, ↓reduceIte] using
        And.intro (hL (2 * R₀.toNat)) (hH (2 * R₀.toNat))
    · have hne : 2 * R₀.toNat + 1 ≠ 2 * R₀.toNat := by omega
      simpa only [T, Y, hpos, Rat.cast_intCast, hne, ↓reduceIte] using
        And.intro (hL (2 * R₀.toNat + 1)) (hH (2 * R₀.toNat + 1))

end KPZErgodicity
end
