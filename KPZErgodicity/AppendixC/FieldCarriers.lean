module

public import KPZErgodicity.Frozen.AppendixC.Extension.Theta
public import KPZErgodicity.Frozen.AppendixC.Extension.RestrictS
public import KPZErgodicity.Frozen.AppendixC.Extension.RestrictST
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.Topology.MetricSpace.Polish

/-! Local compactness, Polish field carriers and continuous time translations in `UUdef` and `th8`. -/

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open scoped Topology

private theorem strictDomain_open : IsOpen GreensCDRP.strictTimeOrderedQuadruples :=
  isOpen_lt continuous_fst (continuous_fst.comp (continuous_snd.comp continuous_snd))

instance instLocallyCompactSpaceStrictTimeOrderedQuadruples : LocallyCompactSpace ↥GreensCDRP.strictTimeOrderedQuadruples :=
  strictDomain_open.locallyCompactSpace

instance instLocallyCompactSpaceUS (S : ℝ) : LocallyCompactSpace (US S) :=
  ((isClosed_le continuous_const continuous_fst).isLocallyClosed.inter
    strictDomain_open.isLocallyClosed).locallyCompactSpace

instance instLocallyCompactSpaceRS (S : ℝ) : LocallyCompactSpace (RS S) :=
  ((isClosed_le continuous_const continuous_fst).inter
    (isClosed_le continuous_const
      (continuous_fst.comp (continuous_snd.comp continuous_snd)))).locallyCompactSpace

/-- `UUdef`: the global field carrier is Polish. -/
theorem polishSpace_gamma : PolishSpace Gamma := by constructor

/-- `UUdef`: every future-window field carrier is Polish. -/
theorem polishSpace_gammaS (S : ℝ) : PolishSpace (GammaS S) := by constructor

/-- `th8`: simultaneous time translation is jointly continuous. -/
theorem continuous_theta : Continuous (fun p : ℝ × Gamma => theta p.1 p.2) := by
  -- Evaluate the translated continuous paths at translated endpoints.
  apply Continuous.prodMk
  · apply ContinuousMap.continuous_of_continuous_uncurry
    dsimp [Function.uncurry, theta, ContinuousMap.comp]
    fun_prop
  · apply ContinuousMap.continuous_of_continuous_uncurry
    dsimp [Function.uncurry, theta, ContinuousMap.comp]
    fun_prop

/-- `UUdef`: restriction to a future window is continuous precomposition. -/
theorem continuous_restrictS (S : ℝ) : Continuous (restrictS S) :=
  (ContinuousMap.continuous_precomp _).comp continuous_fst |>.prodMk
    ((ContinuousMap.continuous_precomp _).comp continuous_snd)

/-- `UUdef`: restriction between future windows is continuous precomposition. -/
theorem continuous_restrictST (S T : ℝ) (h : S ≤ T) : Continuous (restrictST h) :=
  (ContinuousMap.continuous_precomp _).comp continuous_fst |>.prodMk
    ((ContinuousMap.continuous_precomp _).comp continuous_snd)

/-- `th8`: translation by zero fixes every field. -/
theorem theta_zero (p : Gamma) : theta 0 p = p := by
  apply Prod.ext <;> ext q <;> simp [theta]

/-- `th8`: time translations compose by addition. -/
theorem theta_add (u v : ℝ) (p : Gamma) : theta (u + v) p = theta u (theta v p) := by
  apply Prod.ext <;> ext q <;> simp [theta, add_assoc, add_comm u v]

end KPZErgodicity.AppendixCExtension
