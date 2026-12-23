import QtSelection.Geometry.Character.MonomialNormalization

/-!
# Locality of the monomial isospectral fibre

The excluded axis monomials of a finite Ferrers diagram imply that every
labelled coordinate of the fibre is nilpotent. These coordinates generate
its algebra, so all elements are scalars plus nilpotents.
-/

noncomputable section

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable MonomialTangent MvPolynomial
open QuadraticChart Replication RowPolynomials

universe u

variable (K : Type u) [Field K] (μ : YoungDiagram)

local notation "D" => diagramFerrersIndex μ
local notation "Chart" => CoordinateRing K (ferrersWords D)
local notation "Fiber" => monomialIsospectralFiberRing K μ
local notation "ev" => monomialIsospectralFiberEval K μ

local instance : Algebra (CoordinateRing K (ferrersWords (diagramFerrersIndex μ))) K :=
  monomialChartPointAlgebra K μ

local instance : IsScalarTower K (CoordinateRing K (ferrersWords (diagramFerrersIndex μ))) K :=
  IsScalarTower.of_algebraMap_eq (R := K) (S := Chart) (A := K) fun c ↦
    ((monomialChartPoint K μ).commutes c).symm

private theorem exists_named_axis_power_mem (b : Bool) :
    ∃ m : ℕ, (X (if b then PlaneVar.y else PlaneVar.x) : QuadraticChart.Plane (R := K)) ^ m ∈
      (namedDiagramAffineFamily K μ).ideal := by
  cases b
  · obtain ⟨m, hm⟩ := μ.exists_notMem_row 0
    have hx : (X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ m ∈ diagramIdeal K μ := by
      rw [X_pow_eq_monomial]
      apply monomial_mem_planeMonomialIdeal
      simpa only [Set.mem_ofPred_eq, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
        Finsupp.single_eq_same] using hm
    refine ⟨m, ?_⟩
    rw [namedDiagramAffineFamily_ideal]
    have hmap := Ideal.mem_map_of_mem (namedPlaneEquiv K).toRingHom hx
    change namedPlaneEquiv K ((X (0 : Fin 2)) ^ m) ∈ _ at hmap
    rw [map_pow, namedPlaneEquiv_X_zero] at hmap
    exact hmap
  · obtain ⟨m, hm⟩ := μ.exists_notMem_col 0
    have hy : (X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ m ∈ diagramIdeal K μ := by
      rw [X_pow_eq_monomial]
      apply monomial_mem_planeMonomialIdeal
      simpa only [Set.mem_ofPred_eq, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Finsupp.single_eq_same] using fun hmem ↦ hm ((YoungDiagram.mem_cells _).mpr hmem)
    refine ⟨m, ?_⟩
    rw [namedDiagramAffineFamily_ideal]
    have hmap := Ideal.mem_map_of_mem (namedPlaneEquiv K).toRingHom hy
    change namedPlaneEquiv K ((X (1 : Fin 2)) ^ m) ∈ _ at hmap
    rw [map_pow, namedPlaneEquiv_X_one] at hmap
    exact hmap

/-- Each ordered coordinate of the actual monomial isospectral fibre is nilpotent. -/
theorem monomialIsospectralFiberCoordinate_isNilpotent (h : 0 < μ.card)
    (v : OrderedLabel.{u} μ.card × Bool) : IsNilpotent (monomialIsospectralFiberCoordinate K μ v) := by
  have hPoint : IsScalarTower.toAlgHom K Chart K = monomialChartPoint K μ := by
    ext c
    rfl
  obtain ⟨m, hm⟩ := exists_named_axis_power_mem K μ v.2
  have hI : (X (if v.2 then PlaneVar.y else PlaneVar.x) : QuadraticChart.Plane (R := K)) ^ m ∈
      (homEquivChartIdeal (IsScalarTower.toAlgHom K Chart K)).val := by
    rw [hPoint, monomialChartPoint_ideal]
    exact hm
  refine ⟨m, ?_⟩
  obtain ⟨i, b⟩ := v
  have he := orderedChartFiberLabelEval_zero_of_mem K D K h i hI
  cases b <;> simpa [map_pow, orderedChartFiberLabelEval] using he

/-- Every element of the actual monomial fibre is a scalar plus a nilpotent. -/
theorem monomialIsospectralFiberRing_eq_scalar_add_nilpotent (h : 0 < μ.card) (x : Fiber) :
    ∃ c : K, ∃ z : Fiber, IsNilpotent z ∧ x = algebraMap K Fiber c + z := by
  obtain ⟨p, rfl⟩ := monomialIsospectralFiberEval_surjective K μ x
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨c, 0, IsNilpotent.zero, by simp [monomialIsospectralFiberEval, orderedChartFiberEval]⟩
  | add p q hp hq =>
    obtain ⟨c, z, hz, hp⟩ := hp
    obtain ⟨d, w, hw, hq⟩ := hq
    exact ⟨c + d, z + w, (Commute.all _ _).isNilpotent_add hz hw, by rw [map_add, hp, hq, map_add, add_add_add_comm]⟩
  | mul_X p v _ =>
    have hn : IsNilpotent (ev (X v)) := by
      change IsNilpotent (aeval (orderedChartFiberCoordinate K D K) (X v))
      rw [aeval_X]
      exact monomialIsospectralFiberCoordinate_isNilpotent K μ h v
    exact ⟨0, ev p * ev (X v), (Commute.all _ _).isNilpotent_mul_left hn,
      by simp only [map_mul, map_zero, zero_add]⟩

/-- An element of the monomial fibre is either a unit or a nilpotent. -/
theorem monomialIsospectralFiberRing_isUnit_or_isNilpotent (h : 0 < μ.card) (x : Fiber) :
    IsUnit x ∨ IsNilpotent x := by
  obtain ⟨c, z, hz, rfl⟩ := monomialIsospectralFiberRing_eq_scalar_add_nilpotent K μ h x
  by_cases hc : c = 0
  · exact Or.inr (by simpa only [hc, map_zero, zero_add] using hz)
  · exact Or.inl (hz.isUnit_add_left_of_commute ((isUnit_iff_ne_zero.mpr hc).map (algebraMap K Fiber))
      (Commute.all _ _))

variable [Algebra ℚ K]

/-- The coefficient field embeds in the actual monomial fibre. -/
theorem monomialIsospectralFiberRing_scalar_injective (h : 0 < μ.card) :
    Function.Injective (algebraMap K Fiber) := by
  intro c d hd
  apply (monomialIsospectralFiberLabelInvariantsEquiv K μ h).injective
  apply Subtype.ext
  simpa only [coe_monomialIsospectralFiberLabelInvariantsEquiv_apply] using hd

/-- The actual monomial fibre of positive length is nontrivial. -/
theorem monomialIsospectralFiberRing_nontrivial (h : 0 < μ.card) : Nontrivial Fiber :=
  (monomialIsospectralFiberRing_scalar_injective K μ h).nontrivial

/-- The actual monomial isospectral fibre has a local coordinate ring. -/
theorem monomialIsospectralFiberRing_isLocalRing (h : 0 < μ.card) : IsLocalRing Fiber := by
  let _ : Nontrivial Fiber := monomialIsospectralFiberRing_nontrivial K μ h
  refine IsLocalRing.of_is_unit_or_is_unit_of_add_one ?_
  intro x y hxy
  rcases monomialIsospectralFiberRing_isUnit_or_isNilpotent K μ h x with hx | hx
  · exact Or.inl hx
  · have hy : y = 1 - x := eq_sub_of_add_eq (by rw [add_comm]; exact hxy)
    exact Or.inr (hy.symm ▸ hx.isUnit_one_sub)

end QtSelection.Geometry.Character
