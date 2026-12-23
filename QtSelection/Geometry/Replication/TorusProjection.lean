import QtSelection.Geometry.Replication.TangentSubspace
import QtSelection.Geometry.MonomialTangent.Torus
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Torus projections on a family of diagram tangent spaces

Over an infinite field, distinct Laurent characters of the two-dimensional
torus are linearly independent. A subspace stable under simultaneous coordinate
scaling therefore contains all homogeneous components of each of its vectors.
-/

noncomputable section

namespace QtSelection.Geometry.Replication

open MvPolynomial MonomialTangent

variable {ι : Type*} (k : Type*) [Field k] (D : ι → YoungDiagram)

local notation "T" => DiagramTangentFamily k D

/-- Conjugate all three (or any finite family of) tangent maps by the same
rescaling of the two variables. -/
def scaleTangentFamily (a b : kˣ) : T →ₗ[k] T where
  toFun φ i := scaleTangent k (D i) a b (φ i)
  map_add' φ ψ := by
    funext i
    ext p
    simp [scaleTangent]
  map_smul' t φ := by
    funext i
    ext p
    change scaleQuotient k (D i) a b (t • φ i (scaleIdeal k (D i) a⁻¹ b⁻¹ p)) =
      t • scaleQuotient k (D i) a b (φ i (scaleIdeal k (D i) a⁻¹ b⁻¹ p))
    exact (scaleQuotient k (D i) a b).toLinearMap.map_smul _ _

@[simp] theorem scaleTangentFamily_apply (a b : kˣ) (φ : T) (i : ι) :
    scaleTangentFamily k D a b φ i = scaleTangent k (D i) a b (φ i) := rfl

/-- Project each component of a tangent family onto the same bidegree. -/
def tangentFamilyDegreeProject (d : ℤ × ℤ) (φ : T) : T :=
  fun i => (degreeProject k (D i) d.1 d.2 (φ i)).val

theorem tangentFamilyDegreeProject_mem_sector (d : ℤ × ℤ) (φ : T) :
    tangentFamilyDegreeProject k D d φ ∈ tangentFamilySector k D d.1 d.2 :=
  (mem_tangentFamilySector k D _ _ _).mpr fun i => (degreeProject k (D i) d.1 d.2 (φ i)).prop

private def rowCoeff (i : ι) (r : GeneratorRow (D i)) (c : StandardCell (D i)) :
    T →ₗ[k] k :=
  ((LinearMap.proj c).comp (quotientCoefficients k (D i)).toLinearMap).comp
    (((LinearMap.applyₗ (rowGenerator k (D i) r)).restrictScalars k).comp (LinearMap.proj i))

private theorem tangent_eq_of_rowCoeff_eq {x y : T}
    (h : ∀ i r c, rowCoeff k D i r c x = rowCoeff k D i r c y) : x = y := by
  funext i
  apply hom_ext_rows k (D i)
  intro r
  apply (quotientCoefficients k (D i)).injective
  funext c
  exact h i r c

private theorem rowCoeff_project (d : ℤ × ℤ) (x : T) (i : ι)
    (r : GeneratorRow (D i)) (c : StandardCell (D i)) :
    rowCoeff k D i r c (tangentFamilyDegreeProject k D d x) =
      if rowCellDegree (D i) r c = d then rowCoeff k D i r c x else 0 := by
  change quotientCoefficients k (D i) ((degreeProject k (D i) d.1 d.2 (x i)).val
    (rowGenerator k (D i) r)) c = _
  simp only [degreeProject_rowGenerator, coefficient_projectRowValue,
    degreeTarget_iff_rowCellDegree, Prod.eta]
  rfl

/-- Projection of a tangent family to one bidegree, as a linear map. -/
def tangentFamilyDegreeProjectLinear (d : ℤ × ℤ) : T →ₗ[k] T where
  toFun := tangentFamilyDegreeProject k D d
  map_add' x y := by
    apply tangent_eq_of_rowCoeff_eq k D
    intro i r c
    simp only [rowCoeff_project, map_add]
    split <;> simp
  map_smul' a x := by
    apply tangent_eq_of_rowCoeff_eq k D
    intro i r c
    simp only [rowCoeff_project, map_smul, RingHom.id_apply]
    split <;> simp

@[simp] theorem tangentFamilyDegreeProjectLinear_apply (d : ℤ × ℤ) (x : T) :
    tangentFamilyDegreeProjectLinear k D d x = tangentFamilyDegreeProject k D d x :=
  rfl

/-- On the sector of bidegree `e`, the projection to `d` is the identity or zero. -/
theorem tangentFamilyDegreeProject_of_mem_sector (d e : ℤ × ℤ) (x : T)
    (hx : x ∈ tangentFamilySector k D e.1 e.2) :
    tangentFamilyDegreeProject k D d x = if d = e then x else 0 := by
  have hi := (mem_tangentFamilySector k D _ _ x).mp hx
  apply tangent_eq_of_rowCoeff_eq k D
  intro i r c
  rw [rowCoeff_project]
  by_cases h : d = e
  · subst e
    rw [ite_eq_left rfl]
    split_ifs with hc
    · rfl
    · exact (hi i r c (fun hh ↦ hc
        (((degreeTarget_iff_rowCellDegree _ _ _ _ _).mp hh).trans (Prod.eta _)))).symm
  · rw [ite_eq_right h, map_zero]
    split_ifs with hc
    · exact hi i r c fun hh ↦ h (hc.symm.trans
        (((degreeTarget_iff_rowCellDegree _ _ _ _ _).mp hh).trans (Prod.eta _)))
    · rfl

theorem scaleTangentFamily_of_mem_sector (a b : kˣ) {d : ℤ × ℤ}
    {φ : T} (hφ : φ ∈ tangentFamilySector k D d.1 d.2) :
    scaleTangentFamily k D a b φ = (↑(a ^ d.1 * b ^ d.2) : k) • φ := by
  funext i
  exact scaleTangent_of_homogeneous k (D i) a b d.1 d.2 (φ i)
    ((mem_tangentFamilySector k D _ _ _).mp hφ i)

variable [Fintype ι]

/-- The finite set containing every bidegree with a possible nonzero coordinate
in the ambient tangent family. -/
def tangentFamilyDegrees : Finset (ℤ × ℤ) :=
  Finset.univ.biUnion fun i => coordinateDegrees (D i)

private theorem rowCellDegree_mem_tangentFamilyDegrees (i : ι)
    (r : GeneratorRow (D i)) (c : StandardCell (D i)) :
    rowCellDegree (D i) r c ∈ tangentFamilyDegrees D :=
  Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (rowCellDegreeIndex (D i) r c).prop⟩

theorem sum_tangentFamilyDegreeProject (φ : T) :
    ∑ d : tangentFamilyDegrees D, tangentFamilyDegreeProject k D d.val φ = φ := by
  apply tangent_eq_of_rowCoeff_eq k D
  intro i r c
  rw [map_sum, Finset.sum_eq_single ⟨_, rowCellDegree_mem_tangentFamilyDegrees D i r c⟩]
  · rw [rowCoeff_project, ite_eq_left rfl]
  · intro d _ hd
    rw [rowCoeff_project, ite_eq_right fun h => hd (Subtype.ext h.symm)]
  · simp

theorem tangentFamilyDegreeProject_eq_zero_of_notMem {d : ℤ × ℤ}
    (hd : d ∉ tangentFamilyDegrees D) (φ : T) : tangentFamilyDegreeProject k D d φ = 0 := by
  funext i
  have h : d ∉ coordinateDegrees (D i) := fun hm =>
    hd (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hm⟩)
  have hz := (degreeProject k (D i) d.1 d.2 (φ i)).prop
  simp only [homogeneousSector_eq_bot_of_notMem_coordinateDegrees k (D i) d h,
    Submodule.mem_bot] at hz
  exact hz

private theorem units_zpow_ext [Infinite k] {a b : ℤ} (h : ∀ x : kˣ, x ^ a = x ^ b) : a = b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this (fun x => (h x).symm) (le_of_not_ge hab)).symm
  let n := (b - a).toNat
  have hn : (n : ℤ) = b - a := Int.toNat_of_nonneg (sub_nonneg.mpr hab)
  have hnPow (x : kˣ) : x ^ n = 1 := by
    rw [← zpow_natCast, hn, zpow_sub, ← h x, mul_inv_cancel]
  have hp : (Polynomial.X : Polynomial k) ^ n = 1 := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hinf : Set.Infinite ((Set.univ : Set k) \ {0}) :=
      Set.infinite_univ.sdiff (Set.finite_singleton 0)
    apply hinf.mono
    intro x hx
    have hne : x ≠ 0 := hx.2
    simpa using congrArg Units.val (hnPow (Units.mk0 x hne))
  have hzero : n = 0 := by simpa using congrArg Polynomial.natDegree hp
  omega

private def tangentWeightCharacter (d : ℤ × ℤ) : (kˣ × kˣ) →* k where
  toFun p := ↑(p.1 ^ d.1 * p.2 ^ d.2)
  map_one' := by simp
  map_mul' x y := by simp [mul_zpow]; ac_rfl

private theorem tangentWeightCharacter_injective [Infinite k] :
    Function.Injective (tangentWeightCharacter k) := by
  intro d e h
  apply Prod.ext
  · apply units_zpow_ext k
    intro x
    apply Units.ext
    simpa [tangentWeightCharacter] using DFunLike.congr_fun h (x, 1)
  · apply units_zpow_ext k
    intro y
    apply Units.ext
    simpa [tangentWeightCharacter] using DFunLike.congr_fun h (1, y)

/-- Stability under all simultaneous torus rescalings implies stability under
every bidegree projection. -/
theorem tangentFamilyDegreeProject_mem_of_scaleTangentFamily_stable [Infinite k]
    (V : Submodule k T)
    (hStable : ∀ (a b : kˣ) (φ : T), φ ∈ V → scaleTangentFamily k D a b φ ∈ V)
    (d : ℤ × ℤ) {φ : T} (hφ : φ ∈ V) :
    tangentFamilyDegreeProject k D d φ ∈ V := by
  classical
  by_cases hd : d ∈ tangentFamilyDegrees D
  · let χ : tangentFamilyDegrees D → (kˣ × kˣ) →* k :=
      fun e => tangentWeightCharacter k e.val
    have hχ : LinearIndependent k (fun e : tangentFamilyDegrees D => (χ e : (kˣ × kˣ) → k)) :=
      (linearIndependent_monoidHom _ _).comp χ
        ((tangentWeightCharacter_injective k).comp Subtype.val_injective)
    let E : (kˣ × kˣ) → tangentFamilyDegrees D → k := fun t e => χ e t
    have hspan : Submodule.span k (Set.range E) = ⊤ :=
      (span_flip_eq_top_iff_linearIndependent (f := fun e => (χ e : (kˣ × kˣ) → k))).mpr hχ
    let F := Fintype.linearCombination k (fun e : tangentFamilyDegrees D =>
      tangentFamilyDegreeProject k D e.val φ)
    have hEval (t : kˣ × kˣ) : F (E t) = scaleTangentFamily k D t.1 t.2 φ := by
      conv_rhs => rw [← sum_tangentFamilyDegreeProject k D φ]
      rw [map_sum, Fintype.linearCombination_apply]
      refine Finset.sum_congr rfl fun e _ => ?_
      exact (scaleTangentFamily_of_mem_sector k D t.1 t.2
        (tangentFamilyDegreeProject_mem_sector k D e.val φ)).symm
    have hIncl : Submodule.span k (Set.range E) ≤ V.comap F := by
      apply Submodule.span_le.mpr
      rintro _ ⟨t, rfl⟩
      change F (E t) ∈ V
      rw [hEval t]
      exact hStable t.1 t.2 φ hφ
    let e : tangentFamilyDegrees D := ⟨d, hd⟩
    have hm : F (Pi.single e 1) ∈ V := (hspan ▸ hIncl) Submodule.mem_top
    simpa [F, Fintype.linearCombination_apply, Pi.single_apply, e] using hm
  · rw [tangentFamilyDegreeProject_eq_zero_of_notMem k D hd φ]
    exact V.zero_mem

end QtSelection.Geometry.Replication
