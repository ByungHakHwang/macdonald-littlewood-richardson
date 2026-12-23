import QtSelection.Geometry.Character.KoszulPointTorAction
import QtSelection.Geometry.Character.KoszulPointConormal

/-!
# Equivariant comparison of point Tor and the conormal exterior power
-/

noncomputable section

open scoped TensorProduct

universe u

namespace QtSelection.Geometry.Koszul

open CategoryTheory CategoryTheory.MonoidalCategory RingTheory.Sequence

variable {R : Type u} [CommRing R] {n : ℕ}
variable (A : Type u) [CommRing A] [Algebra R A]

local notation "L" => KoszulFin n
local notation "I(" a ")" => Ideal.span (Set.range (finEquations a))

/-- The ambient ring automorphism on the underlying ideal of the equations. -/
def equationIdealCoefficientAction (σ : R ≃+* R) (a : Fin n → R)
    (hi : I(σ ∘ a) ≤ I(a)) (x : I(a)) : I(a) :=
  ⟨σ x, by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [← equationQuotientAutomorphism_apply_mk σ a hi,
      Ideal.Quotient.eq_zero_iff_mem.mpr x.property, map_zero]
    rfl⟩

/-- The canonical action on the conormal fibre of the equation ideal. It
specializes the original semilinear action on the ideal. -/
def equationIdealPointAction (σ : R ≃+* R)
    (hσ : ∀ r, algebraMap R A (σ r) = algebraMap R A r)
    (a : Fin n → R) (hi : I(σ ∘ a) ≤ I(a)) :
    A ⊗[R] I(a) →ₗ[A] A ⊗[R] I(a) := by
  let j := equationIdealCoefficientAction σ a hi
  apply LinearMap.liftBaseChange
  refine
    { toFun := fun x ↦ 1 ⊗ₜ[R] j x
      map_add' := ?_
      map_smul' := ?_ }
  · intro x y
    have hx : j (x + y) = j x + j y := Subtype.ext (map_add σ (x : R) (y : R))
    rw [hx, TensorProduct.tmul_add]
  · intro r x
    have hx : j (r • x) = σ r • j x := Subtype.ext (map_mul σ r x)
    simp only [hx, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      Algebra.smul_def, RingHom.id_apply, hσ]

@[simp]
theorem equationIdealPointAction_tmul (σ : R ≃+* R)
    (hσ : ∀ r, algebraMap R A (σ r) = algebraMap R A r)
    (a : Fin n → R) (hi : I(σ ∘ a) ≤ I(a)) (c : A) (x : I(a)) :
    equationIdealPointAction A σ hσ a hi (c ⊗ₜ[R] x) =
      c ⊗ₜ[R] equationIdealCoefficientAction σ a hi x := by
  simp [equationIdealPointAction, TensorProduct.smul_tmul', smul_eq_mul]

/-- The actual equation classes in the conormal fibre carry the reduced
matrix of the ambient automorphism. -/
theorem pointConormalCoordinateEquiv_equationIdealPointAction (σ : R ≃+* R)
    (hσ : ∀ r, algebraMap R A (σ r) = algebraMap R A r)
    (a : Fin n → R) (hr : IsWeaklyRegular R (List.ofFn a))
    (ha : ∀ i, algebraMap R A (a i) = 0)
    (hi : I(σ ∘ a) ≤ I(a)) (M : Matrix L L R)
    (hM : (coordinateCovector (finEquations a)).comp
        (Matrix.toLin (Pi.basisFun R L) (Pi.basisFun R L) M) =
      coordinateCovector (finEquations (σ ∘ a))) :
    (equationIdealPointAction A σ hσ a hi).comp
        (pointConormalCoordinateEquiv A a hr ha).toLinearMap =
      (pointConormalCoordinateEquiv A a hr ha).toLinearMap.comp
        (Matrix.toLin (Pi.basisFun A L) (Pi.basisFun A L) (M.map (algebraMap R A))) := by
  apply pointConormalCoordinateEquiv_intertwines
  intro j
  let gen (i : L) : I(a) := ⟨finEquations a i, Ideal.subset_span ⟨i, rfl⟩⟩
  have hrel : ∑ i : L, M i j • gen i = equationIdealCoefficientAction σ a hi (gen j) := by
    apply Subtype.ext
    have h := DFunLike.congr_fun hM (Pi.basisFun R L j)
    simp only [LinearMap.comp_apply, Matrix.toLin_self, map_sum, map_smul,
      coordinateCovector_apply_basis] at h
    simp only [Submodule.coe_sum, Submodule.coe_smul]
    exact h
  change equationIdealPointAction A σ hσ a hi ((1 : A) ⊗ₜ[R] gen j) = _
  rw [equationIdealPointAction_tmul, ← hrel, TensorProduct.tmul_sum]
  rw [← Pi.basisFun_apply, Matrix.toLin_self, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, Pi.basisFun_apply, pointConormalCoordinateEquiv_single, TensorProduct.tmul_smul]
  exact (IsScalarTower.algebraMap_smul A (M i j) ((1 : A) ⊗ₜ[R] gen i)).symm

/-- Equivariance of actual point Tor with the exterior power of the intrinsic
conormal fibre of the equation ideal. -/
@[reassoc]
theorem torPointIsoConormalExterior_hom_automorphism (σ : R ≃+* R)
    (hσ : ∀ r, algebraMap R A (σ r) = algebraMap R A r)
    (a : Fin n → R) (hr : IsWeaklyRegular R (List.ofFn a))
    (ha : ∀ i, algebraMap R A (a i) = 0)
    (hi : I(σ ∘ a) ≤ I(a)) (p : ℕ) :
    torPointAutomorphism A σ hσ a hi p ≫ (torPointIsoConormalExterior A a hr ha p).hom =
      (torPointIsoConormalExterior A a hr ha p).hom ≫
        ModuleCat.ofHom ((exteriorPower.map p
          (equationIdealPointAction A σ hσ a hi)).restrictScalars R) := by
  obtain ⟨M, hM⟩ := exists_equationMatrix_of_ideal_le (σ ∘ a) a hi
  simp only [torPointIsoConormalExterior, Iso.trans_hom, Category.assoc]
  rw [torPointIsoExterior_hom_automorphism_assoc A σ hσ a hr ha hi M hM p]
  congr 1
  apply ModuleCat.hom_ext
  let e := pointConormalCoordinateEquiv A a hr ha
  let f := Matrix.toLin (Pi.basisFun A L) (Pi.basisFun A L) (M.map (algebraMap R A))
  let g := equationIdealPointAction A σ hσ a hi
  have h := congrArg (exteriorPower.map p)
    (pointConormalCoordinateEquiv_equationIdealPointAction A σ hσ a hr ha hi M hM)
  simp only [exteriorPower.map_comp] at h
  apply LinearMap.ext
  intro x
  change exteriorPower.map p e.toLinearMap (exteriorPower.map p f x) =
    exteriorPower.map p g (exteriorPower.map p e.toLinearMap x)
  exact DFunLike.congr_fun h.symm x

end QtSelection.Geometry.Koszul
