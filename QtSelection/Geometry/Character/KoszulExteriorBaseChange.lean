import QtSelection.Geometry.Character.KoszulExterior
import QtSelection.Geometry.Character.KoszulAlgebraMap

/-!
# Scalar extension of the exterior endomorphisms in the Koszul basis

The matrix entries are minors of the original coordinate map. This
identifies the exterior endomorphism after extending the coefficient ring.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.Koszul

universe u

variable {R : Type u} [CommRing R] {ι : Type u} [Fintype ι] [LinearOrder ι]

private abbrev orderedSubset {p : ℕ} (s : {s : Finset ι // s.card = p}) : Fin p → ι :=
  Subtype.val ∘ (Set.powersetCard.orderIsoOfFin s).toEquiv

private theorem exteriorMatrix_entry (p : ℕ) (f : (ι → R) →ₗ[R] ι → R)
    (s t : Set.powersetCard ι p) :
    let b := Pi.basisFun R ι
    (b.exteriorPower p).repr (exteriorPower.map p f (b.exteriorPower p t)) s =
      (Matrix.of fun i j : Fin p ↦ LinearMap.toMatrix (Pi.basisFun R ι) (Pi.basisFun R ι)
        f (orderedSubset s i) (orderedSubset t j)).det := by
  let b := Pi.basisFun R ι
  change (b.exteriorPower p).repr (exteriorPower.map p f (b.exteriorPower p t)) s = _
  rw [exteriorPower.basis_apply, exteriorPower.map_apply_ιMulti_family,
    exteriorPower.basis_repr_apply, exteriorPower.ιMulti_family,
    exteriorPower.ιMultiDual_apply_ιMulti]
  rw [← Matrix.det_transpose (Matrix.of _)]
  congr 1
  ext i j
  simp only [Matrix.of_apply, Function.comp_apply, Matrix.transpose_apply,
    LinearMap.toMatrix_apply, Module.Basis.coord_apply]
  rfl

private theorem toMatrix_gradeMap_apply (p : ℕ) (f : (ι → R) →ₗ[R] ι → R)
    (s t : {s : Finset ι // s.card = p}) :
    LinearMap.toMatrix (gradeBasis R ι p) (gradeBasis R ι p) (gradeMap R ι p f) s t =
      (Matrix.of fun i j : Fin p ↦ LinearMap.toMatrix (Pi.basisFun R ι) (Pi.basisFun R ι)
        f (orderedSubset s i) (orderedSubset t j)).det := by
  let b := Pi.basisFun R ι
  have hb : exteriorGradeBasis R ι p = b.exteriorPower p :=
    Module.Basis.reindex_refl (b.exteriorPower p)
  rw [gradeMap, LinearMap.toMatrix_toLin, LinearMap.toMatrix_apply, hb]
  exact exteriorMatrix_entry p f s t

variable (A : Type u) [CommRing A] [Algebra R A]

omit [Fintype ι] in
private theorem gradeCoefficientMap_repr (p : ℕ) (x : grade R ι p)
    (s : {s : Finset ι // s.card = p}) :
    (gradeBasis A ι p).repr (gradeCoefficientMap A p x) s =
      algebraMap R A ((gradeBasis R ι p).repr x s) := by
  let lhs := (((gradeBasis A ι p).coord s).restrictScalars R).comp (gradeCoefficientMap A p)
  let rhs := (Algebra.linearMap R A).comp ((gradeBasis R ι p).coord s)
  have h : lhs = rhs := by
    apply (gradeBasis R ι p).ext
    intro t
    change (gradeBasis A ι p).repr (gradeCoefficientMap A p (gradeBasis R ι p t)) s =
      algebraMap R A ((gradeBasis R ι p).repr (gradeBasis R ι p t) s)
    rw [gradeCoefficientMap_basis, Module.Basis.repr_self, Module.Basis.repr_self]
    by_cases e : t = s <;> simp [e]
  exact DFunLike.congr_fun h x

private theorem gradeCoefficientMap_gradeMap (M : Matrix ι ι R) (p : ℕ) (x : grade R ι p) :
    gradeCoefficientMap A p (gradeMap R ι p (Matrix.toLin (Pi.basisFun R ι) (Pi.basisFun R ι) M) x) =
      gradeMap A ι p (Matrix.toLin (Pi.basisFun A ι) (Pi.basisFun A ι) (M.map (algebraMap R A)))
        (gradeCoefficientMap A p x) := by
  let f := gradeMap R ι p (Matrix.toLin (Pi.basisFun R ι) (Pi.basisFun R ι) M)
  let g := gradeMap A ι p (Matrix.toLin (Pi.basisFun A ι) (Pi.basisFun A ι) (M.map (algebraMap R A)))
  suffices h : (gradeCoefficientMap A p).comp f = (g.restrictScalars R).comp (gradeCoefficientMap A p) from
    DFunLike.congr_fun h x
  apply (gradeBasis R ι p).ext
  intro t
  apply (gradeBasis A ι p).repr.injective
  ext s
  change (gradeBasis A ι p).repr (gradeCoefficientMap A p (f (gradeBasis R ι p t))) s =
    (gradeBasis A ι p).repr (g (gradeCoefficientMap A p (gradeBasis R ι p t))) s
  rw [gradeCoefficientMap_repr, gradeCoefficientMap_basis, ← LinearMap.toMatrix_apply, ← LinearMap.toMatrix_apply]
  simp only [f, g, toMatrix_gradeMap_apply, LinearMap.toMatrix_toLin, RingHom.map_det]
  congr 1

/-- Scalar extension of the subset-basis exterior map is the exterior
map of the coefficientwise extended matrix. -/
theorem gradeBaseChangeEquiv_mapGrade (M : Matrix ι ι R) (p : ℕ) (z : A ⊗[R] grade R ι p) :
    gradeBaseChangeEquiv A p
      (TensorProduct.map LinearMap.id
        (gradeMap R ι p (Matrix.toLin (Pi.basisFun R ι) (Pi.basisFun R ι) M)) z) =
      gradeMap A ι p (Matrix.toLin (Pi.basisFun A ι) (Pi.basisFun A ι) (M.map (algebraMap R A)))
        (gradeBaseChangeEquiv A p z) := by
  let e := (gradeBaseChangeEquiv (R := R) (ι := ι) A p).restrictScalars R
  let f := gradeMap R ι p (Matrix.toLin (Pi.basisFun R ι) (Pi.basisFun R ι) M)
  let g := gradeMap A ι p (Matrix.toLin (Pi.basisFun A ι) (Pi.basisFun A ι) (M.map (algebraMap R A)))
  suffices h : e.toLinearMap.comp (TensorProduct.map LinearMap.id f) = (g.restrictScalars R).comp e.toLinearMap from
    DFunLike.congr_fun h z
  apply TensorProduct.ext'
  intro a x
  change gradeBaseChangeEquiv A p (TensorProduct.map LinearMap.id f (a ⊗ₜ[R] x)) =
    g (gradeBaseChangeEquiv A p (a ⊗ₜ[R] x))
  rw [TensorProduct.map_tmul, LinearMap.id_apply]
  rw [gradeBaseChangeEquiv_tmul, gradeBaseChangeEquiv_tmul, map_smul]
  exact congrArg (a • ·) (gradeCoefficientMap_gradeMap A M p x)

end QtSelection.Geometry.Koszul
