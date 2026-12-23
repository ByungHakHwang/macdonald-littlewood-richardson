import QtSelection.Geometry.Character.KoszulExteriorBaseChange

/-!
# Trace of a weighted Koszul term over a coefficient algebra
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.Koszul

universe u

variable (K F : Type u) [CommRing K] [CommRing F] [Algebra K F]
variable {ι : Type u} [Fintype ι] [LinearOrder ι]

local notation "matrixMap[" r "," M "]" => Matrix.toLin (Pi.basisFun r ι) (Pi.basisFun r ι) M

/-- In the subset basis, an exterior map given by a scalar matrix and a
native coefficient map act on the two tensor factors separately. -/
theorem gradeBaseChangeEquiv_weightedMap (ψ : F →ₐ[K] F) (M : Matrix ι ι K) (p : ℕ)
    (z : F ⊗[K] grade K ι p) :
    gradeBaseChangeEquiv F p (TensorProduct.map ψ.toLinearMap (gradeMap K ι p matrixMap[K,M]) z) =
      gradeMap F ι p matrixMap[F,M.map (algebraMap K F)]
        (gradeMapCoefficients ψ p (gradeBaseChangeEquiv F p z)) := by
  let g := gradeMap K ι p matrixMap[K,M]
  have hz := TensorProduct.map_map (LinearMap.id : F →ₗ[K] F) g ψ.toLinearMap
    (LinearMap.id : grade K ι p →ₗ[K] grade K ι p) z
  simp only [LinearMap.id_comp, LinearMap.comp_id] at hz
  change gradeBaseChangeEquiv F p (TensorProduct.map ψ.toLinearMap g z) = _
  rw [← hz]
  unfold g
  rw [gradeBaseChangeEquiv_mapGrade, gradeBaseChangeEquiv_mapCoefficients]

/-- The trace on the actual coefficient-valued Koszul term is the product
of the coefficient trace and the exterior trace of the scalar matrix. -/
theorem trace_gradeWeightedMap [Module.Free K F] [Module.Finite K F] (ψ : F →ₐ[K] F) (M : Matrix ι ι K) (p : ℕ) :
    LinearMap.trace K (grade F ι p)
      ((gradeMap F ι p matrixMap[F,M.map (algebraMap K F)]).restrictScalars K ∘ₗ gradeMapCoefficients ψ p) =
      LinearMap.trace K F ψ.toLinearMap * LinearMap.trace K (⋀[K]^p (ι → K))
        (exteriorPower.map p matrixMap[K,M]) := by
  let e : (F ⊗[K] grade K ι p) ≃ₗ[K] grade F ι p :=
    (gradeBaseChangeEquiv (R := K) (ι := ι) F p).restrictScalars K
  let X := grade K ι p
  let hFree : Module.Free K X := Module.Free.of_basis (gradeBasis K ι p)
  let hFinite : Module.Finite K X := Module.Finite.of_basis (gradeBasis K ι p)
  let g : X →ₗ[K] X := gradeMap K ι p matrixMap[K,M]
  let f : Module.End K (F ⊗[K] X) := TensorProduct.map ψ.toLinearMap g
  have hConj : e.conj f =
      (gradeMap F ι p matrixMap[F,M.map (algebraMap K F)]).restrictScalars K ∘ₗ gradeMapCoefficients ψ p := by
    apply LinearMap.ext
    intro x
    have h : e (f (e.symm x)) =
        gradeMap F ι p matrixMap[F,M.map (algebraMap K F)]
          (gradeMapCoefficients ψ p (e (e.symm x))) :=
      gradeBaseChangeEquiv_weightedMap K F ψ M p (e.symm x)
    rw [LinearEquiv.apply_symm_apply] at h
    exact h
  calc
    _ = LinearMap.trace K (grade F ι p) (e.conj f) := congrArg _ hConj.symm
    _ = LinearMap.trace K _ f := @LinearMap.trace_conj' K _ (F ⊗[K] X) _ _ (grade F ι p)
      (grade F ι p).addCommGroup _ f e
    _ = LinearMap.trace K F ψ.toLinearMap * LinearMap.trace K X g := by
      have h := @LinearMap.trace_tensorProduct' K _ F _ _ X _ _ inferInstance inferInstance hFree hFinite
        ψ.toLinearMap g
      exact h
    _ = _ := congrArg (LinearMap.trace K F ψ.toLinearMap * ·) (trace_gradeMap K ι p matrixMap[K,M])

end QtSelection.Geometry.Koszul
