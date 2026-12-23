import QtSelection.Geometry.Character.PointConormalNaturality

/-!
# The point conormal fiber in a chosen localization

This comparison applies to actual local algebras with specified germ maps.
The kernel of their defining map is the localization of the affine kernel.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.Character

universe u

variable {K A B A' B' : Type u} [Field K] [CommRing A] [CommRing B]
  [CommRing A'] [CommRing B'] [Algebra K A] [Algebra K B] [Algebra K A'] [Algebra K B']
  [Algebra A A'] [Algebra B B'] [IsScalarTower K A A'] [IsScalarTower K B B']
  (f : A →ₐ[K] B) (g : A' →ₐ[K] B') (e : B →ₐ[K] K) (e' : B' →ₐ[K] K)
  (hComm : g.toRingHom.comp (algebraMap A A') = (algebraMap B B').comp f.toRingHom)

omit [IsScalarTower K A A'] [IsScalarTower K B B'] in
include hComm in
theorem localizedAlgebraMap_mem_ker (x : RingHom.ker f.toRingHom) :
    g (algebraMap A A' x) = 0 := by
  have hx : f x = 0 := RingHom.mem_ker.mp x.property
  have h := DFunLike.congr_fun hComm (x : A)
  change g (algebraMap A A' x) = algebraMap B B' (f x) at h
  rw [h, hx, map_zero]

/-- Localizing both algebras at compatible submonoids does not change
their conormal fiber at a point extending through the localization. -/
theorem exists_pointConormalFiberEquiv_of_localizing_maps
    (M : Submonoid A) (N : Submonoid B) [IsLocalization M A'] [IsLocalization N B']
    (hMN : M.map f.toRingHom = N)
    (hPoint : (e'.comp g).comp (IsScalarTower.toAlgHom K A A') = e.comp f) :
    ∃ w : PointConormalFiber f e ≃ₗ[K] PointConormalFiber g e',
      ∀ (c : K) (x : RingHom.ker f.toRingHom),
        let : Algebra A K := (e.comp f).toRingHom.toAlgebra
        let : Algebra A' K := (e'.comp g).toRingHom.toAlgebra
        w (c ⊗ₜ[A] x) = c ⊗ₜ[A']
          (⟨algebraMap A A' x, localizedAlgebraMap_mem_ker f g hComm x⟩ :
            RingHom.ker g.toRingHom) := by
  have hMN' : M ≤ N.comap f.toRingHom := hMN.symm ▸ Submonoid.le_comap_map M
  let loc : A' →+* B' := IsLocalization.map B' f.toRingHom hMN'
  have hLoc : loc = g.toRingHom := by
    apply IsLocalization.ringHom_ext M
    refine (RingHom.ext fun x ↦ ?_).trans hComm.symm
    exact IsLocalization.map_eq (T := N) (S := A') (Q := B') hMN' x
  let g₀ : A' →ₐ[K] B' :=
    { toRingHom := loc
      commutes' := fun k ↦ by
        change loc (algebraMap K A' k) = algebraMap K B' k
        rw [IsScalarTower.algebraMap_apply K A A']
        change IsLocalization.map B' f.toRingHom hMN' (algebraMap A A' (algebraMap K A k)) = _
        rw [IsLocalization.map_eq]
        change algebraMap B B' (f (algebraMap K A k)) = algebraMap K B' k
        rw [f.commutes, ← IsScalarTower.algebraMap_apply K B B'] }
  have hg₀ : g = g₀ := AlgHom.toRingHom_injective hLoc.symm
  subst g
  let : Algebra A K := (e.comp f).toRingHom.toAlgebra
  let : Algebra A' K := (e'.comp g₀).toRingHom.toAlgebra
  let : IsScalarTower A A' K := IsScalarTower.of_algebraMap_eq fun a ↦
    (AlgHom.congr_fun hPoint a).symm
  let j := RingHom.toKerIsLocalization A' B' f.toRingHom hMN'
  let : IsLocalizedModule M j :=
    RingHom.toKerIsLocalization_isLocalizedModule (S := A') B' f.toRingHom hMN
  let t := (IsLocalizedModule.isBaseChange M A' j).equiv
  let w := (TensorProduct.AlgebraTensorModule.cancelBaseChange A A' K K (RingHom.ker f.toRingHom)).symm.trans
    (t.baseChange (A := K))
  refine ⟨w, ?_⟩
  intro c x
  change w (c ⊗ₜ[A] x) = c ⊗ₜ[A'] _
  simp only [w, LinearEquiv.trans_apply, TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
    LinearEquiv.baseChange_tmul]
  erw [IsBaseChange.equiv_tmul, one_smul]
  rfl

end QtSelection.Geometry.Character
