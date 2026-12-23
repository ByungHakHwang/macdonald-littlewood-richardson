import QtSelection.Geometry.Canonical.KoszulTopDualTransition
import QtSelection.Geometry.Canonical.SchemeModuleStalkRegularExt

/-!
# Independence of the regular equations in the top Ext comparison
-/

noncomputable section

open CategoryTheory CategoryTheory.Abelian RingTheory.Sequence
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {k : ℕ}
  (a b : Fin (k + 1) → R)
  (hGenA : Ideal.ofList (List.ofFn a) = RingHom.ker (algebraMap R S))
  (hGenB : Ideal.ofList (List.ofFn b) = RingHom.ker (algebraMap R S))
  (ha : IsWeaklyRegular R (List.ofFn a)) (hb : IsWeaklyRegular R (List.ofFn b))

local notation "q" => (k + 1)
local notation "cA" => regularQuotientConormalBasis a hGenA ha
local notation "cB" => regularQuotientConormalBasis b hGenB hb

/-- The reduced change-of-equations matrix gives the change of basis of the
actual conormal module, hence its determinant gives the volume transition. -/
theorem regularQuotientConormalVolume_transition
    (M : Matrix (Koszul.KoszulFin.{u} q) (Koszul.KoszulFin.{u} q) R)
    (hCov : (Koszul.coordinateCovector (Koszul.finEquations b)).comp
      (Matrix.toLin (Pi.basisFun R (Koszul.KoszulFin.{u} q))
        (Pi.basisFun R (Koszul.KoszulFin.{u} q)) M) =
        Koszul.coordinateCovector (Koszul.finEquations a)) :
    exteriorPower.ιMulti S q cA =
      algebraMap R S M.det • exteriorPower.ιMulti S q cB := by
  classical
  let J : Ideal R := RingHom.ker (algebraMap R S)
  have hJ (f : Fin q → R)
      (hGen : Ideal.ofList (List.ofFn f) = J) (i : Fin q) : f i ∈ J := by
    rw [← hGen]
    exact Ideal.subset_span (List.mem_ofFn.mpr ⟨i, rfl⟩)
  have hSum (i : Fin q) : a i = ∑ j : Fin q, M (ULift.up j) (ULift.up i) * b j := by
    have h := LinearMap.congr_fun hCov
      (Pi.basisFun R (Koszul.KoszulFin.{u} q) (ULift.up i))
    simp only [LinearMap.comp_apply, Matrix.toLin_self, map_sum, map_smul,
      Koszul.coordinateCovector_apply_basis, Koszul.finEquations, smul_eq_mul] at h
    exact h.symm.trans (Fintype.sum_equiv (Equiv.ulift : Koszul.KoszulFin.{u} q ≃ Fin q)
      _ _ (fun _ ↦ rfl))
  have hRep (i : Fin q) : cA i = (cB).equivFun.symm
      (fun j ↦ algebraMap R S (M (ULift.up j) (ULift.up i))) := by
    let eqA : J := ⟨a i, hJ a hGenA i⟩
    let eqB (j : Fin q) : J := ⟨b j, hJ b hGenB j⟩
    have hEq : eqA = ∑ j : Fin q, M (ULift.up j) (ULift.up i) • eqB j := by
      apply Subtype.ext
      simpa only [eqA, eqB, Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul] using hSum i
    rw [regularQuotientConormalBasis_apply a hGenA ha i eqA.property]
    change (1 : S) ⊗ₜ[R] eqA = _
    rw [hEq, Module.Basis.equivFun_symm_apply, TensorProduct.tmul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [TensorProduct.tmul_smul, IsScalarTower.algebraMap_smul S,
      regularQuotientConormalBasis_apply b hGenB hb j (eqB j).property]
  let e : Fin q ≃ Koszul.KoszulFin.{u} q := Equiv.ulift.symm
  have hMat : (cB).toMatrix cA = (M.submatrix e e).map (algebraMap R S) := by
    ext i j
    rw [Module.Basis.toMatrix_apply, ← Module.Basis.equivFun_apply, hRep,
      LinearEquiv.apply_symm_apply]
    rfl
  apply (topExteriorCoordinate cB).injective
  rw [map_smul, topExteriorCoordinate_ιMulti, topExteriorCoordinate_ιMulti,
    Module.Basis.det_self, smul_eq_mul, mul_one, Module.Basis.det_apply, hMat]
  change ((algebraMap R S).mapMatrix (M.submatrix e e)).det = _
  rw [← RingHom.map_det, Matrix.det_submatrix_equiv_self]

set_option maxHeartbeats 1450000 in
/-- The top Ext identification with the dual conormal determinant is
independent of the ordered regular equations used in its construction. -/
theorem extRegularQuotientTopEquiv_eq (hS : Function.Surjective (algebraMap R S)) :
    extRegularQuotientTopEquiv a hGenA hS ha = extRegularQuotientTopEquiv b hGenB hS hb := by
  classical
  let I (f : Fin q → R) : Ideal R := Ideal.span (Set.range (Koszul.finEquations f))
  have hIeq : I a = I b :=
    ((Koszul.koszulSpan_eq_ofList a).trans hGenA).trans ((Koszul.koszulSpan_eq_ofList b).trans hGenB).symm
  let hI := hIeq.le
  obtain ⟨M, hCov⟩ := Koszul.exists_equationMatrix_of_ideal_le a b hI
  let f := Koszul.equationQuotientMap a b hI
  let eA := (koszulQuotientAlgEquiv a hGenA hS).toLinearEquiv.toModuleIso
  let eB := (koszulQuotientAlgEquiv b hGenB hS).toLinearEquiv.toModuleIso
  have hMaps : f ≫ eB.hom = eA.hom := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
    change koszulQuotientAlgEquiv b hGenB hS
      (Ideal.Quotient.factor hI (Ideal.Quotient.mk _ s)) =
      koszulQuotientAlgEquiv a hGenA hS (Ideal.Quotient.mk _ s)
    rw [Ideal.Quotient.factor_mk, koszulQuotientAlgEquiv_mk, koszulQuotientAlgEquiv_mk]
  let Eₐ := extKoszulQuotientLinearEquiv a hGenA hS q
  let Eᵦ := extKoszulQuotientLinearEquiv b hGenB hS q
  let wA := exteriorPower.ιMulti S q cA
  let wB := exteriorPower.ιMulti S q cB
  have hW : wA = algebraMap R S M.det • wB :=
    regularQuotientConormalVolume_transition a b hGenA hGenB ha hb M hCov
  apply LinearEquiv.ext
  intro α
  obtain ⟨r, hr⟩ := Koszul.topKoszulExtClass_surjective b hb (Eᵦ α)
  have hExt : Eₐ α = (Ext.mk₀ f).comp (Eᵦ α) (zero_add q) := by
    change (Ext.mk₀ eA.hom).comp α (zero_add q) =
      (Ext.mk₀ f).comp ((Ext.mk₀ eB.hom).comp α (zero_add q)) (zero_add q)
    rw [Ext.mk₀_comp_mk₀_assoc, hMaps]
  have hA : Eₐ α = Koszul.topKoszulExtClass a ha (M.det * r) := by
    rw [hExt, ← hr, Koszul.topKoszulExtClass_naturality a b ha hb _ hCov hI,
      LinearMap.det_toLin]
  have hAeval : extRegularQuotientTopEquiv a hGenA hS ha α wA = algebraMap R S (M.det * r) := by
    have h := extRegularQuotientTopEquiv_apply_topKoszulExtClass a hGenA hS ha (M.det * r)
    change extRegularQuotientTopEquiv a hGenA hS ha
      (Eₐ.symm (Koszul.topKoszulExtClass a ha (M.det * r))) wA = _ at h
    rw [← hA, LinearEquiv.symm_apply_apply] at h
    exact h
  have hBeval : extRegularQuotientTopEquiv b hGenB hS hb α wB = algebraMap R S r := by
    have h := extRegularQuotientTopEquiv_apply_topKoszulExtClass b hGenB hS hb r
    change extRegularQuotientTopEquiv b hGenB hS hb
      (Eᵦ.symm (Koszul.topKoszulExtClass b hb r)) wB = _ at h
    rw [hr, LinearEquiv.symm_apply_apply] at h
    exact h
  apply LinearMap.ext
  intro w
  let c := topExteriorCoordinate cA
  have hSpan : w = c w • wA := by
    apply c.injective
    have h₁ : c wA = 1 := (topExteriorCoordinate_ιMulti cA cA).trans
      (Module.Basis.det_self cA)
    rw [map_smul, h₁, smul_eq_mul, mul_one]
  rw [hSpan, map_smul, map_smul, hAeval, hW, map_smul, hBeval, map_mul]
  simp only [smul_eq_mul]

end QtSelection.Geometry.Canonical
