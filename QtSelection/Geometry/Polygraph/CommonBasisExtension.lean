import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Extending common bases across a submodule and its quotient
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph

variable {R M α β : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (J : Submodule R M) (bJ : Module.Basis α R J) (bQ : Module.Basis β R (M ⧸ J))
    (v : β → M) (hv : ∀ i, J.mkQ (v i) = bQ i)

private def quotientBasisLift : (M ⧸ J) →ₗ[R] M := bQ.constr R v

private theorem quotientBasisLift_of_basis (i : β) :
    quotientBasisLift J bQ v (bQ i) = v i :=
  bQ.constr_basis R v i

include hv in
private theorem quotientBasisLift_rightInverse :
    J.mkQ.comp (quotientBasisLift J bQ v) = LinearMap.id := by
  apply bQ.ext
  intro i
  rw [LinearMap.comp_apply, quotientBasisLift_of_basis, hv, LinearMap.id_apply]

include hv in
private def splitQuotientEquiv : (J × (M ⧸ J)) ≃ₗ[R] M := by
  let t := quotientBasisLift J bQ v
  have ht (q : M ⧸ J) : J.mkQ (t q) = q :=
    DFunLike.congr_fun (quotientBasisLift_rightInverse J bQ v hv) q
  refine
    { toFun := fun p ↦ p.1.val + t p.2
      invFun := fun x ↦ (⟨x - t (J.mkQ x), by
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, ht, sub_self]⟩, J.mkQ x)
      left_inv := ?_
      right_inv := ?_
      map_add' := ?_
      map_smul' := ?_ }
  · rintro ⟨a, q⟩ ⟨a', q'⟩
    change a.val + a'.val + t (q + q') = a.val + t q + (a'.val + t q')
    rw [map_add]
    ac_rfl
  · rintro r ⟨a, q⟩
    change r • a.val + t (r • q) = r • (a.val + t q)
    rw [map_smul, smul_add]
  · rintro ⟨a, q⟩
    have h : J.mkQ (a.val + t q) = q := by
      rw [map_add, ht, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero (p := J)).mpr a.property, zero_add]
    apply Prod.ext
    · apply Subtype.ext
      change a.val + t q - t (J.mkQ (a.val + t q)) = a.val
      rw [h, add_sub_cancel_right]
    · exact h
  · intro x
    exact sub_add_cancel _ _

include v hv in
/-- Join the basis of the submodule with chosen lifts of the quotient basis. -/
def extendQuotientBasis : Module.Basis (α ⊕ β) R M :=
  (bJ.prod bQ).map (splitQuotientEquiv J bQ v hv)

@[simp]
theorem extendQuotientBasis_inl (i : α) :
    extendQuotientBasis J bJ bQ v hv (.inl i) = (bJ i).val := by
  change ((bJ.prod bQ) (.inl i)).1.val + quotientBasisLift J bQ v ((bJ.prod bQ) (.inl i)).2 = _
  rw [Module.Basis.prod_apply_inl_fst, Module.Basis.prod_apply_inl_snd, map_zero, add_zero]

@[simp]
theorem extendQuotientBasis_inr (i : β) :
    extendQuotientBasis J bJ bQ v hv (.inr i) = v i := by
  change ((bJ.prod bQ) (.inr i)).1.val + quotientBasisLift J bQ v ((bJ.prod bQ) (.inr i)).2 = _
  rw [Module.Basis.prod_apply_inr_fst, Module.Basis.prod_apply_inr_snd, Submodule.coe_zero, zero_add,
    quotientBasisLift_of_basis]

/-- The joined basis spans a submodule by the chosen subsets if its kernel and
quotient are spanned by those subsets and the chosen lifts belong to it. -/
theorem submodule_eq_span_extendedBasis (I : Submodule R M) (sJ : Set α) (sQ : Set β)
    (hJ : I.comap J.subtype = Submodule.span R (bJ '' sJ))
    (hQ : I.map J.mkQ ≤ Submodule.span R (bQ '' sQ))
    (hL : ∀ i ∈ sQ, v i ∈ I) :
    I = Submodule.span R (extendQuotientBasis J bJ bQ v hv '' (Sum.inl '' sJ ∪ Sum.inr '' sQ)) := by
  let E := extendQuotientBasis J bJ bQ v hv
  let U := Submodule.span R (E '' (Sum.inl '' sJ ∪ Sum.inr '' sQ))
  have hU : U ≤ I := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    rcases hi with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · rw [extendQuotientBasis_inl]
      have h : bJ i ∈ I.comap J.subtype := by
        rw [hJ]
        exact Submodule.subset_span ⟨i, hi, rfl⟩
      exact h
    · rw [extendQuotientBasis_inr]
      exact hL i hi
  refine le_antisymm ?_ hU
  intro x hx
  let t := quotientBasisLift J bQ v
  have hLift : Submodule.span R (bQ '' sQ) ≤ U.comap t := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    change t (bQ i) ∈ U
    rw [show t (bQ i) = v i from quotientBasisLift_of_basis J bQ v i,
      ← extendQuotientBasis_inr J bJ bQ v hv i]
    exact Submodule.subset_span ⟨.inr i, Or.inr ⟨i, hi, rfl⟩, rfl⟩
  have hqx : J.mkQ x ∈ Submodule.span R (bQ '' sQ) := hQ ⟨x, hx, rfl⟩
  have ht : t (J.mkQ x) ∈ U := hLift hqx
  have hy : x - t (J.mkQ x) ∈ J := by
    have h := DFunLike.congr_fun (quotientBasisLift_rightInverse J bQ v hv) (J.mkQ x)
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub]
    change J.mkQ (t (J.mkQ x)) = J.mkQ x at h
    rw [h, sub_self]
  let y : J := ⟨x - t (J.mkQ x), hy⟩
  have hyI : y ∈ Submodule.span R (bJ '' sJ) := by
    rw [← hJ]
    exact I.sub_mem hx (hU ht)
  have hIncl : Submodule.span R (bJ '' sJ) ≤ U.comap J.subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    change (bJ i).val ∈ U
    rw [← extendQuotientBasis_inl J bJ bQ v hv i]
    exact Submodule.subset_span ⟨.inl i, Or.inl ⟨i, hi, rfl⟩, rfl⟩
  have hyU : x - t (J.mkQ x) ∈ U := hIncl hyI
  rw [← sub_add_cancel x (t (J.mkQ x))]
  exact U.add_mem hyU ht

end QtSelection.Geometry.Polygraph
