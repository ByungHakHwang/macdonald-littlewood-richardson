module

public import QtSelection.Geometry.Polygraph.PartialEliminationFiltration
public import QtSelection.Geometry.Polygraph.PartialEliminationQuotientBasis

/-!
# Lifting a common basis of the partial elimination ideals

If the coefficient ring has a basis shared by all the partial elimination
ideals, then the surviving powers of each basis vector form a basis of the
one-variable quotient.
-/

@[expose] public noncomputable section

namespace QtSelection.Geometry.Polygraph

open Module Polynomial

private theorem lift_quotient_span {K V ι : Type*} [CommRing K] [AddCommGroup V]
    [Module K V] (P : Submodule K V) (w : ι → V)
    (hLI : LinearIndependent K (P.mkQ ∘ w))
    (hSp : Submodule.span K (Set.range (P.mkQ ∘ w)) = ⊤) :
    LinearIndependent K w ∧ IsCompl P (Submodule.span K (Set.range w)) := by
  refine ⟨LinearIndependent.of_comp P.mkQ hLI, ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro x hx hxw
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hxw
    change Finsupp.linearCombination K w c = x at hc
    have hcq : Finsupp.linearCombination K (P.mkQ ∘ w) c = 0 := by
      rw [← Finsupp.apply_linearCombination, hc, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hx
    have hc0 := (linearIndependent_iff.mp hLI) c hcq
    rw [← hc, hc0, map_zero]
  · apply codisjoint_iff.mpr
    apply top_unique
    intro x _
    have hmap : (Submodule.span K (Set.range w)).map P.mkQ = ⊤ := by
      rw [Submodule.map_span, ← Set.range_comp, hSp]
    have hx : P.mkQ x ∈ (Submodule.span K (Set.range w)).map P.mkQ := hmap ▸ Submodule.mem_top
    obtain ⟨y, hy, heq⟩ := hx
    exact Submodule.mem_sup.mpr
      ⟨x - y, (Submodule.Quotient.eq P).mp heq.symm, y, hy, sub_add_cancel _ _⟩

private theorem lift_quotient_layer {K M ι : Type*} [CommRing K] [AddCommGroup M]
    [Module K M] {P Q : Submodule K M} (hPQ : P ≤ Q) (w : ι → Q)
    (hLI : LinearIndependent K ((P.comap Q.subtype).mkQ ∘ w))
    (hSp : Submodule.span K (Set.range ((P.comap Q.subtype).mkQ ∘ w)) = ⊤) :
    LinearIndependent K (Q.subtype ∘ w) ∧
      Disjoint P (Submodule.span K (Set.range (Q.subtype ∘ w))) ∧
      P ⊔ Submodule.span K (Set.range (Q.subtype ∘ w)) = Q := by
  obtain ⟨hw, hCompl⟩ := lift_quotient_span (P.comap Q.subtype) w hLI hSp
  have hP : (P.comap Q.subtype).map Q.subtype = P := by
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr hPQ]
  have hSpan : (Submodule.span K (Set.range w)).map Q.subtype =
      Submodule.span K (Set.range (Q.subtype ∘ w)) := by
    rw [Submodule.map_span, ← Set.range_comp]
  refine ⟨hw.map' Q.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective), ?_, ?_⟩
  · rw [← hP, ← hSpan]
    exact Submodule.disjoint_map (f := Q.subtype) Subtype.val_injective hCompl.disjoint
  · rw [← hP, ← hSpan, ← Submodule.map_sup, hCompl.sup_eq_top, Submodule.map_top,
      Submodule.range_subtype]

variable {K R ι : Type*} [CommRing K] [CommRing R] [Algebra K R]

/-- The image of the underlying scalar basis vector times the indexed power of `X`. -/
def partialEliminationBasisVector (b : Basis ι K R) (cutoff : ι → ℕ)
    (J : Ideal (Polynomial R)) (j : Σ i : ι, Fin (cutoff i)) : Polynomial R ⧸ J :=
  Ideal.Quotient.mk J (monomial j.2 (b j.1))

private def eliminationLayerEquiv (cutoff : ι → ℕ) (d : ℕ) :
    {i // i ∉ {i | cutoff i ≤ d}} ≃ {j : Σ i : ι, Fin (cutoff i) // j.2.val = d} where
  toFun i := ⟨⟨i.val, ⟨d, Nat.lt_of_not_ge i.property⟩⟩, rfl⟩
  invFun j := ⟨j.val.1, by
    have h := j.val.2.isLt
    rw [j.property] at h
    exact not_le.mpr h⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨i, ⟨e, he⟩⟩, h⟩
    change e = d at h
    subst e
    rfl

private theorem partialEliminationBasis_layer (b : Basis ι K R) (cutoff : ι → ℕ)
    (J : Ideal (Polynomial R)) (d : ℕ)
    (h : (partialEliminationIdeal J (d + 1)).restrictScalars K =
      Submodule.span K (b '' {i | cutoff i ≤ d})) :
    let v := partialEliminationBasisVector b cutoff J
    let s : Set (Σ i : ι, Fin (cutoff i)) := {j | j.2.val = d}
    LinearIndepOn K v s ∧
      Disjoint ((polynomialPowerFiltration J d).restrictScalars K) (Submodule.span K (v '' s)) ∧
      (polynomialPowerFiltration J d).restrictScalars K ⊔ Submodule.span K (v '' s) =
        (polynomialPowerFiltration J (d + 1)).restrictScalars K := by
  let v := partialEliminationBasisVector b cutoff J
  let s : Set (Σ i : ι, Fin (cutoff i)) := {j | j.2.val = d}
  let P := (polynomialPowerFiltration J d).restrictScalars K
  let Q := (polynomialPowerFiltration J (d + 1)).restrictScalars K
  let T := P.comap Q.subtype
  let I := partialEliminationIdeal J (d + 1)
  let L := polynomialPowerFiltrationLower J d
  let e : (R ⧸ I.restrictScalars K) ≃ₗ[K] Q ⧸ T :=
    (Submodule.Quotient.restrictScalarsEquiv K I).trans
      (((partialEliminationQuotientEquiv J d).restrictScalars K).trans
        (Submodule.Quotient.restrictScalarsEquiv K L).symm)
  let b' := ((basisQuotientSpanComplement b (I.restrictScalars K) _ h).map e).reindex
    (eliminationLayerEquiv cutoff d)
  let w (j : s) : Q := monomialInPolynomialPowerFiltration J d (b j.val.1)
  have hw : T.mkQ ∘ w = b' := by
    funext j
    simp only [Function.comp_apply, b', Basis.reindex_apply, Basis.map_apply,
      basisQuotientSpanComplement_apply]
    change T.mkQ (w j) = e (Submodule.Quotient.mk (b j.val.1))
    simp only [e, LinearEquiv.trans_apply, Submodule.Quotient.restrictScalarsEquiv_mk,
      Submodule.mkQ_apply]
    rfl
  have hPQ : P ≤ Q := monotone_polynomialPowerFiltration J (Nat.le_succ d)
  have h := lift_quotient_layer hPQ w (hw ▸ b'.linearIndependent)
    (hw ▸ b'.span_eq)
  have hv : Q.subtype ∘ w = fun j : s ↦ v j := by
    funext j
    change Ideal.Quotient.mk J (monomial d (b j.val.1)) =
      Ideal.Quotient.mk J (monomial j.val.2.val (b j.val.1))
    rw [j.property]
  rw [hv, ← Set.image_eq_range] at h
  exact h

/-- At each stage the lifted basis vectors below the given degree are independent
and span the classes of the polynomials below that degree. -/
theorem partialEliminationBasis_filtration (b : Basis ι K R) (cutoff : ι → ℕ)
    (J : Ideal (Polynomial R))
    (h : ∀ d, (partialEliminationIdeal J (d + 1)).restrictScalars K =
      Submodule.span K (b '' {i | cutoff i ≤ d})) (d : ℕ) :
    let v := partialEliminationBasisVector b cutoff J
    let u : Set (Σ i : ι, Fin (cutoff i)) := {j | j.2.val < d}
    LinearIndepOn K v u ∧ Submodule.span K (v '' u) =
      (polynomialPowerFiltration J d).restrictScalars K := by
  induction d with
  | zero => simp
  | succ d ih =>
    let v := partialEliminationBasisVector b cutoff J
    let u : Set (Σ i : ι, Fin (cutoff i)) := {j | j.2.val < d}
    let s : Set (Σ i : ι, Fin (cutoff i)) := {j | j.2.val = d}
    obtain ⟨hu, huSp⟩ := ih
    obtain ⟨hs, hDisj, hSum⟩ := partialEliminationBasis_layer b cutoff J d (h d)
    have hSet : {j : Σ i : ι, Fin (cutoff i) | j.2.val < d + 1} = u ∪ s := by
      ext j
      change j.2.val < d + 1 ↔ j.2.val < d ∨ j.2.val = d
      omega
    change LinearIndepOn K v {j | j.2.val < d + 1} ∧
      Submodule.span K (v '' {j | j.2.val < d + 1}) = _
    rw [hSet, Set.image_union, Submodule.span_union, huSp]
    exact ⟨hu.union hs (huSp.symm ▸ hDisj), hSum⟩

/-- The surviving monomials from a common basis of the partial elimination
ideals are a basis of the whole quotient. -/
def partialEliminationBasis (b : Basis ι K R) (cutoff : ι → ℕ) (J : Ideal (Polynomial R))
    (h : ∀ d, (partialEliminationIdeal J (d + 1)).restrictScalars K =
      Submodule.span K (b '' {i | cutoff i ≤ d})) :
    Basis (Σ i : ι, Fin (cutoff i)) K (Polynomial R ⧸ J) := by
  classical
  let v := partialEliminationBasisVector b cutoff J
  refine Basis.mk (v := v) ?_ ?_
  · apply linearIndepOn_univ_iff.mp
    apply linearIndepOn_of_finite
    intro t _ ht
    let d := ht.toFinset.sup (fun j ↦ j.2.val) + 1
    refine (partialEliminationBasis_filtration b cutoff J h d).1.mono ?_
    intro j hj
    exact (Finset.le_sup (f := fun j ↦ j.2.val) (ht.mem_toFinset.mpr hj)).trans_lt
      (Nat.lt_succ_self _)
  · intro x _
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hp : p ∈ degreeLT R (p.natDegree + 1) := by
      rw [degreeLT_succ_eq_degreeLE, mem_degreeLE]
      exact degree_le_natDegree
    refine (Submodule.span_mono (Set.image_subset_range v {j | j.2.val < p.natDegree + 1})) ?_
    rw [(partialEliminationBasis_filtration b cutoff J h (p.natDegree + 1)).2]
    exact ⟨p, hp, rfl⟩

@[simp]
theorem partialEliminationBasis_apply (b : Basis ι K R) (cutoff : ι → ℕ)
    (J : Ideal (Polynomial R))
    (h : ∀ d, (partialEliminationIdeal J (d + 1)).restrictScalars K =
      Submodule.span K (b '' {i | cutoff i ≤ d})) (j : Σ i : ι, Fin (cutoff i)) :
    partialEliminationBasis b cutoff J h j = Ideal.Quotient.mk J (monomial j.2 (b j.1)) := by
  simp [partialEliminationBasis, partialEliminationBasisVector]

end QtSelection.Geometry.Polygraph
