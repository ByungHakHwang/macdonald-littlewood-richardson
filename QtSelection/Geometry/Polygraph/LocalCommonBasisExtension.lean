import QtSelection.Geometry.Polygraph.CommonBasisExtension
import QtSelection.Geometry.Polygraph.CommonBasisCorrection
import QtSelection.Geometry.Polygraph.PartialEliminationQuotientBasis
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Common basis extensions from local lifting conditions
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph

variable {R M α β η : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
  [AddCommGroup M] [Module R M]

omit [IsDomain R] [UniqueFactorizationMonoid R] in
private theorem comap_iInf_eq_span_basis_intersection
    (J : Submodule R M) (b : Module.Basis α R J)
    (I : η → Submodule R M) (s : η → Set α)
    (h : ∀ i, (I i).comap J.subtype = Submodule.span R (b '' s i)) :
    (⨅ i, I i).comap J.subtype = Submodule.span R (b '' ⋂ i, s i) := by
  ext x
  rw [b.mem_span_image]
  change (x.val ∈ ⨅ i, I i) ↔ ↑(b.repr x).support ⊆ ⋂ i, s i
  rw [Submodule.mem_iInf]
  constructor
  · intro hx a ha
    apply Set.mem_iInter.mpr
    intro i
    have hi : x ∈ (I i).comap J.subtype := hx i
    rw [h i, b.mem_span_image] at hi
    exact hi ha
  · intro hx i
    have hi : x ∈ Submodule.span R (b '' s i) := (b.mem_span_image).mpr fun a ha ↦
      Set.mem_iInter.mp (hx ha) i
    rw [← h i] at hi
    exact hi

omit [IsDomain R] [UniqueFactorizationMonoid R] in
private theorem exists_independent_basis_image_of_kernelBasis
    (J I : Submodule R M) (b : Module.Basis α R J) (s : Set α)
    (h : I.comap J.subtype = Submodule.span R (b '' s)) :
    ∃ c : {i : α // i ∉ s} → M ⧸ I, LinearIndependent R c ∧
      J.map I.mkQ = Submodule.span R (Set.range c) := by
  let f := I.mkQ.comp J.subtype
  have hker : LinearMap.ker f = Submodule.span R (b '' s) := by
    rw [← h]
    ext x
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rfl
  have hr : LinearMap.range f = J.map I.mkQ := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  let B := (basisQuotientSpanComplement b (LinearMap.ker f) s hker).map f.quotKerEquivRange
  let c (j : {i : α // i ∉ s}) : M ⧸ I := (B j).val
  refine ⟨c, B.linearIndependent.map' (LinearMap.range f).subtype (Submodule.ker_subtype _), ?_⟩
  calc
    _ = (⊤ : Submodule R (LinearMap.range f)).map (LinearMap.range f).subtype := by
      rw [Submodule.map_top, Submodule.range_subtype, hr]
    _ = _ := by
      rw [← B.span_eq, Submodule.map_span, ← Set.range_comp]
      rfl

variable (J : Submodule R M) (bJ : Module.Basis α R J)
  (bQ : Module.Basis β R (M ⧸ J)) (I : η → Submodule R M)
  (sJ : η → Set α) (sQ : η → Set β)

private def selectedIntersection (b : β) : Submodule R M :=
  ⨅ i : {i : η // b ∈ sQ i}, I i.val

local notation "intersection" => selectedIntersection I sQ

/-- Each quotient basis vector has a lift belonging to all of its selected
submodules if their intersection admits local lifts off every prime divisor. -/
theorem exists_commonQuotientLifts_of_localCorrections
    (hJ : ∀ i, (I i).comap J.subtype = Submodule.span R (bJ '' sJ i))
    (hTorsion : ∀ b, Module.IsTorsionFree R (M ⧸ intersection b))
    (h0 : ∀ b q, J.mkQ q = bQ b →
      ∃ s : R, s ≠ 0 ∧ s • q ∈ intersection b ⊔ J)
    (hLoc : ∀ b q, J.mkQ q = bQ b →
      ∀ p : R, Prime p → ∃ s : R, ¬p ∣ s ∧ s • q ∈ intersection b ⊔ J) :
    ∀ b, ∃ v : M, J.mkQ v = bQ b ∧ ∀ i, b ∈ sQ i → v ∈ I i := by
  classical
  intro b
  obtain ⟨q, hq⟩ := J.mkQ_surjective (bQ b)
  let W := intersection b
  have hW : W.comap J.subtype =
      Submodule.span R (bJ '' ⋂ i : {i : η // b ∈ sQ i}, sJ i.val) :=
    comap_iInf_eq_span_basis_intersection J bJ _ _ fun i ↦ hJ i.val
  obtain ⟨c, hc, hC⟩ := exists_independent_basis_image_of_kernelBasis J W bJ _ hW
  let : Module.IsTorsionFree R (M ⧸ W) := hTorsion b
  obtain ⟨v, hv, hDiff⟩ := exists_correction_of_clearing_away_from_primes W J c hc hC
    q (h0 b q hq) (hLoc b q hq)
  refine ⟨v, ?_, ?_⟩
  · have hz : J.mkQ (q - v) = 0 := (Submodule.Quotient.mk_eq_zero (p := J)).mpr hDiff
    rw [map_sub, sub_eq_zero] at hz
    exact hz.symm.trans hq
  · intro i hi
    change v ∈ (⨅ j : {j : η // b ∈ sQ j}, I j.val) at hv
    rw [Submodule.mem_iInf] at hv
    exact hv ⟨i, hi⟩

/-- A common basis of the kernel and a compatible quotient basis lift together
when the selected intersections admit local lifts off every prime divisor.
The torsion-freeness and clearing hypotheses concern the actual intersection
of all submodules selected by a quotient coordinate. -/
theorem exists_commonBasis_of_localCorrections
    (hJ : ∀ i, (I i).comap J.subtype = Submodule.span R (bJ '' sJ i))
    (hQ : ∀ i, (I i).map J.mkQ ≤ Submodule.span R (bQ '' sQ i))
    (hTorsion : ∀ b, Module.IsTorsionFree R (M ⧸ intersection b))
    (h0 : ∀ b q, J.mkQ q = bQ b →
      ∃ s : R, s ≠ 0 ∧ s • q ∈ intersection b ⊔ J)
    (hLoc : ∀ b q, J.mkQ q = bQ b →
      ∀ p : R, Prime p → ∃ s : R, ¬p ∣ s ∧ s • q ∈ intersection b ⊔ J) :
    ∃ B : Module.Basis (α ⊕ β) R M, ∀ i,
      I i = Submodule.span R (B '' (Sum.inl '' sJ i ∪ Sum.inr '' sQ i)) := by
  have hex := exists_commonQuotientLifts_of_localCorrections J bJ bQ I sJ sQ hJ hTorsion h0 hLoc
  choose v hv hvI using hex
  refine ⟨extendQuotientBasis J bJ bQ v hv, ?_⟩
  exact fun i ↦ submodule_eq_span_extendedBasis J bJ bQ v hv (I i)
    (sJ i) (sQ i) (hJ i) (hQ i) (fun b hb ↦ hvI b i hb)

end QtSelection.Geometry.Polygraph
