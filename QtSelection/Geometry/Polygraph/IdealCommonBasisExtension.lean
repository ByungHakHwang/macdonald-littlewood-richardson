import QtSelection.Algebra.RadicalFiniteIntersection
import QtSelection.Geometry.Polygraph.LocalCommonBasisExtension
import Mathlib.RingTheory.Localization.Ideal

/-!
# Common ideal basis extension from radical open comparisons
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph

set_option quotPrecheck false
set_option hygiene false
local notation "liftDenominators" => Submonoid.map (algebraMap V A)
set_option hygiene true

variable {V A : Type*} [CommRing V] [CommRing A] [Algebra V A]

/-- If a localized ideal is radical, a scalar denominator carries any
element of its original radical back into the original ideal. -/
theorem exists_smul_mem_ideal_of_radical_localization (M : Submonoid V)
    (I : Ideal A) (a : A) (ha : a ∈ I.radical)
    (hRadical : (I.map (algebraMap A (Localization (liftDenominators M)))).IsRadical) :
    ∃ v ∈ M, v • a ∈ I := by
  let B := Localization (liftDenominators M)
  have he : algebraMap A B a ∈ I.map (algebraMap A B) := by
    apply hRadical
    exact (Ideal.map_radical_le (algebraMap A B))
      (Ideal.mem_map_of_mem (algebraMap A B) ha)
  obtain ⟨d, hd, hda⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff (liftDenominators M) B I a).mp he
  obtain ⟨v, hv, rfl⟩ := Submonoid.mem_map.mp hd
  exact ⟨v, hv, by simpa only [Algebra.smul_def] using hda⟩

variable {η β : Type*} [Finite η]

private def selectedIdealIntersection (I : η → Ideal A) (s : η → Set β) (b : β) : Ideal A :=
  ⨅ i : {i : η // b ∈ s i}, I i.val

private theorem mem_selectedIdealRadicalSup (J : Ideal A)
    (I : η → Ideal A) (s : η → Set β) (b : β) (a : A)
    (h : ∀ i, b ∈ s i → a ∈ (I i ⊔ J).radical) :
    a ∈ (selectedIdealIntersection I s b ⊔ J).radical := by
  unfold selectedIdealIntersection
  rw [QtSelection.Algebra.radical_iInf_sup_of_finite, Ideal.mem_iInf]
  exact fun i ↦ h i.val i.property

variable [IsDomain V] [UniqueFactorizationMonoid V] {α : Type*}
  (J : Ideal A) (I : η → Ideal A)
  (bJ : Module.Basis α V (J.restrictScalars V))
  (bQ : Module.Basis β V (A ⧸ J.restrictScalars V))
  (sJ : η → Set α) (sQ : η → Set β)

local notation "intersection" => selectedIdealIntersection I sQ

section Degree

variable (D : Submodule V A)

/-- The part of an ideal in the chosen homogeneous module. -/
def idealDegreePart (L : Ideal A) : Submodule V D :=
  (L.restrictScalars V).comap D.subtype

omit [IsDomain V] [UniqueFactorizationMonoid V] in
private theorem torsionFree_quotient_idealDegreePart (L : Ideal A)
    [Module.IsTorsionFree V (A ⧸ L.restrictScalars V)] :
    Module.IsTorsionFree V (D ⧸ idealDegreePart D L) := by
  let f := (L.restrictScalars V).mkQ.comp D.subtype
  have hf : f.ker = idealDegreePart D L := by
    ext x
    change (L.restrictScalars V).mkQ x.val = 0 ↔ x.val ∈ L
    exact Submodule.Quotient.mk_eq_zero (p := L.restrictScalars V)
  let e := f.quotKerEquivRange
  let g := (LinearMap.range f).subtype.comp e.toLinearMap
  rw [← hf]
  exact Function.Injective.moduleIsTorsionFree g
    ((LinearMap.range f).injective_subtype.comp e.injective) (map_smul g)

omit [IsDomain V] [UniqueFactorizationMonoid V] in
private theorem mem_degreeIdeal_sup_of_projection (π : A →ₗ[V] D)
    (hπ : ∀ a : D, π a.val = a) (L J : Ideal A)
    (hL : ∀ a ∈ L, π a ∈ idealDegreePart D L)
    (hJ : ∀ a ∈ J, π a ∈ idealDegreePart D J)
    (a : D) (ha : a.val ∈ L ⊔ J) :
    a ∈ idealDegreePart D L ⊔ idealDegreePart D J := by
  obtain ⟨x, hx, y, hy, he⟩ := Submodule.mem_sup.mp ha
  refine Submodule.mem_sup.mpr ⟨π x, hL x hx, π y, hJ y hy, ?_⟩
  rw [← map_add, he, hπ]

omit [IsDomain V] [UniqueFactorizationMonoid V] in
private theorem mem_radicalSup_of_degreeQuotient_mem (L J : Ideal A) (a : D)
    (h : (idealDegreePart D J).mkQ a ∈
      (idealDegreePart D (L ⊔ J).radical).map (idealDegreePart D J).mkQ) :
    a.val ∈ (L ⊔ J).radical := by
  obtain ⟨x, hx, he⟩ := Submodule.mem_map.mp h
  have hz : (idealDegreePart D J).mkQ (a - x) = 0 := by rw [map_sub, he, sub_self]
  have hd : a.val - x.val ∈ J := (Submodule.Quotient.mk_eq_zero (p := idealDegreePart D J)).mp hz
  have hJ : J ≤ (L ⊔ J).radical := le_sup_right.trans Ideal.le_radical
  have hAdd : a.val - x.val + x.val ∈ (L ⊔ J).radical :=
    ((L ⊔ J).radical).add_mem (hJ hd) hx
  simpa only [sub_add_cancel] using hAdd

local notation "degreeJ" => idealDegreePart D J

/-- The degreewise common-basis extension for a homogeneous component.
Local correction in the ambient ring projects to correction in the degree. -/
theorem exists_commonIdealDegreeBasis_of_radicalOpens
    (π : A →ₗ[V] D) (hπ : ∀ a : D, π a.val = a)
    (hπI : ∀ i a, a ∈ I i → π a ∈ idealDegreePart D (I i))
    (hπJ : ∀ a ∈ J, π a ∈ degreeJ)
    (B₁ : Module.Basis α V degreeJ) (B₂ : Module.Basis β V (D ⧸ degreeJ))
    (hJ : ∀ i, (idealDegreePart D (I i)).comap (degreeJ).subtype = Submodule.span V (B₁ '' sJ i))
    (hQ : ∀ i, (idealDegreePart D (I i ⊔ J).radical).map (degreeJ).mkQ =
      Submodule.span V (B₂ '' sQ i))
    (hTorsion : ∀ b, Module.IsTorsionFree V (A ⧸ (intersection b).restrictScalars V))
    (hRad0 : ∀ b, ∃ M : Submonoid V, (∀ v ∈ M, v ≠ 0) ∧
      ((intersection b ⊔ J).map
        (algebraMap A (Localization (liftDenominators M)))).IsRadical)
    (hRadPrime : ∀ b p, Prime p → ∃ M : Submonoid V, (∀ v ∈ M, ¬p ∣ v) ∧
      ((intersection b ⊔ J).map
        (algebraMap A (Localization (liftDenominators M)))).IsRadical) :
    ∃ B : Module.Basis (α ⊕ β) V D, ∀ i,
      idealDegreePart D (I i) = Submodule.span V (B '' (Sum.inl '' sJ i ∪ Sum.inr '' sQ i)) := by
  have hi (b : β) : idealDegreePart D (intersection b) =
      ⨅ i : {i : η // b ∈ sQ i}, idealDegreePart D (I i.val) := by
    ext x
    change x.val ∈ (⨅ i : {i : η // b ∈ sQ i}, I i.val) ↔
      x ∈ ⨅ i : {i : η // b ∈ sQ i}, idealDegreePart D (I i.val)
    simp only [Ideal.mem_iInf, Submodule.mem_iInf, idealDegreePart, Submodule.mem_comap,
      Submodule.restrictScalars_mem, Submodule.subtype_apply]
  have hMem (b : β) (a : D) (ha : (degreeJ).mkQ a = B₂ b) :
      a.val ∈ (intersection b ⊔ J).radical := by
    apply mem_selectedIdealRadicalSup J I sQ b a.val
    intro i hbi
    apply mem_radicalSup_of_degreeQuotient_mem D (I i) J a
    rw [hQ i, ha]
    exact Submodule.subset_span ⟨b, hbi, rfl⟩
  have hProject (b : β) (a : D) (h : a.val ∈ intersection b ⊔ J) :
      a ∈ (⨅ i : {i : η // b ∈ sQ i}, idealDegreePart D (I i.val)) ⊔ degreeJ := by
    rw [← hi b]
    apply mem_degreeIdeal_sup_of_projection D π hπ (intersection b) J ?_ hπJ a h
    intro z hz
    rw [hi b, Submodule.mem_iInf]
    exact fun i ↦ hπI i.val z (Ideal.mem_iInf.mp hz i)
  apply exists_commonBasis_of_localCorrections degreeJ B₁ B₂
    (fun i ↦ idealDegreePart D (I i)) sJ sQ hJ
  · intro i
    rw [← hQ i]
    exact Submodule.map_mono (show idealDegreePart D (I i) ≤ idealDegreePart D (I i ⊔ J).radical
      from fun _ h ↦ Ideal.le_radical ((le_sup_left : I i ≤ I i ⊔ J) h))
  · intro b
    change Module.IsTorsionFree V
      (D ⧸ ⨅ i : {i : η // b ∈ sQ i}, idealDegreePart D (I i.val))
    rw [← hi b]
    let : Module.IsTorsionFree V (A ⧸ (intersection b).restrictScalars V) := hTorsion b
    exact torsionFree_quotient_idealDegreePart D (intersection b)
  · intro b a ha
    obtain ⟨M, hM, hRad⟩ := hRad0 b
    obtain ⟨s, hs, he⟩ := exists_smul_mem_ideal_of_radical_localization M _ a.val (hMem b a ha) hRad
    exact ⟨s, hM s hs, hProject b (s • a) he⟩
  · intro b a ha p hp
    obtain ⟨M, hM, hRad⟩ := hRadPrime b p hp
    obtain ⟨s, hs, he⟩ := exists_smul_mem_ideal_of_radical_localization M _ a.val (hMem b a ha) hRad
    exact ⟨s, hM s hs, hProject b (s • a) he⟩

end Degree

end QtSelection.Geometry.Polygraph
