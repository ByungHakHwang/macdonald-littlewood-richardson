import QtSelection.Geometry.Polygraph.CommonBasisInduction
import Mathlib.RingTheory.GradedAlgebra.Radical

/-!
# Lifting a middle prefix with its common homogeneous kernel basis

The earlier quotient is extended by projecting each simultaneous lift to
the prescribed horizontal degree in the original polygraph.
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph

open RankTwo (labelPrefix mem_labelPrefix prefixArrangementIdeal mem_prefixArrangementIdeal_iff)
open MvPolynomial
open scoped TensorProduct

attribute [local instance] MvPolynomial.weightedGradedAlgebra
attribute [local instance] Algebra.TensorProduct.rightAlgebra

universe u

section GradedIdeal

variable (K : Type*) [Field K] (ι κ : Type*)

local notation "A" => CoordinateRing K ι κ
local notation "P" => AmbientRing K ι κ
local notation "w" => ambientAxisWeight ι κ horizontalDegreeWeight
local notation "proj" => horizontalDegreeProjection K ι κ

/-- The radical of a horizontally homogeneous ideal is horizontally homogeneous. -/
private theorem horizontalDegreeProjection_mem_radical (L : Ideal A)
    (hL : ∀ d a, a ∈ L → proj d a ∈ L) (d : ℕ) (a : A) (ha : a ∈ L.radical) :
    proj d a ∈ L.radical := by
  let q : P →+* A := Ideal.Quotient.mk (relations K ι κ)
  have hg : (L.comap q).IsHomogeneous (weightedHomogeneousSubmodule K w) := by
    intro e p hp
    change q (((weightedDecomposition K w).decompose' p e :
      weightedHomogeneousSubmodule K w e) : P) ∈ L
    rw [weightedDecomposition.decompose'_apply]
    exact (coordinateRingHomogeneousComponent_mk K ι κ horizontalDegreeWeight e p) ▸ hL e _ hp
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hp : p ∈ (L.comap q).radical := by
    rw [← Ideal.comap_radical]
    exact ha
  have he := hg.radical d hp
  rw [← Ideal.comap_radical] at he
  change q (((weightedDecomposition K w).decompose' p d :
    weightedHomogeneousSubmodule K w d) : P) ∈ L.radical at he
  rw [weightedDecomposition.decompose'_apply] at he
  exact (coordinateRingHomogeneousComponent_mk K ι κ horizontalDegreeWeight d p).symm ▸ he

end GradedIdeal

section Middle

variable (K : Type u) [Field K] (n l : ℕ) (t : Fin (l + 1))

local notation "ι" => Fin (n + 1)
local notation "κ" => Fin (l + 1)
local notation "A" => CoordinateRing K ι κ
local notation "V" => VerticalRing K ι
local notation "H" => horizontalDegreeModule K ι κ
local notation "proj" => horizontalDegreeProjection K ι κ
local notation "I" => prefixArrangementIdeal K (n + 1) (l + 1)
local notation "Key" => Fin (n + 2) × Fin (n + 2) × Fin (l + 2)
local notation "I₀" => I 1 1 t.val
local notation "I₁" => I 1 1 (t.val + 1)
local notation "S" => Submodule.restrictScalars V (I₀ : Submodule A A)
local notation "T" => Submodule.restrictScalars V (I₁ : Submodule A A)
local notation "Q₀" => A ⧸ S
local notation "q₀" => Submodule.mkQ S
local notation "q₁" => Submodule.mkQ T
local notation "J" => Submodule.map q₀ T
private def middleEarlyArrangement (key : Key) : Ideal A :=
  (I key.1.val key.2.1.val key.2.2.val ⊔ I₀).radical
private def middleLaterArrangement (key : Key) : Ideal A :=
  (I key.1.val key.2.1.val key.2.2.val ⊔ I₁).radical
private def middleQuotientArrangement (key : Key) : Submodule V Q₀ :=
  Submodule.map q₀ (Submodule.restrictScalars V (middleEarlyArrangement K n l t key : Submodule A A))

local notation "F" => middleEarlyArrangement K n l t
local notation "F₁" => middleLaterArrangement K n l t
local notation "G" => middleQuotientArrangement K n l t

private theorem middlePrefix_le : I₀ ≤ I₁ := by
  intro a ha
  rw [mem_prefixArrangementIdeal_iff] at ha ⊢
  intro c
  have hDisj : Disjoint c.val.2 ((labelPrefix (l + 1) t.val).image c.val.1) := by
    apply c.property.2.1.mono_right
    apply Finset.image_mono
    intro d hd
    exact (mem_labelPrefix _ _).mpr (((mem_labelPrefix _ _).mp hd).trans (Nat.lt_succ_self _))
  exact ha ⟨c.val, c.property.1, hDisj, c.property.2.2⟩

private theorem middlePrefix_radicalSup_eq (key : Key) :
    ((F key) ⊔ I₁).radical = F₁ key := by
  have h := middlePrefix_le K n l t
  unfold middleEarlyArrangement middleLaterArrangement
  rw [Ideal.radical_sup, Ideal.radical_idem, ← Ideal.radical_sup, sup_assoc, sup_eq_right.mpr h]

private theorem middlePrefix_projection_mem (key : Key) {a : A} (d : ℕ) (ha : a ∈ F key) :
    proj d a ∈ F key := by
  apply horizontalDegreeProjection_mem_radical K ι κ _ _ d a ha
  intro e x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨proj e y, horizontalDegreeProjection_mem_arrangementIdeal K ι κ _ _ _ e hy,
    proj e z, horizontalDegreeProjection_mem_arrangementIdeal K ι κ _ _ _ e hz, rfl⟩

/-- The middle kernel has a basis with horizontal representatives in the
original polygraph and subsets spanning all the induced prefix cuts. -/
def HasHomogeneousMiddlePrefixKernelBasis : Prop :=
  ∃ (α : Type u) (B : Module.Basis α V J) (degree : α → ℕ),
    (∀ i, ∃ a : H (degree i), q₀ a.val = (B i).val) ∧
    ∀ key : Key, ∃ s : Set α, (G key).comap (J).subtype = Submodule.span V (B '' s)

private theorem quotientIdeal_restrictScalars_map (L : Ideal A) :
    (L.map (Ideal.Quotient.mk I₀)).restrictScalars V = (L.restrictScalars V).map q₀ := by
  ext a
  change a ∈ L.map (Ideal.Quotient.mk I₀) ↔ ∃ b ∈ L, Ideal.Quotient.mk I₀ b = a
  exact Ideal.mem_map_iff_of_surjective (Ideal.Quotient.mk I₀) Ideal.Quotient.mk_surjective

local notation "JI" => Submodule.restrictScalars V (Ideal.map (Ideal.Quotient.mk I₀) I₁)

/-- The kernel basis can be stated in the ideal quotients used by the
special-arrangement comparison. -/
theorem hasHomogeneousMiddlePrefixKernelBasis_of_idealMaps {α : Type u}
    (B : Module.Basis α V JI) (degree : α → ℕ)
    (hDegree : ∀ i, ∃ a : H (degree i), Ideal.Quotient.mk I₀ a.val = (B i).val)
    (hB : ∀ key : Key, ∃ s : Set α,
      ((Ideal.map (Ideal.Quotient.mk I₀)
          (I key.1.val key.2.1.val key.2.2.val ⊔ I₀).radical).restrictScalars V).comap (JI).subtype =
        Submodule.span V (B '' s)) :
    HasHomogeneousMiddlePrefixKernelBasis K n l t := by
  let e : JI ≃ₗ[V] J := LinearEquiv.ofEq _ _ (quotientIdeal_restrictScalars_map K n l t I₁)
  refine ⟨α, B.map e, degree, ?_, ?_⟩
  · intro i
    obtain ⟨a, ha⟩ := hDegree i
    refine ⟨a, ?_⟩
    rw [Module.Basis.map_apply]
    exact ha
  · intro key
    obtain ⟨s, hs⟩ := hB key
    have hs' : ((G key).comap (JI).subtype) = Submodule.span V (B '' s) := by
      change (((F key).restrictScalars V).map q₀).comap (JI).subtype = _
      rw [← quotientIdeal_restrictScalars_map K n l t]
      exact hs
    have he : ((G key).comap (JI).subtype).map e.toLinearMap = (G key).comap (J).subtype := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
    refine ⟨s, ?_⟩
    rw [← he, hs', Submodule.map_span, Set.image_image]
    congr 1

private theorem exists_middlePrefix_verticalRadical {η : Type*} [Finite η] (key : η → Key)
    (hn : 0 < n) (p : V) (hp : p = 0 ∨ Prime p) :
    ∃ M : Submonoid V, (∀ v ∈ M, ¬ p ∣ v) ∧
      (((⨅ i, F (key i)) ⊔ I₁).map
        (algebraMap A (Localization (Algebra.algebraMapSubmonoid A M)))).IsRadical := by
  let r₀ : ι := ⟨1, by omega⟩
  obtain ⟨a, b, hab, hM⟩ := exists_oneCollision_verticalOpen_not_dvd K ι
    ⟨0, r₀, Nat.zero_lt_one⟩ hp
  let M := Submonoid.powers (verticalOpenDenominator K ι (some (a, b)))
  let D := orderedVerticalSubmonoid K ι M
  let B := Localization D
  let U := B ⊗[OrderedRing K ι] A
  let : CommRing U := Algebra.TensorProduct.instCommRing
  let L := (⨅ i, F (key i)) ⊔ I₁
  let L' := L.map (familyTensorInclude K ι κ B)
  let P := Localization (Algebra.algebraMapSubmonoid A M)
  refine ⟨M, hM, ?_⟩
  have hRad : L'.IsRadical := by
    exact oneCollision_radical_iInf_sup_of_nested K ι κ a b hab B D
      (splitOriginalPair_verticalGroupsSeparated_onOpen K a b hab B)
      (fun i ↦ (key i).1.val) (fun i ↦ labelPrefix (n + 1) (key i).2.1.val)
      (fun i ↦ labelPrefix (l + 1) (key i).2.2.val)
      (fun _ ↦ isLowerSet_labelPrefix _ _) (fun _ ↦ isLowerSet_labelPrefix _ _)
      1 1 (labelPrefix (n + 1) 1) (labelPrefix (n + 1) 1)
      (labelPrefix (l + 1) t.val) (labelPrefix (l + 1) (t.val + 1))
      (isLowerSet_labelPrefix _ _) (isLowerSet_labelPrefix _ _) (isLowerSet_labelPrefix _ _) (isLowerSet_labelPrefix _ _)
      (middlePrefix_le K n l t)
  let e : U ≃+* P := (orderedVerticalLocalizationEquiv K ι κ B M).toRingEquiv
  have hMap : L'.map (e : U →+* P) = L.map (algebraMap A P) :=
    orderedVerticalLocalizationEquiv_map_ideal K ι κ B M L
  have he := (Ideal.comap_symm («I» := L') e).trans hMap
  exact (congrArg Ideal.IsRadical he).mp (hRad.comap (e.symm : P →+* U))

private theorem middlePrefix_quotient_isTorsionFree {η : Type*} (key : η → Key) :
    Module.IsTorsionFree V (A ⧸ ((⨅ i, F (key i)) : Ideal A).restrictScalars V) := by
  let F' (i : η) := commonArrangementIdeal (key i).1.val 1
    (labelPrefix (n + 1) (key i).2.1.val) (labelPrefix (n + 1) 1)
    (labelPrefix (l + 1) (key i).2.2.val) (labelPrefix (l + 1) t.val) K
  have hF' (i : η) : F (key i) = F' i :=
    radical_sup_arrangementIdeal_eq_commonArrangementIdeal _ _ _ _ _ _
      (by
        intro a b hab hb
        exact (mem_labelPrefix _ _).mpr (lt_of_le_of_lt hab ((mem_labelPrefix _ _).mp hb)))
      (by
        intro a b hab hb
        exact (mem_labelPrefix _ _).mpr (lt_of_le_of_lt hab ((mem_labelPrefix _ _).mp hb)))
  rw [show (⨅ i, F (key i)) = ⨅ i, F' i from congrArg iInf (funext hF')]
  have he : ((⨅ i, F' i) : Ideal A).restrictScalars V =
      ⨅ i, (F' i).restrictScalars V := by
    ext a
    simp only [Ideal.mem_iInf, Submodule.mem_iInf, Submodule.restrictScalars_mem]
  rw [he]
  exact iInf_commonArrangementIdeal_moduleQuotient_isTorsionFree K ι κ
    (fun i ↦ (key i).1.val) (fun _ ↦ 1)
    (fun i ↦ labelPrefix (n + 1) (key i).2.1.val) (fun _ ↦ labelPrefix (n + 1) 1)
    (fun i ↦ labelPrefix (l + 1) (key i).2.2.val) (fun _ ↦ labelPrefix (l + 1) t.val)

set_option maxHeartbeats 950000 in
/-- Once the kernel has its homogeneous common basis, local radicality gives
the full middle lift with simultaneous homogeneous representatives. -/
theorem hasHomogeneousPrefixQuotientBasis_of_middleKernel (hn : 0 < n)
    (hKernel : HasHomogeneousMiddlePrefixKernelBasis K n l t)
    (hLater : HasHomogeneousPrefixQuotientBasis K n (l + 1) I₁) :
    HasHomogeneousPrefixQuotientBasis K n (l + 1) I₀ := by
  classical
  obtain ⟨α, B, dJ, hJDegree, hJ⟩ := hKernel
  obtain ⟨β, C, dQ, hQDegree, hQ⟩ := hLater
  choose sJ hsJ using hJ
  choose sQ hsQ using hQ
  have hSpanQ (i : Key) : ((F₁ i).restrictScalars V).map q₁ = Submodule.span V (C '' sQ i) :=
    hsQ i
  have hNested : S ≤ T := fun _ h ↦ middlePrefix_le K n l t h
  let e := Submodule.quotientQuotientEquivQuotient S T hNested
  let BQ := C.map e.symm
  have he (a : A) : e ((J).mkQ (q₀ a)) = q₁ a := rfl
  have he' (a : A) : e.symm (q₁ a) = (J).mkQ (q₀ a) := e.symm_apply_eq.mpr (he a).symm
  have hBq (b : β) : BQ b = e.symm (C b) := Module.Basis.map_apply C e.symm b
  let selected (b : β) := {i : Key // b ∈ sQ i}
  let L (b : β) : Ideal A := ⨅ i : selected b, F i.val
  have hSub (i : Key) : S ≤ (F i).restrictScalars V := by
    intro a ha
    exact Ideal.le_radical ((le_sup_right : I₀ ≤ _) ha)
  have hSub' (i : Key) : T ≤ (F₁ i).restrictScalars V := by
    intro a ha
    exact Ideal.le_radical ((le_sup_right : I₁ ≤ _) ha)
  have hL (b : β) : S ≤ (L b).restrictScalars V := by
    intro a ha
    exact Ideal.mem_iInf.mpr (fun i : selected b ↦ hSub i.val ha)
  have hMap (b : β) : ((L b).restrictScalars V).map q₀ = ⨅ i : selected b, G i.val := by
    have hr : (L b).restrictScalars V = ⨅ i : selected b, (F i.val).restrictScalars V := by
      ext x
      change x ∈ ⨅ i : selected b, F i.val ↔ _
      simp only [Ideal.mem_iInf, Submodule.mem_iInf, Submodule.restrictScalars_mem]
    rw [hr]
    apply Submodule.map_iInf_of_ker_le (Submodule.mkQ_surjective S)
    simpa only [Submodule.ker_mkQ, ← hr] using hL b
  have hTorsion (b : β) : Module.IsTorsionFree V (Q₀ ⧸ ⨅ i : selected b, G i.val) := by
    rw [← hMap]
    let E := Submodule.quotientQuotientEquivQuotient S ((L b).restrictScalars V) (hL b)
    let : Module.IsTorsionFree V (A ⧸ (L b).restrictScalars V) :=
      middlePrefix_quotient_isTorsionFree K n l t (fun i : selected b ↦ i.val)
    exact Function.Injective.moduleIsTorsionFree E.toLinearMap E.injective (map_smul E)
  have hClear (b : β) (x : Q₀) (hx : (J).mkQ x = BQ b) (p : V) (hp : p = 0 ∨ Prime p) :
      ∃ v : V, ¬ p ∣ v ∧ v • x ∈ (⨅ i : selected b, G i.val) ⊔ J := by
    obtain ⟨a, rfl⟩ := (S).mkQ_surjective x
    have ha : q₁ a = C b := by
      rw [← he a, hx, hBq, e.apply_symm_apply]
    have haL : a ∈ (L b ⊔ I₁).radical := by
      change a ∈ ((⨅ i : selected b, F i.val) ⊔ I₁).radical
      rw [QtSelection.Algebra.radical_iInf_sup_of_finite, Ideal.mem_iInf]
      intro i
      rw [middlePrefix_radicalSup_eq K n l t]
      have hA : a ∈ (((F₁ i.val).restrictScalars V).map q₁).comap q₁ := by
        change q₁ a ∈ ((F₁ i.val).restrictScalars V).map q₁
        rw [hSpanQ, ha]
        exact Submodule.subset_span ⟨b, i.property, rfl⟩
      rw [Submodule.comap_map_mkQ, sup_eq_right.mpr (hSub' i.val)] at hA
      exact hA
    obtain ⟨M, hM, hRad⟩ := exists_middlePrefix_verticalRadical K n l t
      (fun i : selected b ↦ i.val) hn p hp
    obtain ⟨v, hv, hvA⟩ := exists_smul_mem_ideal_of_radical_localization M (L b ⊔ I₁) a haL hRad
    refine ⟨v, hM v hv, ?_⟩
    rw [← map_smul, ← hMap b, ← Submodule.map_sup]
    obtain ⟨y, hy, z, hz, he⟩ := Submodule.mem_sup.mp hvA
    exact ⟨v • a, Submodule.mem_sup.mpr ⟨y, hy, z, hz, he⟩, rfl⟩
  have hLifts := exists_commonQuotientLifts_of_localCorrections J B BQ G sJ sQ hsJ hTorsion
    (fun b x hx ↦ by
      obtain ⟨v, hv, hm⟩ := hClear b x hx 0 (Or.inl rfl)
      exact ⟨v, fun hz ↦ hv (zero_dvd_iff.mpr hz), hm⟩)
    (fun b x hx p hp ↦ hClear b x hx p (Or.inr hp))
  choose v hv hvG using hLifts
  choose a ha using fun b ↦ (S).mkQ_surjective (v b)
  choose u hu using hQDegree
  let v' (b : β) := q₀ (proj (dQ b) (a b))
  have hv' (b : β) : (J).mkQ (v' b) = BQ b := by
    have hqa : q₁ (a b) = C b := by
      rw [← he (a b), ha, hv, hBq, e.apply_symm_apply]
    have hdiff : a b - (u b).val ∈ I₁ :=
      (Submodule.Quotient.eq T).mp (hqa.trans (hu b).symm)
    have hπ : proj (dQ b) (a b - (u b).val) ∈ I₁ :=
      horizontalDegreeProjection_mem_arrangementIdeal K ι κ _ _ _ (dQ b) hdiff
    rw [map_sub, (mem_horizontalDegreeModule K ι κ (dQ b) (u b).val).mp (u b).property] at hπ
    have hqπ : q₁ (proj (dQ b) (a b)) = C b :=
      ((Submodule.Quotient.eq T).mpr hπ).trans (hu b)
    change (J).mkQ (q₀ (proj (dQ b) (a b))) = BQ b
    rw [← he', hqπ, hBq]
  have hv'G (i : Key) (b : β) (hb : b ∈ sQ i) : v' b ∈ G i := by
    have hA : a b ∈ ((F i).restrictScalars V) := by
      have hAG : a b ∈ (G i).comap q₀ := by
        change q₀ (a b) ∈ G i
        rw [ha]
        exact hvG b i hb
      change a b ∈ (((F i).restrictScalars V).map q₀).comap q₀ at hAG
      rw [Submodule.comap_map_mkQ, sup_eq_right.mpr (hSub i)] at hAG
      exact hAG
    exact ⟨_, middlePrefix_projection_mem K n l t i (dQ b) hA, rfl⟩
  have hQMap (i : Key) : (G i).map (J).mkQ ≤ Submodule.span V (BQ '' sQ i) := by
    have hSpan : (Submodule.span V (C '' sQ i)).map e.symm.toLinearMap =
        Submodule.span V (BQ '' sQ i) := by
      rw [Submodule.map_span, Set.image_image]
      congr 1
    rw [← hSpan, ← hSpanQ]
    rintro _ ⟨x, ⟨z, hz, rfl⟩, rfl⟩
    have hz' : z ∈ F₁ i := by
      rw [← middlePrefix_radicalSup_eq K n l t i]
      exact Ideal.le_radical ((le_sup_left : F i ≤ _) hz)
    exact ⟨q₁ z, ⟨z, hz', rfl⟩, he' z⟩
  let B' := extendQuotientBasis J B BQ v' hv'
  refine ⟨α ⊕ β, B', Sum.elim dJ dQ, ?_, ?_⟩
  · rintro (i | i)
    · rw [extendQuotientBasis_inl]
      exact hJDegree i
    · rw [extendQuotientBasis_inr]
      exact ⟨⟨proj (dQ i) (a i), horizontalDegreeProjection_mem K ι κ (dQ i) (a i)⟩, rfl⟩
  · intro i
    refine ⟨Sum.inl '' sJ i ∪ Sum.inr '' sQ i, ?_⟩
    exact submodule_eq_span_extendedBasis J B BQ v' hv' (G i)
      (sJ i) (sQ i) (hsJ i) (hQMap i) (fun b hb ↦ hv'G i b hb)

end Middle

/-- The polygraph induction reduces to the homogeneous common bases for
the middle kernels. -/
theorem hasHomogeneousPrefixBasis_of_middleKernelBases
    (K : Type u) [Field K]
    (hKernel : ∀ (n l : ℕ) (t : Fin (l + 1)), 0 < n →
      HasHomogeneousPrefixBasis K n l →
      HasHomogeneousPrefixQuotientBasis K n (l + 1)
        (prefixArrangementIdeal K (n + 1) (l + 1) 1 1 (t.val + 1)) →
      HasHomogeneousMiddlePrefixKernelBasis K n l t) :
    ∀ n l : ℕ, HasHomogeneousPrefixBasis K n l := by
  apply hasHomogeneousPrefixBasis_of_middleLift K
  intro n l t hn ht hSmall hLater
  let t' : Fin (l + 1) := ⟨t, Nat.lt_succ_of_le ht⟩
  exact hasHomogeneousPrefixQuotientBasis_of_middleKernel K n l t' hn
    (hKernel n l t' hn hSmall hLater) hLater

end QtSelection.Geometry.Polygraph
