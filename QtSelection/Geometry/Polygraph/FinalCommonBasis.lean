import QtSelection.Algebra.SemilinearBasis
import QtSelection.Geometry.Polygraph.ArrangementTorsionFree
import QtSelection.Geometry.Polygraph.HorizontalDegreeBasis
import QtSelection.Geometry.Polygraph.HorizontalDegreeRelabel
import QtSelection.Geometry.Polygraph.IdealCommonBasisExtension

/-!
# The last common-basis step for the actual polygraph
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph

open RankTwo (labelPrefix prefixArrangementIdeal)

universe u

variable (K : Type u) [Field K] (n l : ℕ)

local notation "ι" => Fin (n + 1)
local notation "κ" => Fin l
local notation "A" => CoordinateRing K ι κ
local notation "V" => VerticalRing K ι
local notation "H" => horizontalDegreeModule K ι κ
local notation "I" => prefixArrangementIdeal K (n + 1) l
local notation "J" => (Ideal.span {originalHorizontalCoordinate K ι κ 0} : Ideal A)
local notation "P" => principalArrangementDegree K ι κ 0
local notation "Key" => Fin (n + 2) × Fin (n + 2) × Fin (l + 1)

private def arranged (i : Key) : Ideal A := I i.1.val i.2.1.val i.2.2.val

/-- The degree part of the polynomial cut viewed as an intersection in the
ambient ring or as a submodule of that degree gives the same module. -/
def principalDegreeEquiv (d : ℕ) : P d ≃ₗ[V] idealDegreePart (H d) J where
  toFun a := ⟨⟨a.val, a.property.2⟩, a.property.1⟩
  invFun a := ⟨a.val.val, a.property, a.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A basis of a given degree compatible with every prefix, as used in the
induction on horizontal degree. -/
def HasPrefixDegreeBasis (d : ℕ) : Prop :=
  ∃ (α : Type u) (B : Module.Basis α V (H d)),
    ∀ i : Key, ∃ s : Set α, idealDegreePart (H d) (arranged K n l i) = Submodule.span V (B '' s)

private theorem exists_lastCutBasis_zero :
    ∃ (α : Type u) (B : Module.Basis α V (idealDegreePart (H 0) J)),
      ∀ i : Key, ∃ s : Set α,
        (idealDegreePart (H 0) (arranged K n l i)).comap (idealDegreePart (H 0) J).subtype =
          Submodule.span V (B '' s) := by
  let : Subsingleton (P 0) := by
    rw [principalArrangementDegree_zero]
    infer_instance
  let : Subsingleton (idealDegreePart (H 0) J) :=
    (principalDegreeEquiv K n l 0).symm.injective.subsingleton
  refine ⟨PEmpty, Module.Basis.empty _, fun i ↦ ⟨∅, ?_⟩⟩
  exact Subsingleton.elim _ _

private theorem exists_lastCutBasis_succ (d : ℕ) (h : HasPrefixDegreeBasis K n l d) :
    ∃ (α : Type u) (B : Module.Basis α V (idealDegreePart (H (d + 1)) J)),
      ∀ i : Key, ∃ s : Set α,
        (idealDegreePart (H (d + 1)) (arranged K n l i)).comap (idealDegreePart (H (d + 1)) J).subtype =
          Submodule.span V (B '' s) := by
  obtain ⟨α, B, hB⟩ := h
  let e := finRotate (n + 1)
  let eV := verticalRelabelEquiv K e
  let : RingHomInvPair eV.toRingHom eV.symm.toRingHom := RingHomInvPair.of_ringEquiv eV
  let : RingHomInvPair eV.symm.toRingHom eV.toRingHom := RingHomInvPair.of_ringEquiv eV.symm
  let : RingHomSurjective eV.toRingHom := ⟨eV.surjective⟩
  let f := horizontalDegreeRelabel K κ e d
  let B' := QtSelection.Algebra.transportBasis eV f B
  let g := (mulOriginalHorizontalDegreeEquiv K ι κ 0 d).trans (principalDegreeEquiv K n l (d + 1))
  refine ⟨α, B'.map g, ?_⟩
  rintro ⟨m, r, k⟩
  have hr : r.val ≤ n + 1 := by have := r.isLt; omega
  obtain ⟨s, hs⟩ := hB (m, ⟨r.val - 1, by omega⟩, k)
  change idealDegreePart (H d) (I m (r - 1) k) = _ at hs
  have h₁ : idealDegreePart (H d) (Ideal.map (originalRelabelEquiv K κ e).toRingHom (I m (r - 1) k)) =
      Submodule.span V (B' '' s) := by
    calc
      _ = (idealDegreePart (H d) (I m (r - 1) k)).map f.toLinearMap :=
        (map_idealDegreePart_horizontalDegreeRelabel K κ e d (I m (r - 1) k)).symm
      _ = _ := by rw [hs]; exact QtSelection.Algebra.map_span_eq_span_transportBasis eV f B s
  let T := (idealDegreePart (H (d + 1)) (I m r k)).comap (idealDegreePart (H (d + 1)) J).subtype
  have h₂ : T.comap g.toLinearMap = Submodule.span V (B' '' s) := by
    rw [← h₁]
    exact prefixArrangementIdeal_comap_mulOriginalHorizontalDegreeEquiv K n l m r k d hr
  refine ⟨s, ?_⟩
  have h₃ := congrArg (Submodule.map g.toLinearMap) h₂
  rw [Submodule.map_comap_eq_of_surjective g.surjective, Submodule.map_span, Set.image_image] at h₃
  have hmap : (fun i ↦ g (B' i)) = ⇑(B'.map g) := by
    funext i
    exact (Module.Basis.map_apply B' g i).symm
  change T = _ at h₃
  rw [← hmap]
  exact h₃

variable {β : Type u}

/-- If the actual last quotient has its compatible degree basis, the
unlocalized polygraph does too. The radical hypotheses are exactly the local
comparisons for the selected collections in Haiman's §4.10.3–4.10.5. -/
theorem hasPrefixDegreeBasis_of_lastCutQuotient (d : ℕ)
    (hPrevious : ∀ e < d, HasPrefixDegreeBasis K n l e)
    (B₂ : Module.Basis β V ((H d) ⧸ idealDegreePart (H d) J))
    (sQ : Key → Set β)
    (hQ : ∀ i, (idealDegreePart (H d) (arranged K n l i ⊔ J).radical).map
        (idealDegreePart (H d) J).mkQ = Submodule.span V (B₂ '' sQ i))
    (hRad : ∀ (b : β) (p : V), (p = 0 ∨ Prime p) →
      ∃ M : Submonoid V, (∀ v ∈ M, ¬p ∣ v) ∧
        (((⨅ i : {i // b ∈ sQ i}, arranged K n l i.val) ⊔ J).map
            (algebraMap A (Localization (M.map (algebraMap V A))))).IsRadical) :
    HasPrefixDegreeBasis K n l d := by
  classical
  let F := arranged K n l
  have h₁ : ∃ (α : Type u) (B : Module.Basis α V (idealDegreePart (H d) J)),
      ∀ i : Key, ∃ s : Set α,
        (idealDegreePart (H d) (F i)).comap (idealDegreePart (H d) J).subtype =
          Submodule.span V (B '' s) := by
    cases d with
    | zero => exact exists_lastCutBasis_zero K n l
    | succ d => exact exists_lastCutBasis_succ K n l d (hPrevious d (Nat.lt_succ_self d))
  obtain ⟨α, B₁, hB₁⟩ := h₁
  choose sJ hJ using hB₁
  let π := (horizontalDegreeProjection K ι κ d).codRestrict (H d)
    (horizontalDegreeProjection_mem K ι κ d)
  have hπ (a : H d) : π a.val = a :=
    Subtype.ext ((mem_horizontalDegreeModule K ι κ d a.val).mp a.property)
  have hπI (i : Key) (a : A) (ha : a ∈ F i) : π a ∈ idealDegreePart (H d) (F i) :=
    horizontalDegreeProjection_mem_arrangementIdeal K ι κ _ _ _ d ha
  have hπJ (a : A) (ha : a ∈ J) : π a ∈ idealDegreePart (H d) J :=
    horizontalDegreeProjection_mem_principalArrangement K ι κ 0 d a ha
  have hT (b : β) : Module.IsTorsionFree V (A ⧸ (⨅ i : {i // b ∈ sQ i}, F i.val).restrictScalars V) := by
    have he : (⨅ i : {i // b ∈ sQ i}, F i.val).restrictScalars V =
        ⨅ i : {i // b ∈ sQ i}, (F i.val).restrictScalars V := by
      ext a
      simp only [Ideal.mem_iInf, Submodule.mem_iInf, Submodule.restrictScalars_mem]
    rw [he]
    exact iInf_arrangementIdeal_moduleQuotient_isTorsionFree K ι κ
      (fun i : {i // b ∈ sQ i} ↦ i.val.1.val) (fun i ↦ labelPrefix (n + 1) i.val.2.1.val)
      (fun i ↦ labelPrefix l i.val.2.2)
  obtain ⟨B, hB⟩ := exists_commonIdealDegreeBasis_of_radicalOpens J F sJ sQ (H d)
    π hπ hπI hπJ B₁ B₂ hJ hQ hT
    (fun b ↦ by
      obtain ⟨M, hM, h⟩ := hRad b 0 (Or.inl rfl)
      exact ⟨M, fun v hv hz ↦ hM v hv (zero_dvd_iff.mpr hz), h⟩)
    (fun b p hp ↦ hRad b p (Or.inr hp))
  exact ⟨α ⊕ β, B, fun i ↦ ⟨_, hB i⟩⟩

end QtSelection.Geometry.Polygraph
