import QtSelection.Geometry.Polygraph.FinalCommonBasis
import QtSelection.Geometry.Polygraph.OneCollisionPrefixRadicals
import QtSelection.Geometry.Polygraph.OneCollisionVerticalOpen

/-!
# The final lift to a homogeneous common basis

The local radicality of all selected prefix intersections supplies the local
corrections in each degree. Collecting the degree bases then gives the last
basis lift of Haiman's Lemma 4.10.5.
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph

open RankTwo (labelPrefix prefixArrangementIdeal mem_labelPrefix)
open scoped TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra

universe u

private theorem isRadical_map_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (L : Ideal R) (hL : L.IsRadical) : (L.map e.toRingHom).IsRadical := by
  change (L.map (e : R →+* S)).IsRadical
  rw [Ideal.map_comap_of_equiv e]
  exact hL.comap _

private theorem isRadical_map_verticalLocalization {K ι κ S : Type*}
    [CommRing K] [CommRing S] [Algebra (OrderedRing K ι) S]
    (M : Submonoid (VerticalRing K ι)) [IsLocalization (orderedVerticalSubmonoid K ι M) S]
    (L : Ideal (CoordinateRing K ι κ))
    (hL : (L.map (familyTensorInclude K ι κ S)).IsRadical) :
    (L.map (algebraMap _ (Localization (Algebra.algebraMapSubmonoid (CoordinateRing K ι κ) M)))).IsRadical := by
  have hr := isRadical_map_ringEquiv
    (S := Localization (Algebra.algebraMapSubmonoid (CoordinateRing K ι κ) M))
    (orderedVerticalLocalizationEquiv K ι κ S M).toRingEquiv
    (L.map (familyTensorInclude K ι κ S)) hL
  have he := orderedVerticalLocalizationEquiv_map_ideal K ι κ S M L
  exact (congrArg Ideal.IsRadical he).mp hr

section Final

variable (K : Type u) [Field K] (n l : ℕ)

local notation "ι" => Fin (n + 1)
local notation "κ" => Fin l
local notation "A" => CoordinateRing K ι κ
local notation "V" => VerticalRing K ι
local notation "H" => horizontalDegreeModule K ι κ
local notation "I" => prefixArrangementIdeal K (n + 1) l
local notation "J" => (Ideal.span {originalHorizontalCoordinate K ι κ 0} : Ideal A)
local notation "Key" => Fin (n + 2) × Fin (n + 2) × Fin (l + 1)

theorem isLowerSet_labelPrefix (m k : ℕ) : IsLowerSet (labelPrefix m k : Set (Fin m)) := by
  intro i j hji hi
  rw [Finset.mem_coe, mem_labelPrefix] at hi ⊢
  exact lt_of_le_of_lt hji hi

private theorem lastCut_eq_prefixArrangement :
    J = I 1 1 0 := by
  have hOne : labelPrefix (n + 1) 1 = {0} := by
    ext i
    rw [mem_labelPrefix, Finset.mem_singleton]
    exact ⟨fun hi ↦ Fin.ext (Nat.lt_one_iff.mp hi), fun hi ↦ hi ▸ Nat.zero_lt_one⟩
  have hZero : labelPrefix l 0 = ∅ := by
    ext i
    simp
  rw [show I 1 1 0 = arrangementIdeal K ι κ 1 (labelPrefix (n + 1) 1) (labelPrefix l 0) from rfl,
    hOne, hZero, arrangementIdeal_singleton_noAdded]

private theorem exists_lastCut_localRadical {η : Type*} [Finite η]
    (hn : 0 < n) (key : η → Key) (p : V) (hp : p = 0 ∨ Prime p) :
    ∃ M : Submonoid V, (∀ v ∈ M, ¬ p ∣ v) ∧
      (((⨅ i : η, I (key i).1.val (key i).2.1.val (key i).2.2.val) ⊔ J).map
        (algebraMap A (Localization (M.map (algebraMap V A))))).IsRadical := by
  let r₀ : ι := ⟨1, by omega⟩
  have hPair : ∃ a b : ι, a < b := ⟨0, r₀, Nat.zero_lt_one⟩
  obtain ⟨a, b, hab, hM⟩ := exists_oneCollision_verticalOpen_not_dvd K ι hPair hp
  let M := Submonoid.powers (verticalOpenDenominator K ι (some (a, b)))
  let D := orderedVerticalSubmonoid K ι M
  let S := Localization D
  let : CommRing (S ⊗[OrderedRing K ι] A) := Algebra.TensorProduct.instCommRing
  refine ⟨M, hM, ?_⟩
  let L := (⨅ i : η, I (key i).1.val (key i).2.1.val (key i).2.2.val) ⊔ J
  have hRad : (L.map (familyTensorInclude K ι κ S)).IsRadical := by
    change (((⨅ i : η, I (key i).1.val (key i).2.1.val (key i).2.2.val) ⊔ J).map _).IsRadical
    rw [lastCut_eq_prefixArrangement K n l]
    exact oneCollision_arrangementIdeal_iInf_sup_isRadical K ι κ a b hab S D
      (splitOriginalPair_verticalGroupsSeparated_onOpen K a b hab S)
      (fun i ↦ (key i).1.val) (fun i ↦ labelPrefix (n + 1) (key i).2.1.val)
      (fun i ↦ labelPrefix l (key i).2.2.val)
      (fun _ ↦ isLowerSet_labelPrefix _ _) (fun _ ↦ isLowerSet_labelPrefix _ _)
      1 (labelPrefix (n + 1) 1) (labelPrefix l 0)
      (isLowerSet_labelPrefix _ _) (isLowerSet_labelPrefix _ _)
  exact isRadical_map_verticalLocalization M L hRad

/-- A homogeneous vertical basis of the actual polygraph, compatible with the
ideals for all bounded original and additional prefixes. -/
def HasHomogeneousPrefixBasis : Prop :=
  ∃ (α : Type u) (B : Module.Basis α V A) (degree : α → ℕ),
    (∀ i, B i ∈ H (degree i)) ∧
    ∀ key : Key, ∃ s : Set α,
      (I key.1.val key.2.1.val key.2.2.val).restrictScalars V = Submodule.span V (B '' s)

/-- The degree bases of the last quotient give a single homogeneous common
basis of the entire polygraph. The required local radicality follows from
the geometry on the one-collision opens. -/
theorem exists_finalHomogeneousPrefixBasis_of_degreeBases (hn : 0 < n)
    (hQ : ∀ d, ∃ (β : Type u) (B₂ : Module.Basis β V ((H d) ⧸ idealDegreePart (H d) J)),
      ∀ key : Key, ∃ s : Set β,
        (idealDegreePart (H d) (I key.1.val key.2.1.val key.2.2.val ⊔ J).radical).map
          (idealDegreePart (H d) J).mkQ = Submodule.span V (B₂ '' s)) :
    HasHomogeneousPrefixBasis K n l := by
  classical
  have hDegrees (d : ℕ) : HasPrefixDegreeBasis K n l d := by
    induction d using Nat.strong_induction_on with
    | h d hPrev =>
      obtain ⟨β, B₂, hB₂⟩ := hQ d
      choose s hs using hB₂
      exact hasPrefixDegreeBasis_of_lastCutQuotient K n l d hPrev B₂ s hs fun b p hp ↦
        exists_lastCut_localRadical K n l hn (fun i : {i : Key // b ∈ s i} ↦ i.val) p hp
  choose α B hB using hDegrees
  refine ⟨Σ d, α d, collectHorizontalBases K ι κ B, Sigma.fst, ?_, ?_⟩
  · rintro ⟨d, i⟩
    rw [collectHorizontalBases_apply]
    exact (B d i).property
  · intro key
    choose s hs using fun d ↦ hB d key
    refine ⟨{p : Σ d, α d | p.2 ∈ s p.1}, ?_⟩
    exact ideal_restrictScalars_eq_span_collectHorizontalBases K ι κ B _ s
      (fun d _ ↦ horizontalDegreeProjection_mem_arrangementIdeal K ι κ _ _ _ d) hs

end Final

end QtSelection.Geometry.Polygraph
