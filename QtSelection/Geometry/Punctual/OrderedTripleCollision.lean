import QtSelection.Geometry.Punctual.ClosedCoverDimension
import QtSelection.Geometry.Punctual.OrderedTripleFieldData

/-!
# Cross-label collisions in the ordered Hilbert triple
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

section SingleLabel

variable (S : Type u) [CommRing S] {n : ℕ}

/-- Restrict an ordered configuration to a specified label. -/
def orderedLabelMap (i : OrderedLabel.{u} n) : orderedPointSpace S n ⟶ orderedPointSpace S 1 :=
  orderedSelectMap S fun _ ↦ i

@[reassoc]
theorem orderedPointOf_comp_orderedLabelMap {L : Type u} [CommRing L] [Algebra S L]
    (p : OrderedLabel.{u} n → L × L) (i : OrderedLabel.{u} n) :
    orderedPointOf S p ≫ orderedLabelMap S i = orderedPointOf S (fun _ : OrderedLabel.{u} 1 ↦ p i) :=
  orderedPointOf_comp_orderedSelectMap S _ p

private theorem orderedPointOf_singleton_injective {L : Type u} [CommRing L] [Algebra S L] :
    Function.Injective (fun a : L × L ↦ orderedPointOf S (fun _ : OrderedLabel.{u} 1 ↦ a)) := by
  intro a b hab
  unfold orderedPointOf at hab
  rw [Spec.map_inj] at hab
  have hh := congrArg CommRingCat.Hom.hom hab
  let j : OrderedLabel.{u} 1 := ⟨0⟩
  apply Prod.ext
  · simpa [orderedPointEval] using DFunLike.congr_fun hh (MvPolynomial.X (j, false))
  · simpa [orderedPointEval] using DFunLike.congr_fun hh (MvPolynomial.X (j, true))

end SingleLabel

section Collision

variable (K : Type u) [Field K] [Algebra ℚ K] {n m : ℕ}
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

local notation "Z" => orderedUnionTriple K hn hm h

/-- The point of the left input carrying a specified label. -/
abbrev orderedUnionTripleLeftLabel (i : OrderedLabel.{u} n) : Z ⟶ orderedPointSpace K 1 :=
  orderedUnionTripleToLeftInput K hn hm h ≫ isospectralToOrderedPoints K hn ≫ orderedLabelMap K i

/-- The point of the right input carrying a specified label. -/
abbrev orderedUnionTripleRightLabel (j : OrderedLabel.{u} m) : Z ⟶ orderedPointSpace K 1 :=
  orderedUnionTripleToRightInput K hn hm h ≫ isospectralToOrderedPoints K hm ≫ orderedLabelMap K j

/-- The closed subscheme where the selected left and right points coincide. -/
abbrev orderedUnionTripleCollision (i : OrderedLabel.{u} n) (j : OrderedLabel.{u} m) : Scheme.{u} :=
  equalizer (orderedUnionTripleLeftLabel K hn hm h i) (orderedUnionTripleRightLabel K hn hm h j)

/-- Inclusion of a specified cross-label collision into the ordered triple. -/
abbrev orderedUnionTripleCollisionInclusion (i : OrderedLabel.{u} n) (j : OrderedLabel.{u} m) :
    orderedUnionTripleCollision K hn hm h i j ⟶ Z :=
  equalizer.ι (orderedUnionTripleLeftLabel K hn hm h i) (orderedUnionTripleRightLabel K hn hm h j)

instance (i : OrderedLabel.{u} n) (j : OrderedLabel.{u} m) :
    IsClosedImmersion (orderedUnionTripleCollisionInclusion K hn hm h i j) := inferInstance

/-- The underlying closed set of ordered triples with common input support. -/
def orderedUnionTripleOverlap : Set Z :=
  ⋃ ij : OrderedLabel.{u} n × OrderedLabel.{u} m,
    Set.range (orderedUnionTripleCollisionInclusion K hn hm h ij.1 ij.2)

/-- The dimension of the common-support locus is the supremum of the
dimensions of the individual cross-label collision schemes. -/
theorem topologicalKrullDim_orderedUnionTripleOverlap :
    topologicalKrullDim (orderedUnionTripleOverlap K hn hm h) =
      ⨆ ij : OrderedLabel.{u} n × OrderedLabel.{u} m,
        topologicalKrullDim (orderedUnionTripleCollision K hn hm h ij.1 ij.2) := by
  let W (ij : OrderedLabel.{u} n × OrderedLabel.{u} m) : Set Z :=
    Set.range (orderedUnionTripleCollisionInclusion K hn hm h ij.1 ij.2)
  have hClosed (ij : OrderedLabel.{u} n × OrderedLabel.{u} m) : IsClosed (W ij) :=
    (orderedUnionTripleCollisionInclusion K hn hm h ij.1 ij.2).isClosedEmbedding.isClosed_range
  change topologicalKrullDim (⋃ ij, W ij : Set Z) = _
  rw [Geometry.Punctual.topologicalKrullDim_iUnion_closed_eq_iSup W hClosed]
  congr 1
  funext ij
  let e := (orderedUnionTripleCollisionInclusion K hn hm h ij.1 ij.2).isClosedEmbedding.isEmbedding.toHomeomorph
  exact (IsHomeomorph.topologicalKrullDim_eq e e.isHomeomorph).symm

private theorem exists_lift_fieldPoint_of_mem_closed_immersion {X Y : Scheme.{u}}
    (i : X ⟶ Y) [IsClosedImmersion i] {L : Type u} [Field L]
    (z : Spec (CommRingCat.of L) ⟶ Y)
    (hz : z (IsLocalRing.closedPoint L) ∈ Set.range i) :
    ∃ y : Spec (CommRingCat.of L) ⟶ X, y ≫ i = z := by
  let f := pullback.snd i z
  let hSurj : Surjective f := ⟨by
    rw [← Set.range_eq_univ, Scheme.Pullback.range_snd]
    refine Set.eq_univ_of_forall fun s ↦ ?_
    rw [Subsingleton.elim s (IsLocalRing.closedPoint L)]
    exact hz⟩
  let hIso : IsIso f := isIso_of_isClosedImmersion_of_surjective f
  refine ⟨inv f ≫ pullback.fst i z, ?_⟩
  calc
    _ = inv f ≫ (pullback.fst i z ≫ i) := Category.assoc ..
    _ = inv f ≫ (f ≫ z) := congrArg (inv f ≫ ·) pullback.condition
    _ = _ := by simp [← Category.assoc]

variable {L : Type u} [Field L] [Algebra K L]

/-- A field-valued triple lies on a selected collision exactly when the two
labels give the same pair of scalar coordinates. -/
theorem fieldPoint_mem_orderedUnionTripleCollision_iff
    (z : Spec (CommRingCat.of L) ⟶ Z)
    (p : OrderedLabel.{u} n → L × L) (q : OrderedLabel.{u} m → L × L)
    (hp : (z ≫ orderedUnionTripleToLeftInput K hn hm h) ≫ isospectralToOrderedPoints K hn =
      orderedPointOf K p)
    (hq : (z ≫ orderedUnionTripleToRightInput K hn hm h) ≫ isospectralToOrderedPoints K hm =
      orderedPointOf K q)
    (i : OrderedLabel.{u} n) (j : OrderedLabel.{u} m) :
    z (IsLocalRing.closedPoint L) ∈ Set.range (orderedUnionTripleCollisionInclusion K hn hm h i j) ↔
      p i = q j := by
  let a := orderedUnionTripleLeftLabel K hn hm h i
  let b := orderedUnionTripleRightLabel K hn hm h j
  let ι := orderedUnionTripleCollisionInclusion K hn hm h i j
  have ha : z ≫ a = orderedPointOf K (fun _ : OrderedLabel.{u} 1 ↦ p i) := by
    calc
      _ = ((z ≫ orderedUnionTripleToLeftInput K hn hm h) ≫
          isospectralToOrderedPoints K hn) ≫ orderedLabelMap K i := by simp [a, Category.assoc]
      _ = _ := hp ▸ orderedPointOf_comp_orderedLabelMap K p i
  have hb : z ≫ b = orderedPointOf K (fun _ : OrderedLabel.{u} 1 ↦ q j) := by
    calc
      _ = ((z ≫ orderedUnionTripleToRightInput K hn hm h) ≫
          isospectralToOrderedPoints K hm) ≫ orderedLabelMap K j := by simp [b, Category.assoc]
      _ = _ := hq ▸ orderedPointOf_comp_orderedLabelMap K q j
  have hEquiv : z ≫ a = z ≫ b ↔ p i = q j := by
    rw [ha, hb, (orderedPointOf_singleton_injective K).eq_iff]
  change z (IsLocalRing.closedPoint L) ∈ Set.range ι ↔ _
  rw [← hEquiv]
  constructor
  · intro hz
    obtain ⟨w, hw⟩ := exists_lift_fieldPoint_of_mem_closed_immersion ι z hz
    rw [← hw, Category.assoc, Category.assoc, equalizer.condition]
  · intro hz
    let w := equalizer.lift z hz
    use w (IsLocalRing.closedPoint L)
    change (w ≫ ι) (IsLocalRing.closedPoint L) = _
    rw [equalizer.lift_ι]

/-- A field-valued triple has common input support exactly when some left and
right label have the same coordinate pair. -/
theorem fieldPoint_mem_orderedUnionTripleOverlap_iff
    (z : Spec (CommRingCat.of L) ⟶ Z)
    (p : OrderedLabel.{u} n → L × L) (q : OrderedLabel.{u} m → L × L)
    (hp : (z ≫ orderedUnionTripleToLeftInput K hn hm h) ≫ isospectralToOrderedPoints K hn =
      orderedPointOf K p)
    (hq : (z ≫ orderedUnionTripleToRightInput K hn hm h) ≫ isospectralToOrderedPoints K hm =
      orderedPointOf K q) : z (IsLocalRing.closedPoint L) ∈ orderedUnionTripleOverlap K hn hm h ↔
      ∃ i j, p i = q j := by
  simp only [orderedUnionTripleOverlap, Set.mem_iUnion,
    fieldPoint_mem_orderedUnionTripleCollision_iff K hn hm h z p q hp hq, Prod.exists]

/-- The union of the cross-label collision loci is exactly the complement of
the Hilbert-disjoint input open, on every point of the ordered triple. -/
theorem orderedUnionTripleOverlap_eq_compl_inputDisjoint :
    orderedUnionTripleOverlap K hn hm h =
      ((orderedUnionTripleToInput K hn hm h) ⁻¹ᵁ isospectralPairDisjointOpen K hn hm : Set Z)ᶜ := by
  classical
  ext x
  let W := Z
  let k : Type u := W.residueField x
  let z : Spec (CommRingCat.of k) ⟶ Z := W.fromSpecResidueField x
  let : Algebra K k := (Spec.preimage (z ≫ orderedUnionTripleToBase K hn hm h)).hom.toAlgebra
  have hz : z ≫ orderedUnionTripleToBase K hn hm h = Spec.algebraMap K k :=
    (Spec.map_preimage _).symm
  obtain ⟨_, _, _, p, q, _, _, _, hp, hq, hout, _, _, _⟩ :=
    exists_orderedUnionTripleFieldData K hn hm h z hz
  have hx : z (IsLocalRing.closedPoint k) = x := W.fromSpecResidueField_apply x _
  have hOrdered : z ≫ orderedUnionTripleToOrdered K hn hm h = orderedPointOf K (orderedAppend p q) := by
    calc
      _ = (z ≫ orderedUnionTripleToOutput K hn hm h) ≫ isospectralToOrderedPoints K h :=
        (congrArg (z ≫ ·) (orderedUnionTripleToOrdered_eq_output K hn hm h)).trans
          (Category.assoc ..).symm
      _ = _ := hout
  rw [← hx, fieldPoint_mem_orderedUnionTripleOverlap_iff K hn hm h z p q hp hq,
    isospectralPairDisjointOpen_eq_orderedPreimage]
  change (∃ i j, p i = q j) ↔ ¬ (z ≫ orderedUnionTripleToOrdered K hn hm h) (IsLocalRing.closedPoint k) ∈
    orderedBlocksSeparatedOpen K n m
  rw [hOrdered, Subsingleton.elim (IsLocalRing.closedPoint k) (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum k),
    orderedPointOf_mem_orderedBlocksSeparatedOpen_iff]
  simp only [ne_eq, not_forall, not_not]

/-- Forgetting the labels identifies the disjoint input open on the ordered
triple with the inverse image of the disjoint open in the ambient input pair. -/
theorem orderedUnionTripleOverlap_eq_compl_ambientDisjoint :
    orderedUnionTripleOverlap K hn hm h =
      (((orderedUnionTripleToAmbient K hn hm h ≫
        pullback.fst (inputPairToBase K hn hm) (ferrersToBase K h)) ⁻¹ᵁ
        disjointPairOpen K hn hm) : Set Z)ᶜ := by
  rw [orderedUnionTripleOverlap_eq_compl_inputDisjoint]
  change (((orderedUnionTripleToInput K hn hm h) ⁻¹ᵁ
    ((isospectralPairToHilbert K hn hm) ⁻¹ᵁ disjointPairOpen K hn hm)) : Set Z)ᶜ = _
  rw [← Scheme.Hom.comp_preimage, orderedUnionTripleToAmbient_fst K hn hm h]

end Collision

end QtSelection.Geometry.MonomialChart.Atlas
