import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.VerticalZeroAffineChart

/-!
# The vertical diagonal of the ordered nested projection
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

set_option backward.isDefEq.respectTransparency false

variable (K : Type u) [Field K]

/-- Subtract the last ordered vertical coordinate from each preceding one. -/
def orderedVerticalDifference (n : ℕ) (i : Fin n) : OrderedCoordinateRing K (n + 1) :=
  MvPolynomial.X (ULift.up i.castSucc, true) - MvPolynomial.X (ULift.up (Fin.last n), true)

/-- The ideal of ordered tuples with a common vertical coordinate. -/
def orderedVerticalDiagonalIdeal (n : ℕ) : Ideal (OrderedCoordinateRing K (n + 1)) :=
  Ideal.span (Set.range (orderedVerticalDifference K n))

/-- The common vertical-coordinate locus inside the ordered plane tuples. -/
abbrev orderedVerticalDiagonalInclusion (n : ℕ) :
    Spec (CommRingCat.of (OrderedCoordinateRing K (n + 1) ⧸ orderedVerticalDiagonalIdeal K n)) ⟶
      orderedPointSpace K (n + 1) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (orderedVerticalDiagonalIdeal K n)))

instance orderedVerticalDiagonalInclusion_isClosedImmersion (n : ℕ) :
    IsClosedImmersion (orderedVerticalDiagonalInclusion K n) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

/-- The complement consists of tuples with at least two distinct vertical coordinates. -/
def orderedVerticalOffDiagonalOpen (n : ℕ) : (orderedPointSpace K (n + 1)).Opens :=
  ⟨(Set.range (orderedVerticalDiagonalInclusion K n))ᶜ,
    (orderedVerticalDiagonalInclusion K n).isClosedEmbedding.isClosed_range.isOpen_compl⟩

theorem mem_orderedVerticalOffDiagonalOpen_iff (n : ℕ) (x : orderedPointSpace K (n + 1)) :
    x ∈ orderedVerticalOffDiagonalOpen K n ↔
      ∃ i : Fin n, orderedVerticalDifference K n i ∉ x.asIdeal := by
  let I := orderedVerticalDiagonalIdeal K n
  change x ∉ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I)) ↔ _
  rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
  rw [PrimeSpectrum.mem_zeroLocus]
  change ¬ (Ideal.span (Set.range (orderedVerticalDifference K n)) ≤ x.asIdeal) ↔ _
  rw [Ideal.span_le]
  constructor
  · intro h
    by_contra! h'
    exact h (by rintro _ ⟨i, rfl⟩; exact h' i)
  · rintro ⟨i, hi⟩ h
    exact hi (h ⟨i, rfl⟩)

/-- On an affine test scheme the off-diagonal open is the union of the
principal opens on the coordinate differences. -/
theorem orderedVerticalOffDiagonalOpen_preimage_eq_iSup_basicOpen (n : ℕ)
    {A : Type u} [CommRing A] (c : Spec (CommRingCat.of A) ⟶ orderedPointSpace K (n + 1)) :
    c ⁻¹ᵁ orderedVerticalOffDiagonalOpen K n =
      ⨆ i, PrimeSpectrum.basicOpen ((Spec.preimage c).hom (orderedVerticalDifference K n i)) := by
  ext x
  change c x ∈ orderedVerticalOffDiagonalOpen K n ↔
    (x : PrimeSpectrum A) ∈ (⨆ i, PrimeSpectrum.basicOpen
      ((Spec.preimage c).hom (orderedVerticalDifference K n i)))
  rw [mem_orderedVerticalOffDiagonalOpen_iff, TopologicalSpace.Opens.mem_iSup]
  have h := Spec.map_preimage c
  constructor <;> rintro ⟨i, hi⟩ <;> refine ⟨i, ?_⟩
  · change (Spec.preimage c).hom (orderedVerticalDifference K n i) ∉ x.asIdeal
    rw [← h] at hi
    exact hi
  · rw [← h]
    exact hi

variable [Algebra ℚ K] (k : ℕ)

local notation "Y" => orderedNestedFirstScheme K k
local notation "X" => isospectralHilbertScheme K (Nat.succ_pos (k + 1))
local notation "a" => orderedNestedFirstFullOrder K k
local notation "g" => orderedNestedFirstToLarge K k
local notation "o" => isospectralToOrderedPoints K (Nat.succ_pos (k + 1))
local notation "δ" => orderedVerticalDiagonalInclusion K (k + 1)
local notation "U" => orderedVerticalOffDiagonalOpen K (k + 1)

/-- The diagonal in the actual ordered nested source. -/
abbrev orderedNestedVerticalDiagonal : Scheme.{u} := pullback a δ

/-- The diagonal in the larger isospectral target. -/
abbrev orderedIsospectralVerticalDiagonal : Scheme.{u} := pullback o δ

abbrev orderedNestedVerticalDiagonalInclusion : orderedNestedVerticalDiagonal K k ⟶ Y :=
  pullback.fst a δ

abbrev orderedIsospectralVerticalDiagonalInclusion : orderedIsospectralVerticalDiagonal K k ⟶ X :=
  pullback.fst o δ

instance orderedNestedVerticalDiagonalInclusion_isClosedImmersion :
    IsClosedImmersion (orderedNestedVerticalDiagonalInclusion K k) := by
  infer_instance

/-- The complement in the actual ordered nested source. -/
abbrev orderedNestedVerticalOffDiagonalOpen : (Y).Opens := a ⁻¹ᵁ U

/-- The complement in the larger isospectral target. -/
abbrev orderedIsospectralVerticalOffDiagonalOpen : (X).Opens := o ⁻¹ᵁ U

theorem coe_orderedNestedVerticalOffDiagonalOpen :
    (orderedNestedVerticalOffDiagonalOpen K k : Set Y) =
      (Set.range (orderedNestedVerticalDiagonalInclusion K k))ᶜ := by
  rw [Scheme.Pullback.range_fst]
  rfl

theorem coe_orderedIsospectralVerticalOffDiagonalOpen :
    (orderedIsospectralVerticalOffDiagonalOpen K k : Set X) =
      (Set.range (orderedIsospectralVerticalDiagonalInclusion K k))ᶜ := by
  rw [Scheme.Pullback.range_fst]
  rfl

theorem orderedNestedVerticalOffDiagonalOpen_eq_preimage :
    orderedNestedVerticalOffDiagonalOpen K k = g ⁻¹ᵁ orderedIsospectralVerticalOffDiagonalOpen K k := by
  ext y
  change a y ∈ U ↔ o (g y) ∈ U
  rw [← orderedNestedFirstToLarge_toOrdered K k]
  rfl

section Affine

variable {A : Type u} [CommRing A] (c : Spec (CommRingCat.of A) ⟶ orderedNestedFirstScheme K k)

local notation "R" => OrderedCoordinateRing K (k + 2)
local notation "I" => orderedVerticalDiagonalIdeal K (k + 1)
local notation "z" => orderedNestedVerticalDiagonalInclusion K k

/-- The difference equations on an affine chart of the ordered nested source. -/
abbrev orderedNestedChartVerticalDifference (j : Fin (k + 1)) : A :=
  orderedNestedChartVerticalEquation K k c j.castSucc -
    orderedNestedChartVerticalEquation K k c (Fin.last (k + 1))

def orderedNestedChartVerticalDiagonalIdeal : Ideal A := (I).map (Spec.preimage (c ≫ a)).hom

local notation "J" => orderedNestedChartVerticalDiagonalIdeal K k c

theorem orderedNestedChartVerticalDiagonalIdeal_eq_ofList :
    J = Ideal.ofList (List.ofFn (orderedNestedChartVerticalDifference K k c)) := by
  unfold orderedNestedChartVerticalDiagonalIdeal orderedVerticalDiagonalIdeal Ideal.ofList
  rw [Ideal.map_span, ← Set.range_comp']
  apply congrArg Ideal.span
  have h : (fun i ↦ (Spec.preimage (c ≫ a)).hom (orderedVerticalDifference K (k + 1) i)) =
      orderedNestedChartVerticalDifference K k c :=
    funext fun i ↦ map_sub _ _ _
  rw [h]
  ext x
  exact (List.mem_ofFn' _ x).symm

/-- The source diagonal pulls back to its difference ideal on an affine chart. -/
def orderedNestedChartVerticalDiagonalSpecIso :
    pullback c z ≅ Spec (CommRingCat.of (A ⧸ J)) := by
  let f := (Spec.preimage (c ≫ a)).hom
  let : Algebra R A := f.toAlgebra
  have hv : c ≫ a = Spec.map (CommRingCat.ofHom (algebraMap R A)) :=
    (Spec.map_preimage _).symm
  have hI : (RingHom.ker (algebraMap R (R ⧸ I))).map (algebraMap R A) = J := by
    change (RingHom.ker (Ideal.Quotient.mk I)).map f = (I).map f
    rw [Ideal.mk_ker]
  let e : (A ⧸ J) ≃+*
      (A ⧸ (RingHom.ker (algebraMap R (R ⧸ I))).map (algebraMap R A)) :=
    (Ideal.quotientEquivAlgOfEq A hI.symm).toRingEquiv
  exact pullbackRightPullbackFstIso a δ c ≪≫ pullback.congrHom hv rfl ≪≫
    Punctual.affineMatchingPullbackIso (A := A) Ideal.Quotient.mk_surjective ≪≫
    Scheme.Spec.mapIso e.toCommRingCatIso.op

/-- The source diagonal dimension bounds the difference quotient on each affine open. -/
theorem orderedNestedChartVerticalDiagonalIdeal_quotient_dim_le [IsOpenImmersion c]
    (d : ℕ) (h : topologicalKrullDim (orderedNestedVerticalDiagonal K k) ≤ (d : WithBot ℕ∞)) :
    ringKrullDim (A ⧸ J) ≤ (d : WithBot ℕ∞) := by
  let e := orderedNestedChartVerticalDiagonalSpecIso K k c
  have he := e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq
  have hOpen := (pullback.snd c z).isOpenEmbedding.isEmbedding.isInducing.topologicalKrullDim_le
  change topologicalKrullDim (pullback c z : Scheme.{u}) ≤
    topologicalKrullDim (orderedNestedVerticalDiagonal K k) at hOpen
  rw [he] at hOpen
  change topologicalKrullDim (PrimeSpectrum (A ⧸ J)) ≤ _ at hOpen
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim] at hOpen
  exact hOpen.trans h

end Affine

end QtSelection.Geometry.MonomialChart.Atlas
