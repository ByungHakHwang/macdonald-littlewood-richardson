import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ReducedChart
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TautologicalQuotient
import QtSelection.Geometry.AffineFamily.Small
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-!
# The length-one isospectral Hilbert scheme

A length-one chart is an affine plane. Since the labelling group is trivial,
the ordered and symmetric point spaces agree, and the scheme-theoretic
reduction leaves the resulting fibre product unchanged over a reduced base.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable
open QuadraticChart (PlaneVar)

universe u

set_option backward.isDefEq.respectTransparency false

section SingletonChart

variable {ι : Type u} [Fintype ι] [DecidableEq ι] [Unique ι]
variable {R T : Type u} [CommRing R] [CommRing T]
variable (w : ι → ℕ × ℕ) (hw : ∀ i, w i = (0, 0))

private def singletonMatrixPoint (a b : R) : MatrixPoint R w where
  x := fun _ _ ↦ a
  y := fun _ _ ↦ b
  vector := fun _ ↦ 1
  commute := by
    apply Matrix.ext
    intro i j
    change (∑ _ : ι, a * b) = ∑ _ : ι, b * a
    rw [mul_comm a b]
  word_eq i := by
    rw [hw i, pow_zero, pow_zero, one_mul, Matrix.one_mulVec]
    funext j
    rw [Subsingleton.elim j i, Pi.single_eq_same]

private theorem singletonMatrixPoint_map (f : R →+* T) (a b : R) :
    (singletonMatrixPoint w hw a b).map f = singletonMatrixPoint w hw (f a) (f b) := by
  apply MatrixPoint.ext_data
  · rfl
  · rfl
  · funext i
    exact map_one f

private theorem singletonMatrixPoint_eta (P : MatrixPoint R w) :
    singletonMatrixPoint w hw (P.x default default) (P.y default default) = P := by
  apply MatrixPoint.ext_data
  · ext i j
    exact congrArg₂ P.x (Subsingleton.elim default i) (Subsingleton.elim default j)
  · ext i j
    exact congrArg₂ P.y (Subsingleton.elim default i) (Subsingleton.elim default j)
  · funext i
    have hi := congrFun (P.word_eq i) i
    rw [hw i, pow_zero, pow_zero, one_mul, Matrix.one_mulVec, Pi.single_eq_same] at hi
    exact hi.symm

/-- A singleton monomial chart with the constant word has the two polynomial
coordinates given by its scalar multiplication matrices. -/
def singletonChartRingEquiv (S : Type u) [CommRing S] :
    CoordinateRing S w ≃ₐ[S] MvPolynomial PlaneVar S := by
  let C := CoordinateRing S w
  let P := pointOfHom (AlgHom.id S C)
  let f : C →ₐ[S] MvPolynomial PlaneVar S := homOfPoint
    (singletonMatrixPoint w hw (X PlaneVar.x) (X PlaneVar.y))
  let g : MvPolynomial PlaneVar S →ₐ[S] C :=
    aeval (fun | .x => P.x default default | .y => P.y default default)
  have hMap : P.map f.toRingHom = singletonMatrixPoint w hw (X PlaneVar.x) (X PlaneVar.y) := by
    dsimp only [P]
    rw [← pointOfHom_comp, AlgHom.comp_id]
    exact pointOfHom_homOfPoint _
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply MvPolynomial.algHom_ext
    intro v
    cases v
    · change f (g (X PlaneVar.x)) = X PlaneVar.x
      rw [show g (X PlaneVar.x) = P.x default default by simp only [g, aeval_X]]
      exact congrArg (fun Q : MatrixPoint (MvPolynomial PlaneVar S) w ↦ Q.x default default) hMap
    · change f (g (X PlaneVar.y)) = X PlaneVar.y
      rw [show g (X PlaneVar.y) = P.y default default by simp only [g, aeval_X]]
      exact congrArg (fun Q : MatrixPoint (MvPolynomial PlaneVar S) w ↦ Q.y default default) hMap
  · apply homEquivMatrixPoint.injective
    change pointOfHom (g.comp f) = P
    rw [pointOfHom_comp]
    simp only [f, pointOfHom_homOfPoint, singletonMatrixPoint_map]
    change singletonMatrixPoint w hw (g (X PlaneVar.x)) (g (X PlaneVar.y)) = P
    simpa only [g, aeval_X] using singletonMatrixPoint_eta w hw P

end SingletonChart

variable (S : Type u) [CommRing S]

/-- The coordinate ring of any length-one Ferrers chart is a polynomial ring
in the two coordinates of its unique support point. -/
def ferrersChartRingLengthOneEquiv (D : FerrersIndex.{u} 1) :
    CoordinateRing S (ferrersWords D) ≃ₐ[S] MvPolynomial PlaneVar S :=
  singletonChartRingEquiv (ferrersWords D) (by
    obtain ⟨i, hi⟩ := ferrersWords_hasOne Nat.one_pos D
    intro j
    rwa [Subsingleton.elim j i]) S

private theorem ferrersLengthOne_cells (D : FerrersIndex.{u} 1) :
    D.down.val.cells = {(0, 0)} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    rw [Finset.mem_singleton] at ha
    subst a
    obtain ⟨⟨i, j⟩, hij⟩ := Finset.card_pos.mp (D.down.property.symm ▸ Nat.one_pos)
    exact D.down.val.up_left_mem (Nat.zero_le i) (Nat.zero_le j) hij
  · change D.down.val.card ≤ ({(0, 0)} : Finset (ℕ × ℕ)).card
    rw [D.down.property, Finset.card_singleton]

/-- The only Ferrers diagram of size one is the origin cell. -/
def lengthOneFerrersIndex : FerrersIndex.{u} 1 := by
  refine ⟨⟨⟨{(0, 0)}, ?_⟩, ?_⟩⟩
  · intro b a hab hb
    have hb' : b = (0, 0) := by simpa using hb
    subst b
    have h₁ : a.1 = 0 := Nat.eq_zero_of_le_zero hab.1
    have h₂ : a.2 = 0 := Nat.eq_zero_of_le_zero hab.2
    have ha : a = (0, 0) := Prod.ext h₁ h₂
    simp [ha]
  · change ({(0, 0)} : Finset (ℕ × ℕ)).card = 1
    exact Finset.card_singleton _

instance ferrersChartInclusion_lengthOne_isIso (D : FerrersIndex.{u} 1) :
    IsIso (ferrersChartInclusion S Nat.one_pos D) := by
  apply isIso_of_isOpenImmersion_of_opensRange_eq_top
  apply TopologicalSpace.Opens.ext
  change Set.range (ferrersChartInclusion S Nat.one_pos D) = Set.univ
  rw [Set.range_eq_univ]
  intro x
  obtain ⟨E, y, hy⟩ := chartInGlued_jointly_surjective S ferrersWords
    (ferrersWords_hasOne Nat.one_pos) x
  have h : E = D := ULift.ext (Subtype.ext <| YoungDiagram.ext
    ((ferrersLengthOne_cells E).trans (ferrersLengthOne_cells D).symm))
  subst E
  exact ⟨y, hy⟩

/-- The length-one plane Hilbert scheme is the affine plane. -/
def ferrersSchemeLengthOneIsoPlane :
    ferrersScheme S Nat.one_pos ≅ Spec (CommRingCat.of (MvPolynomial PlaneVar S)) :=
  let e := (ferrersChartRingLengthOneEquiv S lengthOneFerrersIndex).toRingEquiv.toCommRingCatIso
  (asIso (ferrersChartInclusion S Nat.one_pos lengthOneFerrersIndex)).symm ≪≫
    (Scheme.Spec.mapIso e.op).symm

instance ferrersLengthOne_isReduced [_root_.IsReduced S] :
    IsReduced (ferrersScheme S Nat.one_pos) := by
  let cover := (glueData S ferrersWords (ferrersWords_hasOne Nat.one_pos)).openCover
  apply (IsReduced.iff_of_openCover _ cover).mpr
  intro D
  change FerrersIndex.{u} 1 at D
  change IsReduced (Spec (CommRingCat.of (CoordinateRing S (ferrersWords D))))
  rw [affine_isReduced_iff]
  exact isReduced_of_injective (ferrersChartRingLengthOneEquiv S D).toRingHom
    (ferrersChartRingLengthOneEquiv S D).injective

/-- If the label set is subsingleton, every polynomial in the ordered
coordinates is invariant under relabelling. -/
def orderedInvariantEquivOfSubsingleton (n : ℕ) [Subsingleton (OrderedLabel.{u} n)] :
    orderedInvariantSubalgebra S n ≃ₐ[S] OrderedCoordinateRing S n := by
  refine AlgEquiv.ofBijective (orderedInvariantSubalgebra S n).val ⟨Subtype.val_injective, ?_⟩
  intro p
  refine ⟨⟨p, ?_⟩, rfl⟩
  intro σ
  rw [Equiv.Perm.subsingleton_eq_refl σ]
  change MvPolynomial.rename id p = p
  rw [MvPolynomial.rename_id]
  rfl

instance orderedToSymmetricPointSpace_lengthOne_isIso :
    IsIso (orderedToSymmetricPointSpace S 1) := by
  let e := (orderedInvariantEquivOfSubsingleton S 1).toRingEquiv.toCommRingCatIso
  change IsIso (Spec.map e.hom)
  infer_instance

private theorem isIso_schemeReductionι_of_reduced (X : Scheme.{u}) [IsReduced X] :
    IsIso (schemeReductionι X) := by
  let e : schemeReduction X ≅ X :=
    { hom := schemeReductionι X
      inv := liftToSchemeReduction (𝟙 X)
      hom_inv_id := by
        apply (cancel_mono (schemeReductionι X)).mp
        simp
      inv_hom_id := liftToSchemeReduction_comp _ }
  exact e.isIso_hom

variable [Algebra ℚ S] [_root_.IsReduced S]

/-- The actual reduced isospectral scheme projects isomorphically onto the
plane Hilbert scheme in length one. -/
instance isospectralToHilbert_lengthOne_isIso : IsIso (isospectralToHilbert S Nat.one_pos) := by
  let f := ferrersHilbertChow S Nat.one_pos
  let g := orderedToSymmetricPointSpace S 1
  let _ : IsIso (pullback.fst f g) := inferInstance
  let _ : IsReduced (pullback f g) := isReduced_of_isOpenImmersion (pullback.fst f g)
  let _ : IsIso (schemeReductionι (pullback f g)) := isIso_schemeReductionι_of_reduced _
  change IsIso (schemeReductionι (pullback f g) ≫ pullback.fst f g)
  infer_instance

/-- The length-one isospectral projection regarded as a scheme isomorphism. -/
def isospectralHilbertSchemeLengthOneIso :
    isospectralHilbertScheme S Nat.one_pos ≅ ferrersScheme S Nat.one_pos :=
  asIso (isospectralToHilbert S Nat.one_pos)

@[simp] theorem isospectralHilbertSchemeLengthOneIso_hom :
    (isospectralHilbertSchemeLengthOneIso S).hom = isospectralToHilbert S Nat.one_pos := rfl

/-- In length one relabelling acts trivially on the isospectral scheme. -/
@[simp] theorem isospectralRelabelIso_lengthOne (σ : Equiv.Perm (OrderedLabel.{u} 1)) :
    isospectralRelabelIso S Nat.one_pos σ = Iso.refl _ := by
  apply Iso.ext
  apply (cancel_mono (isospectralToHilbert S Nat.one_pos)).mp
  simp

section Charts

variable (D : FerrersIndex.{u} 1)

local notation "ChartRing" => CoordinateRing S (ferrersWords D)
local notation "ReducedRing" => reducedOrderedChartRing S D
local notation "LabelledRing" => orderedChartLabelledRing S D

/-- The canonical chart algebra is the rank-one isospectral algebra. -/
def reducedOrderedChartLengthOneEquiv : ChartRing ≃ₐ[ChartRing] ReducedRing := by
  let f := CommRingCat.ofHom (algebraMap ChartRing ReducedRing)
  let _ : IsIso (reducedOrderedChartToChart S D) :=
    (isospectralChartInclusion_isPullback S Nat.one_pos D).flip.isIso_fst_of_isIso
  let _ : IsIso (Scheme.Spec.map f.op) := by
    change IsIso (Spec.map f)
    rw [← reducedOrderedChartToChart_eq S D]
    infer_instance
  let _ : IsIso f.op := isIso_of_reflects_iso f.op Scheme.Spec
  let _ : IsIso f := isIso_of_op f
  exact AlgEquiv.ofBijective (Algebra.ofId ChartRing ReducedRing)
    ((ConcreteCategory.isIso_iff_bijective f).mp inferInstance)

private def soleLabelPlaneEquiv : PlaneVar ≃ OrderedLabel.{u} 1 × Bool where
  toFun
    | .x => (default, false)
    | .y => (default, true)
  invFun i := if i.2 then .y else .x
  left_inv i := by cases i <;> rfl
  right_inv := by
    rintro ⟨i, b⟩
    have hi : i = default := Subsingleton.elim _ _
    subst i
    cases b <;> rfl

/-- The labelled tautological algebra in length one is also the chart ring. -/
def orderedChartLabelledLengthOneEquiv : ChartRing ≃ₐ[ChartRing] LabelledRing := by
  let F := universalAffineFamily S (ferrersWords D) (by simp : Fintype.card (OrderedLabel.{u} 1) = 1)
  let e : MvPolynomial PlaneVar ChartRing ≃ₐ[ChartRing]
      MvPolynomial (OrderedLabel.{u} 1 × Bool) ChartRing :=
    renameEquiv ChartRing soleLabelPlaneEquiv
  let e₁ := AlgEquiv.ofBijective (Algebra.ofId ChartRing (MvPolynomial PlaneVar ChartRing ⧸ F.ideal))
    (Module.algebraMap_bijective_of_rankAtStalk (funext F.rankAtStalk_eq))
  have hI : orderedChartLabelledIdeal S D = F.ideal.map e.toRingHom := by
    rw [orderedChartLabelledIdeal, iSup_unique]
    rfl
  exact e₁.trans (Ideal.quotientEquivAlg F.ideal (orderedChartLabelledIdeal S D) e hI)

omit [Algebra ℚ S] [_root_.IsReduced S] in
private theorem orderedChartTautologicalQuotient_algebraMap (c : ChartRing) :
    orderedChartTautologicalQuotient S D Nat.one_pos (algebraMap ChartRing LabelledRing c) =
      algebraMap ChartRing ReducedRing c := by
  change orderedChartTautologicalQuotient S D Nat.one_pos (Ideal.Quotient.mk _ (C c)) = _
  rw [orderedChartTautologicalQuotient_mk, orderedChartPolynomialEval, eval₂Hom_C]
  rfl

/-- The actual map from the labelled tautological algebra to the reduced
isospectral chart ring is an isomorphism in length one. -/
theorem orderedChartTautologicalQuotient_lengthOne_bijective :
    Function.Bijective (orderedChartTautologicalQuotient S D Nat.one_pos) := by
  refine ⟨?_, orderedChartTautologicalQuotient_surjective S D Nat.one_pos⟩
  intro a b hab
  let e₁ := orderedChartLabelledLengthOneEquiv S D
  let e₂ := reducedOrderedChartLengthOneEquiv S D
  obtain ⟨r, rfl⟩ := e₁.surjective a
  obtain ⟨s, rfl⟩ := e₁.surjective b
  have eval (c : ChartRing) : orderedChartTautologicalQuotient S D Nat.one_pos (e₁ c) = e₂ c := by
    have h₁ : e₁ c = algebraMap ChartRing LabelledRing c := by simpa using e₁.commutes c
    have h₂ : e₂ c = algebraMap ChartRing ReducedRing c := by simpa using e₂.commutes c
    rw [h₁, h₂, orderedChartTautologicalQuotient_algebraMap]
  exact congrArg e₁ (e₂.injective ((eval r).symm.trans (hab.trans (eval s))))

/-- The tautological ring identification in length one, with the original
quotient map as its forward homomorphism. -/
def orderedChartTautologicalLengthOneRingEquiv : LabelledRing ≃+* ReducedRing :=
  RingEquiv.ofBijective (orderedChartTautologicalQuotient S D Nat.one_pos)
    (orderedChartTautologicalQuotient_lengthOne_bijective S D)

@[simp] theorem orderedChartTautologicalLengthOneRingEquiv_toRingHom :
    (orderedChartTautologicalLengthOneRingEquiv S D).toRingHom =
      orderedChartTautologicalQuotient S D Nat.one_pos := rfl

end Charts

end QtSelection.Geometry.MonomialChart.Atlas
