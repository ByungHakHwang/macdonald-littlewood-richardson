import QtSelection.Geometry.AffineFamily.ResidualPoint
import QtSelection.Geometry.MonomialChart.Atlas.ChartPoint
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.UniversalProperty
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.LengthOne
import QtSelection.Geometry.Replication.AffinePointGluing

/-!
# The residual-point morphism of the nested Hilbert scheme
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (PlaneVar)
open Representable MvPolynomial

universe u


variable (S : Type u) [CommRing S] (n : ℕ)

local notation "N" => nestedHilbertScheme S n (n + 1)
local notation "iN" => nestedHilbertInclusion S n (n + 1)

private abbrev nestedResidualBase : N ⟶ Spec (CommRingCat.of S) :=
  iN ≫ pullback.fst (hilbertToBase S n) (hilbertToBase S (n + 1)) ≫ hilbertToBase S n

variable {R T : Type u} [CommRing R] [CommRing T]

/-- Every affine point of the closed incidence gives nested ideals. -/
theorem nestedHilbert_affinePoint_containment (f : Spec (CommRingCat.of R) ⟶ N) :
    (nestedHilbertSecondFamily S n (n + 1) (f ≫ iN)).ideal ≤
      (nestedHilbertFirstFamily S n (n + 1) (f ≫ iN)).ideal := by
  apply (nestedHilbertIdeal_le_ker_iff_contains S n (n + 1) (f ≫ iN)).mp
  rw [← nestedHilbertInclusion_ker]
  exact f.le_ker_comp iN

/-- The embedded family of the residual point at an affine nested family. -/
def nestedHilbertResidualFamily (f : Spec (CommRingCat.of R) ⟶ N) : AffineFamily PlaneVar R 1 :=
  AffineFamily.residualPointFamily (nestedHilbertSecondFamily S n (n + 1) (f ≫ iN))
    (nestedHilbert_affinePoint_containment S n f)

private theorem residualPointFamily_congr {k : ℕ} {F F' : AffineFamily PlaneVar R k}
    {G G' : AffineFamily PlaneVar R (k + 1)} (hF : F = F') (hG : G = G')
    (h : G.ideal ≤ F.ideal) (h' : G'.ideal ≤ F'.ideal) :
    AffineFamily.residualPointFamily G h = AffineFamily.residualPointFamily G' h' := by
  subst F'
  subst G'
  rfl

theorem nestedHilbertResidualFamily_baseChange (f : Spec (CommRingCat.of R) ⟶ N) (g : R →+* T) :
    nestedHilbertResidualFamily S n (Spec.map (CommRingCat.ofHom g) ≫ f) =
      (nestedHilbertResidualFamily S n f).baseChange g := by
  unfold nestedHilbertResidualFamily
  rw [AffineFamily.residualPointFamily_baseChange]
  apply residualPointFamily_congr
  · rw [Category.assoc, nestedHilbertFirstFamily_baseChange]
  · rw [Category.assoc, nestedHilbertSecondFamily_baseChange]

private def nestedResidualNatural :
    affinePointFunctor (nestedResidualBase S n) ⟶ affineFamilyFunctor S 1 where
  app A := ↾fun f ↦ nestedHilbertResidualFamily S n (R := A) f.val
  naturality A B g := by
    apply ConcreteCategory.hom_ext
    intro f
    exact nestedHilbertResidualFamily_baseChange S n f.val g.hom.toRingHom

/-- The residual-point map to the length-one Hilbert scheme is obtained by
gluing its base-change-compatible affine points. -/
def nestedHilbertResidualToHilbert : N ⟶ hilbertScheme S 1 :=
  affinePointTransformMorphism (nestedResidualNatural S n ≫ (hilbertFamilyNaturalIso S 1).hom)

theorem nestedHilbertResidualToHilbert_over_base :
    nestedHilbertResidualToHilbert S n ≫ hilbertToBase S 1 =
      iN ≫ pullback.fst (hilbertToBase S n) (hilbertToBase S (n + 1)) ≫ hilbertToBase S n :=
  affinePointTransformMorphism_over_base _

/-- On every affine test scheme, the residual morphism classifies the action
of polynomials by scalars on the line between the nested families. -/
theorem comp_nestedHilbertResidualToHilbert [Algebra S R]
    (f : Spec (CommRingCat.of R) ⟶ N)
    (hf : f ≫ iN ≫ pullback.fst (hilbertToBase S n) (hilbertToBase S (n + 1)) ≫
      hilbertToBase S n = Spec.algebraMap S R) :
    f ≫ nestedHilbertResidualToHilbert S n =
      ((hilbertFamilyNaturalIso S 1).hom.app (CommAlgCat.of S R)
        (nestedHilbertResidualFamily S n f)).val :=
  comp_affinePointTransformMorphism (nestedResidualNatural S n ≫ (hilbertFamilyNaturalIso S 1).hom) f hf

theorem familyOfAffineHilbertPoint_residual (f : Spec (CommRingCat.of R) ⟶ N) :
    familyOfAffineHilbertPoint S 1 (f ≫ nestedHilbertResidualToHilbert S n) =
      nestedHilbertResidualFamily S n f := by
  let _ : Algebra S R := affinePointAlgebra (f ≫ nestedResidualBase S n)
  apply familyOfAffineHilbertPoint_eq_of_classifying
  exact (comp_nestedHilbertResidualToHilbert S n f
    (affinePointAlgebra_map (f ≫ nestedResidualBase S n)).symm).symm

/-- The residual support point in the affine plane. -/
def nestedHilbertResidualToPlane : N ⟶ Spec (CommRingCat.of (MvPolynomial PlaneVar S)) :=
  nestedHilbertResidualToHilbert S n ≫ (ferrersSchemeLengthOneIsoPlane S).hom

private theorem lengthOneChart_eval_family [Algebra S R] (D : FerrersIndex.{u} 1)
    (c : PlaneVar → R) :
    chartAffineFamily ((aeval c).comp (ferrersChartRingLengthOneEquiv S D).toAlgHom) (by simp) =
      AffineFamily.ofPoint c := by
  let e := ferrersChartRingLengthOneEquiv S D
  let g := (aeval c).comp e.toAlgHom
  let P := pointOfHom g
  let O := P.toOperators
  have hx (i j : ULift.{u} (Fin 1)) : P.x i j = c .x := by
    dsimp only [P, g]
    rw [pointOfHom_comp]
    change aeval c ((pointOfHom e.toAlgHom).x i j) = c .x
    unfold e ferrersChartRingLengthOneEquiv singletonChartRingEquiv
    rw [AlgEquiv.toAlgHom_ofAlgHom, pointOfHom_homOfPoint]
    exact aeval_X _ _
  have hy (i j : ULift.{u} (Fin 1)) : P.y i j = c .y := by
    dsimp only [P, g]
    rw [pointOfHom_comp]
    change aeval c ((pointOfHom e.toAlgHom).y i j) = c .y
    unfold e ferrersChartRingLengthOneEquiv singletonChartRingEquiv
    rw [AlgEquiv.toAlgHom_ofAlgHom, pointOfHom_homOfPoint]
    exact aeval_X _ _
  obtain ⟨i₀, h₀⟩ := ferrersWords_hasOne Nat.one_pos D
  have hw (i : ULift.{u} (Fin 1)) : ferrersWords D i = (0, 0) :=
    (congrArg (ferrersWords D) (Subsingleton.elim i i₀)).trans h₀
  have hOp (v : PlaneVar) (i : ULift.{u} (Fin 1)) :
      O.operator v (Pi.basisFun R _ i) = c v • Pi.basisFun R _ i := by
    funext j
    have hij : j = i := Subsingleton.elim _ _
    cases v
    · change (Matrix.toLinAlgEquiv' P.x (Pi.basisFun R _ i)) j = _
      rw [Matrix.toLinAlgEquiv'_apply, Pi.basisFun_apply, Matrix.mulVec_single_one,
        Matrix.col_apply, Pi.smul_apply, hij, Pi.single_eq_same, smul_eq_mul, mul_one]
      exact hx i i
    · change (Matrix.toLinAlgEquiv' P.y (Pi.basisFun R _ i)) j = _
      rw [Matrix.toLinAlgEquiv'_apply, Pi.basisFun_apply, Matrix.mulVec_single_one,
        Matrix.col_apply, Pi.smul_apply, hij, Pi.single_eq_same, smul_eq_mul, mul_one]
      exact hy i i
  have hRel (v : PlaneVar) (i : ULift.{u} (Fin 1)) : O.relation v i = X v - C (c v) := by
    rw [Operators.relation, hOp, map_smul, Operators.representative_basis, hw]
    simp [word, Algebra.smul_def]
  apply AffineFamily.ext
  change O.ideal = AffineFamily.pointIdeal c
  rw [← O.relationIdeal_eq h₀, Operators.relationIdeal, AffineFamily.pointIdeal_eq_span]
  congr 1
  ext p
  constructor
  · rintro ⟨⟨v, i⟩, rfl⟩
    exact ⟨v, (hRel v i).symm⟩
  · rintro ⟨v, rfl⟩
    exact ⟨(v, i₀), hRel v i₀⟩

theorem familyToFerrers_ofPoint_comp_lengthOneIsoPlane [Algebra S R] (c : PlaneVar → R) :
    familyToFerrers (S := S) Nat.one_pos (AffineFamily.ofPoint c) ≫
        (ferrersSchemeLengthOneIsoPlane S).hom =
      Spec.map (CommRingCat.ofHom (aeval c).toRingHom) := by
  let D : FerrersIndex.{u} 1 := lengthOneFerrersIndex
  let e := ferrersChartRingLengthOneEquiv S D
  let g := (aeval c).comp e.toAlgHom
  have hFam : chartAffineFamily g (by simp) = AffineFamily.ofPoint c :=
    lengthOneChart_eval_family S D c
  rw [← hFam, chartAffineFamily_toFerrers Nat.one_pos D]
  change (Spec.map (CommRingCat.ofHom g.toRingHom) ≫ (asIso (ferrersChartInclusion S Nat.one_pos D)).hom) ≫
    ((asIso (ferrersChartInclusion S Nat.one_pos D)).inv ≫
      Spec.map (CommRingCat.ofHom e.symm.toRingHom)) = _
  rw [Category.assoc, Iso.hom_inv_id_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun q : MvPolynomial PlaneVar S →+* R ↦ Spec.map (CommRingCat.ofHom q))
  apply RingHom.ext
  intro p
  change (aeval c) (e (e.symm p)) = (aeval c) p
  rw [e.apply_symm_apply]

/-- Each coordinate of the residual scheme morphism is its scalar action on
the difference line after pullback to the affine test base. -/
theorem comp_nestedHilbertResidualToPlane [Algebra S R]
    (f : Spec (CommRingCat.of R) ⟶ N)
    (hf : f ≫ iN ≫ pullback.fst (hilbertToBase S n) (hilbertToBase S (n + 1)) ≫
      hilbertToBase S n = Spec.algebraMap S R) :
    f ≫ nestedHilbertResidualToPlane S n =
      Spec.map (CommRingCat.ofHom (aeval fun v ↦ AffineFamily.residualPoint
        (nestedHilbertSecondFamily S n (n + 1) (f ≫ iN))
        (nestedHilbert_affinePoint_containment S n f) (X v)).toRingHom) := by
  rw [nestedHilbertResidualToPlane, ← Category.assoc, comp_nestedHilbertResidualToHilbert S n f hf]
  exact familyToFerrers_ofPoint_comp_lengthOneIsoPlane S _

end QtSelection.Geometry.MonomialChart.Atlas
