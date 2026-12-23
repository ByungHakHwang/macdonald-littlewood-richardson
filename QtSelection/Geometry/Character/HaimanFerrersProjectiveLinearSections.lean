import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Character.HaimanFerrersProjectiveCohomology
import QtSelection.Geometry.Cohomology.SchemeStructureGlobalSections

/-!
# The localized ordered algebra acts on the projective direct image

The base-linear global sections of the actual iterated direct image identify
with the localized ordered algebra. The identification sends pushforward
of multiplication by the corresponding regular function to multiplication
in the algebra.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Opposite
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open Cohomology MonomialChart.Atlas MonomialChart.Representable

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

set_option maxHeartbeats 2500000

set_option quotPrecheck false
set_option hygiene false
local notation "A" => CoordinateRing K (ferrersWords E)
local notation "B" => reducedOrderedChartRing K E
local notation "Y" => haimanFerrersOrdered K E T
local notation "p" => haimanFerrersToOrdinary K E T
local notation "j" => haimanFerrersOrdinaryToProjective K E T
local notation "π" => Canonical.projectiveSpaceToSpec T (k + 1)
local notation "F" => haimanFerrersProjectiveDirectImage K E T
local notation "P" => Scheme.Modules.pushforward p ⋙ Scheme.Modules.pushforward j
local notation "Γ₀" => schemeLinearSections π ⊤
local notation "D" => T ⊗[A] B
local notation "g" => orderedNestedFirstToLarge K k
local notation "q₂" => isospectralToHilbert K (Nat.succ_pos (k + 1))
local notation "z" => Spec.algebraMap A T ≫ ferrersChartInclusion K (Nat.succ_pos (k + 1)) E
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K]
  {k : ℕ} (E : FerrersIndex.{u} ((k + 1) + 1))
  (T : Type u) [CommRing T] [Algebra K T]
  [Algebra (CoordinateRing K (ferrersWords E)) T]
  [IsScalarTower K (CoordinateRing K (ferrersWords E)) T]

private theorem haimanFerrersProjectiveComposite_toBase :
    (p ≫ j) ≫ π = pullback.fst z (g ≫ q₂) := by
  rw [Category.assoc, haimanFerrersOrdinaryToProjective_comp_toBase,
    haimanFerrersToOrdinary_toBase]

variable [Flat (Spec.algebraMap (CoordinateRing K (ferrersWords E)) T)]
  (h : StructureComparisonIsIso (orderedNestedFirstToLarge K k))

private def projectiveOrderedSectionsAlgEquiv :
    letI := ((p ≫ j) ≫ π).sectionsAlgebra (⊤ : (Y).Opens)
    D ≃ₐ[T] Γ(Y, ⊤) := by
  let S := (p ≫ j) ≫ π
  letI := S.sectionsAlgebra (⊤ : (Y).Opens)
  let e := haimanFerrersOrderedGlobalSectionsIso K E T h
  have he : CommRingCat.ofHom (algebraMap T D) ≫ e.hom =
      (Scheme.ΓSpecIso (CommRingCat.of T)).inv ≫ S.appTop := by
    dsimp only [S]
    rw [haimanFerrersProjectiveComposite_toBase]
    exact haimanFerrersOrderedGlobalSectionsIso_commutes K E T h
  have hS : S.constToPresheaf.app (op (⊤ : (Y).Opens)) =
      (Scheme.ΓSpecIso (CommRingCat.of T)).inv ≫ S.appTop := by
    change _ ≫ S.appLE ⊤ ⊤ le_top = _
    exact congrArg ((Scheme.ΓSpecIso (CommRingCat.of T)).inv ≫ ·) S.appLE_eq_app
  refine { e.commRingCatIsoToRingEquiv with commutes' := fun r ↦ ?_ }
  change e.hom (algebraMap T D r) = S.constToPresheaf.app (op (⊤ : (Y).Opens)) r
  exact congrArg (fun m : CommRingCat.of T ⟶ Γ(Y, ⊤) ↦ m.hom r) (he.trans hS.symm)

/-- The endomorphism semiring of an object of a preadditive category. The name lets the
kernel compare the arguments before it unfolds the instance. -/
@[reducible] def preadditiveEndNonAssocSemiring {C : Type*} [Category C] [Preadditive C]
    (X : C) : NonAssocSemiring (End X) :=
  inferInstance

/-- An additive functor maps the endomorphism ring of an object to that of its image. The
proofs are checked once for arbitrary preadditive categories. -/
def additiveFunctorEndRingHom {C C' : Type*} [Category C] [Preadditive C] [Category C']
    [Preadditive C'] (G : C ⥤ C') [G.Additive] (X : C) :
    @RingHom (End X) (End (G.obj X)) (preadditiveEndNonAssocSemiring X)
      (preadditiveEndNonAssocSemiring (G.obj X)) :=
  { toMonoidHom := G.mapEnd X
    map_zero' := End.homEquiv.injective (G.map_zero X X)
    map_add' := fun a b ↦ End.homEquiv.injective
      (G.map_add : G.map (a.asHom + b.asHom) = G.map a.asHom + G.map b.asHom) }

/-- The localized ordered algebra acts on the actual projective direct image by
pushing forward multiplication on the ordered nested source. -/
def haimanFerrersProjectiveDirectImageAlgebraAction :
    @RingHom D (End F) _ (preadditiveEndNonAssocSemiring F) :=
  (additiveFunctorEndRingHom (P) (structureModule Y)).comp
    ((schemeModuleGlobalScalarRingHom (structureModule Y)).comp
      (projectiveOrderedSectionsAlgEquiv K E T h).toRingHom)

@[simp]
theorem haimanFerrersProjectiveDirectImageAlgebraAction_asHom (a : D) :
    (haimanFerrersProjectiveDirectImageAlgebraAction K E T h a).asHom =
      (P).map (schemeModuleGlobalScalar (structureModule Y)
        ((haimanFerrersOrderedGlobalSectionsIso K E T h).hom a)) := rfl

/-- On every open of projective space, the localized algebra action restricts to the
prescribed structural action of a scalar from the base ring. -/
theorem haimanFerrersProjectiveDirectImageAlgebraAction_base_app
    (W : (Canonical.projectiveSpace T (k + 1)).Opens) (a : T) (x : Γ(F, W)) :
    ((haimanFerrersProjectiveDirectImageAlgebraAction K E T h (algebraMap T D a)).asHom).app W x =
      ((π).constToPresheaf.app (op W) a) • x := by
  let _ : Algebra T Γ(Y, ⊤) := ((p ≫ j) ≫ π).sectionsAlgebra ⊤
  let M := structureModule Y
  have he : (haimanFerrersOrderedGlobalSectionsIso K E T h).hom (algebraMap T D a) =
      (((p ≫ j) ≫ π).constToPresheaf.app (op ⊤)) a :=
    (projectiveOrderedSectionsAlgEquiv K E T h).commutes a
  have hA := (haimanFerrersProjectiveDirectImageAlgebraAction_asHom K E T h _).trans
    (congrArg (fun r : Γ(Y, ⊤) ↦ (P).map (schemeModuleGlobalScalar M r)) he)
  exact (congrArg (fun m : F ⟶ F ↦ m.app W x) hA).trans
    (schemeModuleGlobalScalar_pushforward_comp_base_app π p j M W a x)

/-- The base-linear global sections of the projective direct image are the actual
localized ordered affine algebra. -/
def haimanFerrersProjectiveDirectImageLinearSectionsIso : (Γ₀).obj F ≅ ModuleCat.of T D :=
  (Γ₀).mapIso ((Scheme.Modules.pushforwardComp p j).app (structureModule Y)) ≪≫
    schemePushforwardStructureGlobalSectionsIso π (p ≫ j) (projectiveOrderedSectionsAlgEquiv K E T h)

/-- The projective global section identification carries the actual localized ordered
algebra action to multiplication. -/
theorem haimanFerrersProjectiveDirectImageLinearSectionsIso_mul (a : D) (x : (Γ₀).obj F) :
    (haimanFerrersProjectiveDirectImageLinearSectionsIso K E T h).hom
      ((Γ₀).map (haimanFerrersProjectiveDirectImageAlgebraAction K E T h a).asHom x) =
    a * (haimanFerrersProjectiveDirectImageLinearSectionsIso K E T h).hom x := by
  let e := projectiveOrderedSectionsAlgEquiv K E T h
  let M := structureModule Y
  let η := Scheme.Modules.pushforwardComp p j
  let v := η.app M
  let a₀ := schemeModuleGlobalScalar M (e a)
  let Q := Scheme.Modules.pushforward (p ≫ j)
  let W := schemePushforwardStructureGlobalSectionsIso π (p ≫ j) e
  let x' := (Γ₀).map v.hom x
  have hm := (Γ₀).congr_map (η.hom.naturality a₀)
  rw [Functor.map_comp, Functor.map_comp] at hm
  have hx : (Γ₀).map v.hom ((Γ₀).map ((P).map a₀) x) =
      (Γ₀).map (Q.map a₀) x' :=
    congrArg (fun f : (Γ₀).obj F ⟶ (Γ₀).obj (Q.obj M) ↦ f x) hm
  change W.hom ((Γ₀).map v.hom ((Γ₀).map ((P).map a₀) x)) = a * W.hom x'
  rw [hx]
  exact schemePushforwardStructureGlobalSectionsIso_mul π (p ≫ j) e a x'

include h in
/-- Positive base-linear derived sections of the actual projective direct image vanish
under the localized ordered nested structure comparison. -/
theorem haimanFerrers_isZero_positiveProjectiveDirectImageLinearDerived {i : ℕ} (hi : 0 < i) :
    IsZero ((((Γ₀).rightDerived i).obj F)) := by
  let G := forget₂ (ModuleCat.{u} T) AddCommGrpCat.{u}
  have hG : IsZero (G.obj (((Γ₀).rightDerived i).obj F)) :=
    (haimanFerrers_isZero_positiveProjectiveDirectImageHgroup K E T h hi).of_iso
      (schemeLinearDerivedSectionsForgetIso π F ⊤ i)
  apply (IsZero.iff_id_eq_zero _).mpr
  apply G.map_injective
  rw [G.map_id, G.map_zero]
  exact (IsZero.iff_id_eq_zero _).mp hG

end QtSelection.Geometry.Character
