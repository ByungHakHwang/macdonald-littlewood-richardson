import QtSelection.Geometry.Canonical.ModuleFrameMorphismExt
import QtSelection.Geometry.Character.HaimanIsospectralSignFrames
import QtSelection.Geometry.Character.HaimanTautologicalExteriorFrames

/-!
# The tautological determinant is the isospectral sign line

The same list of monomials defines a wedge in the universal family and an
ordered polynomial alternant. Both change by the same determinant on every
Ferrers overlap. The resulting global isomorphism sends a basis wedge to
the ordinary evaluation determinant.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules

namespace QtSelection.Geometry.Character

open Canonical MonomialChart.Atlas MonomialChart.Representable

universe u

set_option quotPrecheck false
set_option maxHeartbeats 1500000

private theorem restrict_top_twice {X : Scheme.{u}} (M : X.Modules) {U V : X.Opens}
    (h : V ≤ U) (z : Γ(M, ⊤)) :
    M.presheaf.map (homOfLE h).op (M.presheaf.map (homOfLE le_top).op z) =
      M.presheaf.map (homOfLE le_top).op z := by
  rw [← Functor.map_comp_apply]
  rfl

private theorem sectionHom_restrict {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N)
    {U V : X.Opens} (h : V ≤ U) (z : Γ(M, U)) :
    f.app V (M.presheaf.map (homOfLE h).op z) = N.presheaf.map (homOfLE h).op (f.app U z) :=
  PresheafOfModules.naturality_apply f.val (homOfLE h).op z

private theorem restrict_top_smul_of_eq {X : Scheme.{u}} (M : X.Modules) {U V : X.Opens}
    (h : U = V) (a : Γ(X, U)) (z t : Γ(M, ⊤))
    (ht : M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op z =
      a • M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t) :
    M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op z =
      X.presheaf.map (eqToHom h.symm).op a • M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op t := by
  subst V
  simpa only [eqToHom_refl, op_id, X.presheaf.map_id, ConcreteCategory.id_apply] using ht

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K] (k : ℕ)

local notation "n" => k + 1
local notation "hn" => Nat.succ_pos k
local notation "X" => hilbertScheme K n
local notation "L" => ferrersTautologicalDeterminant K k
local notation "P" => isospectralStructureDirectImage K hn
local notation "S" => isospectralStructureSignSheaf K hn
local notation "ιS" => isospectralStructureSignInclusion K hn
local notation "j" D => ferrersChartInclusion K hn D
local notation "U" D => (j D).opensRange

omit [Algebra ℚ K] [IsAlgClosed K] in
private theorem ferrersSignCover : (⨆ D : FerrersIndex.{u} (k + 1), (U D)) = ⊤ :=
  (glueData K ferrersWords (ferrersWords_hasOne hn)).openCover.iSup_opensRange

/-- The restriction of the global Ferrers wedge to the affine chart image. -/
abbrev ferrersTautologicalWedgeOnChart (D : FerrersIndex.{u} (k + 1)) : Γ(L, (U D)) :=
  (L).presheaf.map (homOfLE (le_top : (U D) ≤ ⊤)).op
    (ferrersDeterminantPolynomialWedge K k (ferrersWords D))

omit [Algebra ℚ K] [IsAlgClosed K] in
private theorem isFrameOn_ferrersTautologicalWedgeOnChart (D : FerrersIndex.{u} (k + 1)) :
    IsFrameOn (ferrersTautologicalWedgeOnChart K k D) (U D) := by
  have move {V W : (X).Opens} (h : V = W) (z : Γ(L, ⊤)) :
      IsFrameOn ((L).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op z) V →
        IsFrameOn ((L).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op z) W := by
    subst W
    exact id
  exact move (j D).image_top_eq_opensRange _ (isFrameOn_ferrersTautologicalDeterminantFrame K k D)

omit [Algebra ℚ K] [IsAlgClosed K] in
private theorem ferrersSignChartScalar_top (D : FerrersIndex.{u} (k + 1))
    (r : CoordinateRing K (ferrersWords D)) :
    (X).presheaf.map (eqToHom (j D).image_top_eq_opensRange.symm).op
      (((j D).appIso ⊤).inv ((Scheme.ΓSpecIso _).inv r)) =
        (isospectralSignChartScalarEquiv K hn D).symm r := by
  have h : graphAmbientChartSectionIso (j D) = affineSpecOpenCoordinateIso (j D) := by
    apply Iso.ext
    rw [graphAmbientChartSectionIso_hom]
    exact affineSpecOpenCoordinateIso_eq_appLE_top (j D)
  change _ = (graphAmbientChartSectionIso (j D)).inv r
  rw [h, affineSpecOpenCoordinateIso_inv_eq_ΓIsoTop]
  rfl

omit [Algebra ℚ K] [IsAlgClosed K] in
private theorem ferrersPolynomialWedge_affine (D : FerrersIndex.{u} (k + 1))
    (w : OrderedLabel.{u} (k + 1) → ℕ × ℕ) :
    (L).presheaf.map (homOfLE (le_top : (U D) ≤ ⊤)).op (ferrersDeterminantPolynomialWedge K k w) =
      (isospectralSignChartScalarEquiv K hn D).symm (overlapDeterminant K (ferrersWords D) w) •
        ferrersTautologicalWedgeOnChart K k D := by
  have h := restrict_top_smul_of_eq (L) (j D).image_top_eq_opensRange _ _ _
    (ferrersDeterminantPolynomialWedge_chart_smul K k D w)
  exact h.trans (congrArg (· • ferrersTautologicalWedgeOnChart K k D) (ferrersSignChartScalar_top K k D _))

private def ferrersSignTransition (D E : FerrersIndex.{u} (k + 1)) : Γ(X, (U D) ⊓ (U E)) :=
  (X).presheaf.map (homOfLE (inf_le_right : (U D) ⊓ (U E) ≤ (U E))).op
    ((isospectralSignChartScalarEquiv K hn E).symm
      (overlapDeterminant K (ferrersWords E) (ferrersWords D)))

omit [Algebra ℚ K] [IsAlgClosed K] in
private theorem ferrersWedge_overlap (D E : FerrersIndex.{u} (k + 1)) :
    (L).presheaf.map (homOfLE (inf_le_left : (U D) ⊓ (U E) ≤ (U D))).op
        (ferrersTautologicalWedgeOnChart K k D) =
      ferrersSignTransition K k D E • (L).presheaf.map (homOfLE (inf_le_right : (U D) ⊓ (U E) ≤ (U E))).op
        (ferrersTautologicalWedgeOnChart K k E) := by
  let r := (L).presheaf.map (homOfLE (inf_le_right : (U D) ⊓ (U E) ≤ (U E))).op
  have h := congrArg r (ferrersPolynomialWedge_affine K k E (ferrersWords D))
  rw [show r = (L).presheaf.map (homOfLE (inf_le_right : (U D) ⊓ (U E) ≤ (U E))).op from rfl,
    (L).map_smul] at h
  exact (restrict_top_twice (L) inf_le_left _).trans
    ((restrict_top_twice (L) inf_le_right _).symm.trans h)

omit [IsAlgClosed K] in
private theorem isospectralSignInclusion_injective (W : (X).Opens) :
    Function.Injective ((ιS).app W) := by
  let e := schemeModuleSignEigensheafSectionsEquiv (isospectralStructureDirectImageAction K hn)
    (fun σ ↦ (Equiv.Perm.sign σ : ℤ)) W
  intro a b h
  apply e.injective
  apply Subtype.ext
  simpa only [e, schemeModuleSignEigensheafSectionsEquiv_apply_coe] using h

omit [IsAlgClosed K] in
private theorem ferrersVandermonde_overlap (D E : FerrersIndex.{u} (k + 1)) :
    (S).presheaf.map (homOfLE (inf_le_left : (U D) ⊓ (U E) ≤ (U D))).op
        (isospectralSignChartVandermonde K hn D) =
      ferrersSignTransition K k D E • (S).presheaf.map (homOfLE (inf_le_right : (U D) ⊓ (U E) ≤ (U E))).op
        (isospectralSignChartVandermonde K hn E) := by
  let W := (U D) ⊓ (U E)
  let qD := (homOfLE (inf_le_left : W ≤ (U D))).op
  let qE := (homOfLE (inf_le_right : W ≤ (U E))).op
  let d := orderedPolynomialAlternant K (ferrersWords D)
  let sE := isospectralSignChartVandermonde K hn E
  apply isospectralSignInclusion_injective K k W
  change (ιS).app W ((S).presheaf.map qD (isospectralSignChartVandermonde K hn D)) =
    (ιS).app W (ferrersSignTransition K k D E • (S).presheaf.map qE sE)
  rw [Hom.app_smul]
  have hD := sectionHom_restrict (ιS) (V := W) («U» := U D) inf_le_left
    (isospectralSignChartVandermonde K hn D)
  have hE := sectionHom_restrict (ιS) (V := W) («U» := U E) inf_le_right sE
  have hD' := congrArg ((P).presheaf.map qD) (isospectralSignChartVandermonde_inclusion K hn D)
  have h := congrArg ((P).presheaf.map qE) (isospectralOrderedAlternant_chart_smul K hn E (ferrersWords D))
  change (P).presheaf.map qE (isospectralOrderedPolynomialSection K hn (U E) d) = _ at h
  rw [(P).map_smul] at h
  exact hD.trans (hD'.trans ((isospectralOrderedPolynomialSection_restrict K hn inf_le_left d).trans
    ((isospectralOrderedPolynomialSection_restrict K hn inf_le_right d).symm.trans
      (h.trans (congrArg (ferrersSignTransition K k D E • ·) hE.symm)))))

private def ferrersWedgeToSign : L ⟶ S :=
  moduleMorphismOfFrameImages (fun D ↦ (U D)) (ferrersSignCover K k)
    (ferrersTautologicalWedgeOnChart K k) (isFrameOn_ferrersTautologicalWedgeOnChart K k)
    (isospectralSignChartVandermonde K hn) (ferrersSignTransition K k)
    (ferrersWedge_overlap K k) (ferrersVandermonde_overlap K k)

private def ferrersSignToWedge : S ⟶ L :=
  moduleMorphismOfFrameImages (fun D ↦ (U D)) (ferrersSignCover K k)
    (isospectralSignChartVandermonde K hn) (fun D ↦ isFrameOn_isospectralSignChartVandermonde K hn D)
    (ferrersTautologicalWedgeOnChart K k) (ferrersSignTransition K k)
    (ferrersVandermonde_overlap K k) (ferrersWedge_overlap K k)

omit [IsAlgClosed K] in
private theorem ferrersWedgeToSign_app (D : FerrersIndex.{u} (k + 1)) :
    (ferrersWedgeToSign K k).app (U D) (ferrersTautologicalWedgeOnChart K k D) =
      isospectralSignChartVandermonde K hn D :=
  moduleMorphismOfFrameImages_apply (fun D ↦ (U D)) (ferrersSignCover K k) _ _ _ _
    (ferrersWedge_overlap K k) (ferrersVandermonde_overlap K k) D

private theorem ferrersSignToWedge_app (D : FerrersIndex.{u} (k + 1)) :
    (ferrersSignToWedge K k).app (U D) (isospectralSignChartVandermonde K hn D) =
      ferrersTautologicalWedgeOnChart K k D :=
  moduleMorphismOfFrameImages_apply (fun D ↦ (U D)) (ferrersSignCover K k) _ _ _ _
    (ferrersVandermonde_overlap K k) (ferrersWedge_overlap K k) D

/-- The tautological determinant is the actual sign eigensheaf. -/
def ferrersTautologicalSignLineIso : L ≅ S where
  hom := ferrersWedgeToSign K k
  inv := ferrersSignToWedge K k
  hom_inv_id := by
    apply moduleMorphism_ext_of_frameCover (fun D ↦ (U D)) (ferrersSignCover K k)
      (ferrersTautologicalWedgeOnChart K k) (isFrameOn_ferrersTautologicalWedgeOnChart K k)
    intro D
    change ((ferrersWedgeToSign K k) ≫ (ferrersSignToWedge K k)).app (U D)
        (ferrersTautologicalWedgeOnChart K k D) = (Hom.app (𝟙 L) (U D)) _
    rw [Hom.comp_app, ConcreteCategory.comp_apply, ferrersWedgeToSign_app, ferrersSignToWedge_app, Hom.id_app]
    rfl
  inv_hom_id := by
    apply moduleMorphism_ext_of_frameCover (fun D ↦ (U D)) (ferrersSignCover K k)
      (isospectralSignChartVandermonde K hn) (fun D ↦ isFrameOn_isospectralSignChartVandermonde K hn D)
    intro D
    change ((ferrersSignToWedge K k) ≫ (ferrersWedgeToSign K k)).app (U D)
        (isospectralSignChartVandermonde K hn D) = (Hom.app (𝟙 S) (U D)) _
    rw [Hom.comp_app, ConcreteCategory.comp_apply, ferrersSignToWedge_app, ferrersWedgeToSign_app, Hom.id_app]
    rfl

/-- In each Ferrers chart the isomorphism sends the basis wedge to the
unscaled evaluation determinant in the native sign eigensheaf. -/
theorem ferrersTautologicalSignLineIso_hom_frame (D : FerrersIndex.{u} (k + 1)) :
    (ferrersTautologicalSignLineIso K k).hom.app (U D) (ferrersTautologicalWedgeOnChart K k D) =
      isospectralSignChartVandermonde K hn D :=
  ferrersWedgeToSign_app K k D

/-- A polynomial wedge maps to its ordered alternant in every Ferrers chart. -/
theorem ferrersTautologicalSignLineIso_hom_polynomial (D : FerrersIndex.{u} (k + 1))
    (w : OrderedLabel.{u} (k + 1) → ℕ × ℕ) :
    (ιS).app (U D) ((ferrersTautologicalSignLineIso K k).hom.app (U D)
      ((L).presheaf.map (homOfLE (le_top : (U D) ≤ ⊤)).op (ferrersDeterminantPolynomialWedge K k w))) =
      isospectralOrderedPolynomialSection K hn (U D) (orderedPolynomialAlternant K w) := by
  rw [ferrersPolynomialWedge_affine K k D w, Hom.app_smul, ferrersTautologicalSignLineIso_hom_frame,
    Hom.app_smul]
  exact (isospectralOrderedAlternant_chart_smul K hn D w).symm

end QtSelection.Geometry.Character
