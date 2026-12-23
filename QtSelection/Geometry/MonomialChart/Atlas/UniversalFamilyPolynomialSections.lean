import QtSelection.Geometry.MonomialChart.Atlas.AffineChartSectionScalars
import QtSelection.Geometry.MonomialChart.Atlas.UniversalFamilyAffineSheaf

/-!
# Global polynomial sections of the actual tautological module
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

private theorem affineSpecOpenCoordinateIso_appTop {X : Scheme.{u}}
    {A B : CommRingCat.{u}} (j : Spec B ⟶ X) [IsOpenImmersion j]
    (f : X ⟶ Spec A) (φ : A ⟶ B) (hφ : j ≫ f = Spec.map φ) :
    f.appTop ≫ X.presheaf.map (homOfLE (le_top : j.opensRange ≤ ⊤)).op ≫
      (affineSpecOpenCoordinateIso j).hom = (Scheme.ΓSpecIso A).hom ≫ φ := by
  let e : (⊤ : (Spec B).Opens) ≤ j ⁻¹ᵁ j.opensRange := by simp
  have he : j.appLE j.opensRange ⊤ e ≫ (Scheme.ΓSpecIso B).hom =
      (affineSpecOpenCoordinateIso j).hom :=
    affineSpecOpenCoordinateIso_eq_appLE_top j
  rw [← he, Scheme.Hom.map_appLE_assoc]
  change f.appTop ≫ j.appLE ⊤ (j ⁻¹ᵁ ⊤) le_rfl ≫ (Scheme.ΓSpecIso B).hom =
    (Scheme.ΓSpecIso A).hom ≫ φ
  rw [j.appLE_eq_app (U := ⊤), ← Category.assoc, ← Scheme.Hom.comp_appTop, hφ,
    Scheme.ΓSpecIso_naturality]

variable (S : Type u) [CommRing S] {X : Scheme.{u}}
  (a : X ⟶ Spec (CommRingCat.of S)) {n : ℕ} (f : X ⟶ hilbertScheme S n)

local notation "PS" => Plane (R := S)
local notation "A" => hilbertPlaneOver S a
local notation "Z" => hilbertUniversalFamilyScheme S a f
local notation "p" => hilbertUniversalFamilyToBase S a f
local notation "M" => hilbertTautologicalModule S a f
local notation "q" => pullback.snd a (Spec.algebraMap S PS)
local notation "i" => (hilbertUniversalFamilyIdeal S a f).subschemeι

/-- Pull a polynomial on the two plane coordinates back to the actual
closed universal family. It is a global section of the tautological module. -/
def hilbertTautologicalPolynomialSection (v : PS) : Γ(M, ⊤) :=
  (i ≫ q).appTop ((Scheme.ΓSpecIso (CommRingCat.of PS)).inv v)

set_option hygiene false
local notation "A₀" => Plane (R := R)
local notation "U" => (hilbertPlaneAffineOpen S a j hj).1
local notation "V" => p ⁻¹ᵁ j.opensRange
local notation "I" => (familyOfAffineHilbertPoint S n (j ≫ f)).ideal
local notation "φ" => MvPolynomial.map (σ := PlaneVar) (algebraMap S R)
local notation "E" => hilbertUniversalFamilyAffineSectionIso S a j hj f
set_option hygiene true

variable {R : Type u} [CommRing R] [Algebra S R]
  (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j] (hj : j ≫ a = Spec.algebraMap S R)

/-- In the actual chart coordinates, a global polynomial section is its
quotient class after changing the coefficient ring. -/
theorem hilbertTautologicalPolynomialSection_restrict (v : PS) :
    (Z).presheaf.map (homOfLE (le_top : (V) ≤ ⊤)).op
      (hilbertTautologicalPolynomialSection S a f v) = (E).inv (Ideal.Quotient.mk (I) ((φ) v)) := by
  let e := hilbertPlaneAffineCoordinateIso S a j hj
  let v₀ := (Scheme.ΓSpecIso (CommRingCat.of PS)).inv v
  let w := (A).presheaf.map (homOfLE (le_top : (U) ≤ ⊤)).op ((q).appTop v₀)
  have hW : e.hom w = (φ) v := by
    have h := affineSpecOpenCoordinateIso_appTop (hilbertPlaneAffineChart S a j hj)
      (q) (CommRingCat.ofHom (φ)) (hilbertPlaneAffineChart_snd S a j hj)
    have h' := congrArg (fun g : Γ(Spec (CommRingCat.of PS), ⊤) ⟶ CommRingCat.of A₀ ↦ g v₀) h
    change e.hom w = (φ) ((Scheme.ΓSpecIso (CommRingCat.of PS)).hom v₀) at h'
    exact h'.trans (congrArg (φ)
      ((Scheme.ΓSpecIso (CommRingCat.of PS)).commRingCatIsoToRingEquiv.apply_symm_apply v))
  let g := hilbertUniversalFamilyAffinePullback S a j hj f
  have hG : g w = (Z).presheaf.map (homOfLE (le_top : (V) ≤ ⊤)).op
      (hilbertTautologicalPolynomialSection S a f v) := by
    have h := Scheme.Hom.map_appLE (i) (hilbertUniversalFamilyAffine_preimage S a j hj f).le
      (homOfLE (le_top : (U) ≤ ⊤)).op
    exact congrArg (fun r : Γ(A, ⊤) ⟶ Γ(Z, V) ↦ r ((q).appTop v₀)) h
  apply (E).commRingCatIsoToRingEquiv.injective
  change (E).hom _ = (E).hom ((E).inv _)
  rw [← hG]
  have hQ := congrArg (fun g' : Γ(A, U) ⟶ CommRingCat.of (A₀ ⧸ (I)) ↦ g' w)
    (hilbertUniversalFamilyAffineSectionIso_pullback S a j hj f)
  change (E).hom (g w) = (Ideal.Quotient.mk (I)) (e.hom w) at hQ
  exact hQ.trans ((congrArg (Ideal.Quotient.mk (I)) hW).trans
    ((E).commRingCatIsoToRingEquiv.apply_symm_apply _).symm)

end QtSelection.Geometry.MonomialChart.Atlas
