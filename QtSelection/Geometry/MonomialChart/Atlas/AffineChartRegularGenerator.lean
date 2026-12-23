import QtSelection.Geometry.MonomialChart.Atlas.AffineChartSectionScalars

/-!
# Regular functions represented by affine generators
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

set_option quotPrecheck false
set_option hygiene false
local notation "A" => CommRingCat.of R
local notation "Y" => Spec (A)
local notation "M" => ModuleCat.of R R
set_option hygiene true

variable {X : Scheme.{u}} {R : Type u} [CommRing R]
  (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j]

/-- A regular function defined by an affine coordinate generator restricts
to the local representative of that generator on every subopen. -/
theorem affineSpecOpenCoordinateIso_inv_restrict_regularGenerator
    (U : (Y).Opens) (r : R) :
    (j.appIso U).inv (tilde.toOpen (M) U r) =
      X.presheaf.map (homOfLE (j.image_le_opensRange U)).op ((affineSpecOpenCoordinateIso j).inv r) := by
  let i := (homOfLE (le_top : U ≤ ⊤)).op
  let α : (A) ⟶ Γ(Y, ⊤) := (Scheme.ΓSpecIso (A)).inv
  let β := j.opensFunctor.op.map i
  let e := (j.appIso ⊤).inv
  let b := (eqToHom j.image_top_eq_opensRange.symm).op
  let c := (homOfLE (j.image_le_opensRange U)).op
  have h₁ : (Y).presheaf.map i (α r) = tilde.toOpen (M) U r :=
    congr($(tilde.toOpen_res (M) ⊤ U i.unop) r)
  have h₂ : (j.appIso U).inv ((Y).presheaf.map i (α r)) =
      X.presheaf.map β (e (α r)) :=
    congr($(j.appIso_inv_naturality i) (α r))
  have h₃ : ((affineSpecOpenCoordinateIso j).inv r : Γ(X, j.opensRange)) =
      X.presheaf.map b (e (α r)) := by
    have h := affineSpecOpenCoordinateIso_inv_eq_ΓIsoTop j
    exact congr($h r)
  have hc : b ≫ c = β := Subsingleton.elim _ _
  have h₄ : X.presheaf.map c (X.presheaf.map b (e (α r))) = X.presheaf.map β (e (α r)) := by
    have h := X.presheaf.map_comp b c
    rw [hc] at h
    exact (congr($h (e (α r)))).symm
  exact (congrArg (j.appIso U).inv h₁).symm.trans
    (h₂.trans (h₄.symm.trans (congrArg (X.presheaf.map c) h₃.symm)))

end QtSelection.Geometry.MonomialChart.Atlas
