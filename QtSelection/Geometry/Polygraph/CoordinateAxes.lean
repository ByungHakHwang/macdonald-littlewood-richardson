import QtSelection.Geometry.Polygraph.Arrangements

/-!
# The vertical coefficient algebra of a polygraph
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph

open MvPolynomial

variable (R : Type*) [CommRing R] (ι κ : Type*)

/-- The polynomial ring of the original vertical coordinates. -/
abbrev VerticalRing := MvPolynomial ι R

local notation "B" => OrderedRing R ι
local notation "V" => VerticalRing R ι
local notation "P" => MvPolynomial ι V
local notation "A" => CoordinateRing R ι κ

/-- The vertical coefficients in the polygraph. -/
def verticalCoordinates : V →ₐ[R] A :=
  (originalCoordinates R ι κ).comp (rename fun i : ι ↦ (i, true))

instance coordinateRingVerticalAlgebra : Algebra V A :=
  (verticalCoordinates R ι κ).toRingHom.toAlgebra

/-- Read the original point coordinate ring as horizontal polynomials with
vertical polynomial coefficients. -/
def orderedCoordinateAxesEquiv : B ≃ₐ[R] P :=
  (renameEquiv R ((Equiv.prodComm ι Bool).trans (Equiv.boolProdEquivSum ι))).trans
    (sumAlgEquiv R ι ι)

@[simp]
theorem orderedCoordinateAxesEquiv_horizontal (i : ι) :
    orderedCoordinateAxesEquiv R ι (X (i, false)) = X i := by
  change sumAlgEquiv R ι ι (rename ((Equiv.prodComm ι Bool).trans (Equiv.boolProdEquivSum ι))
    (X (i, false))) = X i
  rw [rename_X]
  exact sumAlgEquiv_X_inl R ι ι i

@[simp]
theorem orderedCoordinateAxesEquiv_vertical (i : ι) :
    orderedCoordinateAxesEquiv R ι (X (i, true)) = C (X i) := by
  change sumAlgEquiv R ι ι (rename ((Equiv.prodComm ι Bool).trans (Equiv.boolProdEquivSum ι))
    (X (i, true))) = C (X i)
  rw [rename_X]
  exact sumAlgEquiv_X_inr R ι ι i

theorem orderedCoordinateAxesEquiv_rename_vertical (a : V) :
    orderedCoordinateAxesEquiv R ι (rename (fun i : ι ↦ (i, true)) a) = C a := by
  let f := (orderedCoordinateAxesEquiv R ι).toRingHom.comp
    (rename (R := R) (fun i : ι ↦ (i, true))).toRingHom
  have h : f = C := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change orderedCoordinateAxesEquiv R ι (rename (fun i : ι ↦ (i, true)) (C r)) = C (C r)
      rw [rename_C]
      exact (orderedCoordinateAxesEquiv R ι).commutes r
    · intro i
      change orderedCoordinateAxesEquiv R ι (rename (fun i : ι ↦ (i, true)) (X i)) = C (X i)
      rw [rename_X, orderedCoordinateAxesEquiv_vertical]
  exact DFunLike.congr_fun h a

/-- With one assignment, the horizontal monomials are a basis over the
vertical coefficients. This covers both empty additional lists and one original point. -/
def uniqueSectionCoordinateAxesEquiv [Unique (κ → ι)] : A ≃ₐ[V] P where
  __ := ((uniqueSectionEquiv R ι κ).trans (orderedCoordinateAxesEquiv R ι)).toRingEquiv
  commutes' a := by
    change orderedCoordinateAxesEquiv R ι
      (restrict R ι κ default (originalCoordinates R ι κ (rename (fun i : ι ↦ (i, true)) a))) = C a
    rw [show restrict R ι κ default (originalCoordinates R ι κ (rename (fun i : ι ↦ (i, true)) a)) =
        rename (fun i : ι ↦ (i, true)) a from
      DFunLike.congr_fun (restrict_originalCoordinates R ι κ default) _]
    exact orderedCoordinateAxesEquiv_rename_vertical R ι a

/-- The horizontal monomial basis of a one-section polygraph. -/
def uniqueSectionHorizontalBasis [Unique (κ → ι)] : Module.Basis (ι →₀ ℕ) V A :=
  (basisMonomials ι V).map (uniqueSectionCoordinateAxesEquiv R ι κ).symm.toLinearEquiv

section CoordinateSubspaces

variable [DecidableEq ι]

def eraseHorizontalPolynomial (T : Finset ι) : P →ₐ[V] P :=
  aeval fun i ↦ if i ∈ T then 0 else X i

theorem orderedCoordinateAxesEquiv_eraseHorizontal (T : Finset ι) (a : B) :
    orderedCoordinateAxesEquiv R ι (eraseHorizontal R ι T a) =
      eraseHorizontalPolynomial R ι T (orderedCoordinateAxesEquiv R ι a) := by
  let f := (orderedCoordinateAxesEquiv R ι).toRingHom.comp (eraseHorizontal R ι T).toRingHom
  let g := (eraseHorizontalPolynomial R ι T).toRingHom.comp (orderedCoordinateAxesEquiv R ι).toRingHom
  have h : f = g := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change orderedCoordinateAxesEquiv R ι (eraseHorizontal R ι T (C r)) =
        eraseHorizontalPolynomial R ι T (orderedCoordinateAxesEquiv R ι (C r))
      rw [show eraseHorizontal R ι T (C r) = C r from (eraseHorizontal R ι T).commutes r]
      have hc : orderedCoordinateAxesEquiv R ι (C r) = C (C r) :=
        (orderedCoordinateAxesEquiv R ι).commutes r
      rw [hc]
      exact ((eraseHorizontalPolynomial R ι T).commutes (C r)).symm
    · rintro ⟨i, b⟩
      change orderedCoordinateAxesEquiv R ι (eraseHorizontal R ι T (X (i, b))) =
        eraseHorizontalPolynomial R ι T (orderedCoordinateAxesEquiv R ι (X (i, b)))
      cases b
      · rw [eraseHorizontal_horizontal, orderedCoordinateAxesEquiv_horizontal, eraseHorizontalPolynomial, aeval_X]
        split_ifs <;> simp
      · rw [eraseHorizontal_vertical, orderedCoordinateAxesEquiv_vertical]
        exact ((eraseHorizontalPolynomial R ι T).commutes (X i)).symm
  exact DFunLike.congr_fun h a

end CoordinateSubspaces

end QtSelection.Geometry.Polygraph
