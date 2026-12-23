import QtSelection.Geometry.Canonical.ClosedQuotientCotangentBaseChange
import QtSelection.Geometry.Canonical.RelativeExteriorCotangentStalk
import QtSelection.Algebra.SplitComplexBaseChange

/-!
# Ambient determinant coefficients from an affine open to a closed quotient stalk
-/

noncomputable section

open AlgebraicGeometry CategoryTheory KaehlerDifferential Opposite
open QtSelection.Algebra
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

section Algebra

variable (K : Type u) {R S B D : Type u}
  [CommRing K] [CommRing R] [CommRing S] [CommRing B] [CommRing D]
  [Algebra K R] [Algebra K S]
  [Algebra R S] [Algebra R B] [Algebra S D] [Algebra B D] [Algebra R D]
  [IsScalarTower K R S] [IsScalarTower R B D] [IsScalarTower R S D]

/-- The ambient exterior determinant commutes with coefficient extension
through the two paths in a square of quotient maps. -/
theorem closedQuotientAmbientExteriorCoefficient (n : ℕ) (z : ⋀[R]^n Ω[R⁄K]) :
    exteriorCoefficientMap (A := D) n
        (closedQuotientCotangentSpaceCoefficient K (R := R) (B := B) (S := S) (D := D))
        (exteriorCoefficientMap (A := B) n (TensorProduct.mk R B Ω[R⁄K] 1) z) =
      exteriorCoefficientMap (A := D) n (TensorProduct.mk S D Ω[S⁄K] 1)
        (exteriorCoefficientMap (A := S) n (KaehlerDifferential.map K K R S) z) := by
  let f := exteriorCoefficientMap (A := D) n
    (closedQuotientCotangentSpaceCoefficient K (R := R) (B := B) (S := S) (D := D))
  let g := exteriorCoefficientMap (A := B) n (TensorProduct.mk R B Ω[R⁄K] 1)
  let h := exteriorCoefficientMap (A := D) n (TensorProduct.mk S D Ω[S⁄K] 1)
  let l := exteriorCoefficientMap (A := S) n (KaehlerDifferential.map K K R S)
  have he : f.restrictScalars R ∘ₗ g = h.restrictScalars R ∘ₗ l := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change f (g (exteriorPower.ιMulti R n v)) = h (l (exteriorPower.ιMulti R n v))
    simp only [f, g, h, l, exteriorCoefficientMap_ιMulti]
    apply congrArg (exteriorPower.ιMulti D n)
    funext q
    change closedQuotientCotangentSpaceCoefficient K ((1 : B) ⊗ₜ[R] v q) =
      (1 : D) ⊗ₜ[S] KaehlerDifferential.map K K R S (v q)
    rw [closedQuotientCotangentSpaceCoefficient_tmul, map_one]
  exact LinearMap.congr_fun he z

end Algebra

section Scheme

variable (K : Type u) [CommRing K] {X Y : Scheme.{u}} (i : X ⟶ Y)
  (f : Y ⟶ Spec (CommRingCat.of K)) (x : X)

local notation "Stk" => Y.presheaf.stalk (i x)
local notation "QuotStk" => X.presheaf.stalk x
local notation "aKS" => affineBaseStalkAlgebra K f (i x)
local notation "aSD" => (i.stalkMap x).hom.toAlgebra

/-- The ambient determinant germ, viewed with coefficients in the
actual source local ring. -/
def closedQuotientAmbientDeterminantStalkMap (n : ℕ) :
    letI : Algebra K Stk := aKS
    letI : Algebra Stk QuotStk := aSD
    schemeModuleStalk (relativeExteriorCotangentSheaf K f n) (i x) →ₗ[Stk]
      (⋀[QuotStk]^n (QuotStk ⊗[Stk] Ω[Stk⁄K])) := by
  let _ : Algebra K Stk := aKS
  let _ : Algebra Stk QuotStk := aSD
  exact exteriorCoefficientMap (A := QuotStk) n (TensorProduct.mk Stk QuotStk Ω[Stk⁄K] 1) ∘ₗ
    (relativeExteriorCotangentStalkEquiv K f n (i x)).toLinearMap

variable {U : Y.Opens} (hx : i x ∈ U)

local notation "Sec" => Γ(Y, U)
local notation "QuotSec" => Γ(X, i ⁻¹ᵁ U)
local notation "aKR" => ((affineBaseSections K f).app (op U)).hom.toAlgebra
local notation "aRS" => (Y.presheaf.germ U (i x) hx).hom.toAlgebra
local notation "aRB" => (i.app U).hom.toAlgebra
local notation "aBD" => (X.presheaf.germ (i ⁻¹ᵁ U) x hx).hom.toAlgebra
local notation "aRD" => ((i.app U) ≫ X.presheaf.germ (i ⁻¹ᵁ U) x hx).hom.toAlgebra

/-- The two paths of native affine and stalk algebras are scalar towers
for the same action of the original section ring on the source stalk. -/
theorem closedQuotientAmbientStalkScalarTowers :
    letI : Algebra Sec Stk := aRS
    letI : Algebra Sec QuotSec := aRB
    letI : Algebra Stk QuotStk := aSD
    letI : Algebra QuotSec QuotStk := aBD
    letI : Algebra Sec QuotStk := aRD
    IsScalarTower Sec QuotSec QuotStk ∧ IsScalarTower Sec Stk QuotStk := by
  let _ : Algebra Sec Stk := aRS
  let _ : Algebra Sec QuotSec := aRB
  let _ : Algebra Stk QuotStk := aSD
  let _ : Algebra QuotSec QuotStk := aBD
  let _ : Algebra Sec QuotStk := aRD
  have h : algebraMap Sec QuotStk = (algebraMap Stk QuotStk).comp (algebraMap Sec Stk) :=
    congrArg CommRingCat.Hom.hom (i.germ_stalkMap U x hx).symm
  exact ⟨IsScalarTower.of_algebraMap_eq' rfl, IsScalarTower.of_algebraMap_eq' h⟩

local notation "E" => relativeExteriorCotangentPresheaf K f
local notation "L" => relativeExteriorCotangentSheaf K f

private theorem relativeExteriorCotangentStalkGerm_eq_coefficient (n : ℕ) (z : (E n).obj (op U)) :
    letI : Algebra K Sec := aKR
    letI : Algebra K Stk := aKS
    letI : Algebra Sec Stk := aRS
    letI : IsScalarTower K Sec Stk := isScalarTower_affineBaseSections_stalk K f (i x) U hx
    relativeExteriorCotangentStalkGerm K f (i x) n U hx z =
      exteriorCoefficientMap (A := Stk) n (KaehlerDifferential.map K K Sec Stk) z := by
  let _ : Algebra K Sec := aKR
  let _ : Algebra K Stk := aKS
  let _ : Algebra Sec Stk := aRS
  let _ : IsScalarTower K Sec Stk := isScalarTower_affineBaseSections_stalk K f (i x) U hx
  let g := relativeExteriorCotangentStalkGerm K f (i x) n U hx
  let h := exteriorCoefficientMap (A := Stk) n (KaehlerDifferential.map K K Sec Stk)
  have he : g.hom = h := by
    apply exteriorPower.linearMap_ext (R := Sec)
    apply AlternatingMap.ext
    intro v
    change exteriorModuleRestrict (Y.presheaf.germ U (i x) hx)
        (relativeCotangentStalkGerm K f (i x) U hx) n
        (ModuleCat.exteriorPower.mk (R := Sec) (M := (relativeCotangentPresheaf K f).obj (op U)) v) =
      exteriorCoefficientMap (A := Stk) n (KaehlerDifferential.map K K Sec Stk) (exteriorPower.ιMulti Sec n v)
    rw [exteriorModuleRestrict_mk, exteriorCoefficientMap_ιMulti]
    rfl
  exact LinearMap.congr_fun he z

/-- Extending the native affine ambient determinant to quotient coefficients
and then taking the stalk gives the intrinsic determinant germ in quotient
coefficients. -/
theorem closedQuotientAmbientDeterminantStalkMap_affineGerm
    (n : ℕ) (hU : IsAffineOpen U) (s : Γ(L n, U)) :
    letI : Algebra K Sec := aKR
    letI : Algebra K Stk := aKS
    letI : Algebra Sec Stk := aRS
    letI : Algebra Sec QuotSec := aRB
    letI : Algebra Stk QuotStk := aSD
    letI : Algebra QuotSec QuotStk := aBD
    letI : Algebra Sec QuotStk := aRD
    letI : IsScalarTower K Sec Stk := isScalarTower_affineBaseSections_stalk K f (i x) U hx
    letI : IsScalarTower Sec QuotSec QuotStk := (closedQuotientAmbientStalkScalarTowers i x hx).1
    letI : IsScalarTower Sec Stk QuotStk := (closedQuotientAmbientStalkScalarTowers i x hx).2
    exteriorCoefficientMap (A := QuotStk) n
        (closedQuotientCotangentSpaceCoefficient K (R := Sec) (B := QuotSec) (S := Stk) (D := QuotStk))
        (exteriorCoefficientMap (A := QuotSec) n (TensorProduct.mk Sec QuotSec Ω[Sec⁄K] 1)
          ((relativeExteriorCotangentSectionsEquiv K f n hU).symm s)) =
      closedQuotientAmbientDeterminantStalkMap K i f x n (schemeModuleStalkGerm (L n) (i x) U hx s) := by
  let _ : Algebra K Sec := aKR
  let _ : Algebra K Stk := aKS
  let _ : Algebra Sec Stk := aRS
  let _ : Algebra Sec QuotSec := aRB
  let _ : Algebra Stk QuotStk := aSD
  let _ : Algebra QuotSec QuotStk := aBD
  let _ : Algebra Sec QuotStk := aRD
  let _ : IsScalarTower K Sec Stk := isScalarTower_affineBaseSections_stalk K f (i x) U hx
  let _ : IsScalarTower Sec QuotSec QuotStk := (closedQuotientAmbientStalkScalarTowers i x hx).1
  let _ : IsScalarTower Sec Stk QuotStk := (closedQuotientAmbientStalkScalarTowers i x hx).2
  let z := (relativeExteriorCotangentSectionsEquiv K f n hU).symm s
  let t := exteriorCoefficientMap (A := QuotStk) n (TensorProduct.mk Stk QuotStk Ω[Stk⁄K] 1)
  let w := relativeExteriorCotangentStalkEquiv K f n (i x)
  let g := schemeModuleStalkGerm (L n) (i x) U hx
  have hz : relativeExteriorCotangentSectionsEquiv K f n hU z = s := LinearEquiv.apply_symm_apply _ _
  have hw : w (g s) = exteriorCoefficientMap (A := Stk) n (KaehlerDifferential.map K K Sec Stk) z :=
    (congrArg (fun q : Γ(L n, U) ↦ w (g q)) hz.symm).trans
      ((relativeExteriorCotangentStalkEquiv_germ K f n (i x) hU hx z).trans
        (relativeExteriorCotangentStalkGerm_eq_coefficient K i f x hx n z))
  exact (closedQuotientAmbientExteriorCoefficient K (R := Sec) (B := QuotSec) (S := Stk) (D := QuotStk) n z).trans
    (congrArg t hw.symm)

end Scheme

end QtSelection.Geometry.Canonical
