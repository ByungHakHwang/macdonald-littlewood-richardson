import QtSelection.Geometry.Canonical.SchemeModuleAffineOpenDualStalk

/-!
# Native points in an affine open
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false

variable {X : Scheme.{u}} {U : X.Opens}

local notation "SecRing" => Γ(X, U)

/-- Scalars act on the stalk through the ring germ of the open. -/
abbrev schemeModuleOpenPointStalkAlgebra (x : X) (hx : x ∈ U) : Algebra SecRing (X.presheaf.stalk x) :=
  X.presheaf.algebra_section_stalk ⟨x, hx⟩

variable (x : X) [hxU : Fact (x ∈ U)]
local notation "StalkRing" => X.presheaf.stalk x
local notation "hx" => (Fact.out : x ∈ U)
local instance schemeModuleOpenPointAlgebra : Algebra SecRing StalkRing :=
  schemeModuleOpenPointStalkAlgebra x hx
local notation "E" => ModuleCat.extendScalars (algebraMap SecRing StalkRing)
local notation "G" => schemeModuleSectionsOnOpen U

variable (M : X.Modules)

local instance schemeModuleOpenPointModule : Module SecRing (schemeModuleStalk M x) := Module.compHom _ (algebraMap SecRing StalkRing)
local instance schemeModuleOpenPointIsScalarTower : IsScalarTower SecRing StalkRing (schemeModuleStalk M x) := IsScalarTower.of_compHom _ _ _

/-- The germ of a module section is linear over the ring of the open. -/
def schemeModuleOpenPointGerm : Γ(M, U) →ₗ[SecRing] schemeModuleStalk M x :=
  { toFun := schemeModuleStalkGerm M x U hx
    map_add' := fun a b ↦ map_add (schemeModuleStalkGerm M x U hx) a b
    map_smul' := fun r m ↦ schemeModuleStalk_germ_smul M x U hx r m }

/-- At any point of an affine open, the actual germ extends scalars
from the section module to the ambient stalk. -/
theorem schemeModuleAffineOpenPointGerm_isBaseChange (hU : IsAffineOpen U) [M.IsQuasicoherent] :
    IsBaseChange StalkRing (schemeModuleOpenPointGerm (U := U) x M) := by
  let y := hU.primeIdealOf ⟨x, hx⟩
  have h : hU.fromSpec y = x := hU.fromSpec_primeIdealOf ⟨x, hx⟩
  clear_value y
  subst x
  exact schemeModuleAffineOpenGerm_isBaseChange hU y M

/-- The native affine point comparison with the section module. -/
def schemeModuleAffineOpenPointStalkIso (hU : IsAffineOpen U) [M.IsQuasicoherent] :
    (E).obj ((G).obj M) ≅ schemeModuleStalk M x :=
  (schemeModuleAffineOpenPointGerm_isBaseChange x M hU).equiv.toModuleIso

/-- The point comparison sends a pure tensor to its scalar times the
literal germ. -/
theorem schemeModuleAffineOpenPointStalkIso_hom_tmul (hU : IsAffineOpen U) [M.IsQuasicoherent]
    (r : StalkRing) (m : Γ(M, U)) :
    (schemeModuleAffineOpenPointStalkIso x M hU).hom (r ⊗ₜ[SecRing] m) =
      r • schemeModuleStalkGerm M x U hx m :=
  (schemeModuleAffineOpenPointGerm_isBaseChange x M hU).equiv_tmul r m

/-- This point-based comparison specializes to the comparison indexed by
the affine chart spectrum. -/
theorem schemeModuleAffineOpenPointStalkIso_fromSpec (hU : IsAffineOpen U) [M.IsQuasicoherent]
    (y : PrimeSpectrum Γ(X, U)) :
    letI : Fact (hU.fromSpec y ∈ U) := ⟨schemeModuleAffineOpenStalkPointMem hU y⟩
    schemeModuleAffineOpenPointStalkIso (hU.fromSpec y) M hU =
      schemeModuleAffineOpenStalkIso hU y M := by
  let _ : Fact (hU.fromSpec y ∈ U) := ⟨schemeModuleAffineOpenStalkPointMem hU y⟩
  apply Iso.ext
  apply ModuleCat.hom_ext
  let S := X.presheaf.stalk (hU.fromSpec y)
  let _ : Algebra SecRing S := schemeModuleAffineOpenStalkAlgebra hU y
  let _ : Module SecRing (schemeModuleStalk M (hU.fromSpec y)) := Module.compHom _ (algebraMap SecRing S)
  let _ : IsScalarTower SecRing S (schemeModuleStalk M (hU.fromSpec y)) := IsScalarTower.of_compHom _ _ _
  apply TensorProduct.AlgebraTensorModule.ext (R := SecRing) (A := S) (M := S) (N := Γ(M, U))
    (P := schemeModuleStalk M (hU.fromSpec y))
  intro r m
  exact (schemeModuleAffineOpenPointStalkIso_hom_tmul (hU.fromSpec y) M hU r m).trans (schemeModuleAffineOpenStalkComparison_tmul hU y M r m).symm

/-- Extend the affine line frame to the literal stalk at an arbitrary point. -/
def schemeModuleAffineOpenPointFrame (hU : IsAffineOpen U) [M.IsQuasicoherent]
    (v : Γ(M, U) ≃ₗ[SecRing] SecRing) : schemeModuleStalk M x ≃ₗ[StalkRing] StalkRing :=
  (schemeModuleAffineOpenPointStalkIso x M hU).toLinearEquiv.symm.trans
    (((E).mapIso v.toModuleIso).toLinearEquiv.trans
      (TensorProduct.AlgebraTensorModule.rid SecRing StalkRing StalkRing))

theorem schemeModuleAffineOpenPointFrame_fromSpec (hU : IsAffineOpen U) [M.IsQuasicoherent]
    (y : PrimeSpectrum Γ(X, U)) (v : Γ(M, U) ≃ₗ[SecRing] SecRing) :
    letI : Fact (hU.fromSpec y ∈ U) := ⟨schemeModuleAffineOpenStalkPointMem hU y⟩
    schemeModuleAffineOpenPointFrame (hU.fromSpec y) M hU v =
      schemeModuleAffineOpenStalkFrame hU y M v := by
  let _ : Fact (hU.fromSpec y ∈ U) := ⟨schemeModuleAffineOpenStalkPointMem hU y⟩
  unfold schemeModuleAffineOpenPointFrame schemeModuleAffineOpenStalkFrame
  rw [schemeModuleAffineOpenPointStalkIso_fromSpec]

end QtSelection.Geometry.Canonical
