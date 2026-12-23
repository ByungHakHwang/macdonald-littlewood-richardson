import QtSelection.Geometry.Cohomology.SchemeOrderedCechHorizontalCohomology
import QtSelection.Geometry.Canonical.ProjectiveLinearDerivedTrace

/-!
# Derived global sections from concentrated Čech totals

A cochain complex of quasi-coherent sheaves whose cohomology is concentrated in one
degree computes the derived sections of that cohomology sheaf by its ordered Čech total.
The degree-zero comparison with ordinary global sections is natural over the base ring.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HomologicalComplex Scheme.Modules
open Stacks.CategoryTheory.CechComplex
open QtSelection.Geometry.Cohomology.IncreasingCech

namespace QtSelection.Geometry.Cohomology

universe u

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
  (U : X.OrderedAffineCover)

local notation "c" => ComplexShape.up ℤ
local notation "F" => orderedSchemeCechIntFunctor f U.U

/-- Extension of the Čech complex to integer degrees retains the natural augmentation iso in
degree zero. -/
def orderedSchemeCechIntGlobalSectionsIso :
    F ⋙ homologyFunctor (ModuleCat.{u} R) c 0 ≅ schemeLinearSections f ⊤ := by
  let J := orderedSchemeCechFunctor f U.U
  let e := ComplexShape.embeddingUpIntGE 0
  let h : e.f 0 = (0 : ℤ) := by simp [e, ComplexShape.embeddingUpIntGE]
  let i : F ⋙ homologyFunctor (ModuleCat.{u} R) c 0 ≅
      J ⋙ homologyFunctor (ModuleCat.{u} R) (.up ℕ) 0 :=
    NatIso.ofComponents (fun M ↦ (J.obj M).extendHomologyIso e h) fun {M N} g ↦
      extendHomologyIso_hom_naturality (φ := J.map g) e h
  exact i ≪≫ linearCechDegreeZeroIsoOfAffineCover f U ≪≫
    eqToIso (congrArg (schemeLinearSections f) U.iSup_eq_top)

variable (hInter : ∀ p (x : IncreasingCech.Index U.ι p), IsAffineOpen (inter U.U x.val))

/-- In a nonnegative degree of a finite affine-intersection cover, the integer-indexed ordered
Čech complex computes the base-linear right-derived global sections. -/
def orderedSchemeCechIntLinearDerivedIso (M : X.Modules) [M.IsQuasicoherent] (q : ℕ) :
    ((F).obj M).homology (q : ℤ) ≅ ((schemeLinearSections f ⊤).rightDerived q).obj M :=
  orderedSchemeCechIntHomologyIso f U.U M q ≪≫
    linearCechDerivedIso f U.U M (linearCechDegreeZeroIsoOfAffineCover f U) hInter q ≪≫
    eqToIso (by rw [U.iSup_eq_top])

/-- The Čech total of a complex concentrated in cohomology degree `p` computes
the base-linear derived global sections of that cohomology sheaf. -/
def orderedSchemeCechTotalLinearDerivedIsoOfConcentrated
    (K : CochainComplex X.Modules ℤ) (p : ℤ) (q : ℕ)
    (hTerm : ∀ i, (K.X i).IsQuasicoherent)
    (hHp : (K.homology p).IsQuasicoherent)
    (hK : ∀ i, i ≠ p → IsZero (K.homology i)) :
    (orderedSchemeCechTotal f U.U K).homology ((q : ℤ) + p) ≅
      ((schemeLinearSections f ⊤).rightDerived q).obj (K.homology p) := by
  let _ : (K.homology p).IsQuasicoherent := hHp
  exact orderedSchemeCechTotalHomologyIsoOfConcentrated f U.U hInter K p ((q : ℤ) + p) hTerm hHp hK ≪≫
    eqToIso (by rw [show (q : ℤ) + p - p = q by omega]) ≪≫
    orderedSchemeCechIntLinearDerivedIso f U hInter (K.homology p) q

/-- In total degree `p`, the comparison yields ordinary base-linear global sections. -/
def orderedSchemeCechTotalGlobalSectionsIsoOfConcentrated
    (K : CochainComplex X.Modules ℤ) (p : ℤ) (hTerm : ∀ i, (K.X i).IsQuasicoherent)
    (hHp : (K.homology p).IsQuasicoherent)
    (hK : ∀ i, i ≠ p → IsZero (K.homology i)) :
    (orderedSchemeCechTotal f U.U K).homology p ≅ (schemeLinearSections f ⊤).obj (K.homology p) :=
  orderedSchemeCechTotalHomologyIsoOfConcentrated f U.U hInter K p p hTerm hHp hK ≪≫
    eqToIso (by
      change ((F).obj (K.homology p)).homology (p - p) =
        ((F).obj (K.homology p)).homology (0 : ℤ)
      rw [sub_self]) ≪≫
    (orderedSchemeCechIntGlobalSectionsIso f U).app (K.homology p)

end QtSelection.Geometry.Cohomology
