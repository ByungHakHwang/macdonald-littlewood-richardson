import QtSelection.Geometry.MonomialChart.Atlas.AffineChartExteriorSectionRestriction
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartCanonicalActualCoefficient

/-!
# The two native exterior coefficient maps on a nested Ferrers chart
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open QtSelection.Algebra

universe u


variable (S : Type u) [CommRing S] (R : Type u) [CommRing R] [Algebra S R]

private def exteriorOfAlgebra (a : Algebra S R) (d : ℕ) : ModuleCat R :=
  letI := a
  ModuleCat.of R (⋀[R]^d (KaehlerDifferential S R))

private def algebraDifferentialWedge (a : Algebra S R) (d : ℕ) (c : Fin d → R) :
    exteriorOfAlgebra S R a d :=
  letI := a
  exteriorPower.ιMulti R d (fun i ↦ KaehlerDifferential.D S R (c i))

omit [Algebra S R] in
private theorem algebraDifferentialWedge_transport {a b : Algebra S R} (h : a = b)
    (d : ℕ) (c : Fin d → R) :
    (eqToHom (congrArg (fun t ↦ exteriorOfAlgebra S R t d) h))
      (algebraDifferentialWedge S R a d c) = algebraDifferentialWedge S R b d c := by
  subst b
  rfl

local notation "Ω" => CommRingCat.KaehlerDifferential (CommRingCat.ofHom (algebraMap S R))

/-- The Kähler module for the categorical structural map uses the same
native algebra as the Kähler module in the affine chart. -/
def affineNativeExteriorObjIso (d : ℕ) : (Ω).exteriorPower d ≅
    ModuleCat.of R (⋀[R]^d (KaehlerDifferential S R)) :=
  eqToIso (congrArg (fun t ↦ exteriorOfAlgebra S R t d) toAlgebra_algebraMap)

@[simp]
theorem affineNativeExteriorObjIso_mk_d (d : ℕ) (c : Fin d → R) :
    (affineNativeExteriorObjIso S R d).hom
      (ModuleCat.exteriorPower.mk (R := R) (M := Ω) (n := d)
        (fun i ↦ CommRingCat.KaehlerDifferential.d (f := CommRingCat.ofHom (algebraMap S R)) (c i))) =
    exteriorPower.ιMulti R d (fun i ↦ KaehlerDifferential.D S R (c i)) :=
  algebraDifferentialWedge_transport S R toAlgebra_algebraMap d c

variable {n : ℕ} (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} (n + 1))
  {T : Type u} [CommRing T] [Algebra S T]

local notation "C" => nestedChartRing S D E
local notation "d" => 2 * (n + 1)

omit [Algebra S R] in
/-- The formally étale coefficient map carries a differential wedge to the corresponding wedge. -/
theorem chartAffineOpenExteriorCoefficientMap_mk_d
    (f : C →ₐ[S] T) (hf : f.toRingHom.FormallyEtale) (c : Fin (d) → C) :
    chartAffineOpenExteriorCoefficientMap S D E f hf
      (exteriorPower.ιMulti C (d) (fun i ↦ KaehlerDifferential.D S C (c i))) =
    exteriorPower.ιMulti T (d) (fun i ↦ KaehlerDifferential.D S T (f (c i))) := by
  let : Algebra C T := f.toRingHom.toAlgebra
  let m := (chartRefinementKaehler S D E f hf).toLinearMap.restrictScalars C ∘ₗ
    TensorProduct.mk C T (KaehlerDifferential S C) 1
  change exteriorCoefficientMap (A := T) (d) m (exteriorPower.ιMulti C (d) _) = _
  rw [exteriorCoefficientMap_ιMulti]
  apply congrArg (fun a : Fin (d) → KaehlerDifferential S T ↦ exteriorPower.ιMulti T (d) a)
  exact funext (fun i ↦ (chartRefinementKaehler_tmul_d S D E f hf 1 (c i)).trans (one_smul _ _))

end QtSelection.Geometry.MonomialChart.Atlas
