import QtSelection.Geometry.Character.GraphClosureEmptyMatchingOriginalPointScale
import QtSelection.Geometry.Character.GraphClosureEmptyOriginalAmbientLocalTorus
import QtSelection.Geometry.Character.GraphClosureEmptySameFerrersIdeal

/-!
# The weighted sign frame on the coincident Ferrers chart
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Algebra.TensorProduct
open QtSelection.Geometry.Canonical

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable

universe u

set_option quotPrecheck false

variable (K : Type u) [Field K] [CharZero K] {n : ℕ} (D : FerrersIndex.{u} n) (hn : 0 < n)
  (a b : Kˣ) {W X : Scheme.{u}} (e : W ≅ emptyInputOrderedMatching K hn)
  (eX : X ≅ emptyInputGraphAmbient K hn) (p : W ⟶ X)
  (hp : p ≫ eX.hom = emptyInputMatchingToNormalizedAmbient K hn e)
  (ev : CoordinateRing K (ferrersWords D) →ₐ[K] K)
  (hFix : ev.comp (chartScaleEquiv (w := ferrersWords D) a b).toAlgHom = ev)

local notation "A" => CoordinateRing K (ferrersWords D)
local notation "R" => PairRing K D D
local instance : CommRing R :=
  @Algebra.TensorProduct.instCommRing K A A inferInstance inferInstance inferInstance inferInstance inferInstance
local notation "c" => emptyInputHilbertSameFerrersPairChart K D hn
local notation "c₀" => emptyInputOriginalSameFerrersPairChart K D hn eX
local notation "U" => (c₀).opensRange
local notation "y" => emptyInputOriginalSameFerrersPairPoint K D hn eX ev
local notation "B" => X.presheaf.stalk (y)
local notation "Y" => emptyInputMatchingOriginalSignSheaf K hn e eX p hp
local notation "η" => eX ≪≫ emptyInputGraphAmbientTorusIso K hn a b ≪≫ eX.symm
local notation "hx" => emptyInputOriginalSameFerrersPairPoint_torus K D hn eX a b ev hFix
local notation "σ" => emptyInputSameFerrersPairScale K D a b
local notation "ε" => graphAmbientCoefficientEquiv (c₀)
local notation "germ" => X.presheaf.germ (U) (y) (Fact.out : (y) ∈ (U))

omit [CharZero K] in
private theorem emptyInputSameFerrersPairScale_left_ring :
    (σ).toRingHom.comp (includeLeftRingHom («R» := K) : A →+* R) =
      (includeLeftRingHom («R» := K) : A →+* R).comp (chartScale K (ferrersWords D) a b).toRingHom :=
  congrArg AlgHom.toRingHom (emptyInputSameFerrersPairScale_left K D a b)

omit [CharZero K] in
private theorem emptyInputSameFerrersPairScale_right_ring :
    (σ).toRingHom.comp (includeRight («R» := K) : A →ₐ[K] R).toRingHom =
      (includeRight («R» := K) : A →ₐ[K] R).toRingHom.comp (chartScale K (ferrersWords D) a b).toRingHom :=
  congrArg AlgHom.toRingHom (emptyInputSameFerrersPairScale_right K D a b)

local notation "hD" => emptyInputSameFerrersPairScale_left_ring K D a b
local notation "hL" => emptyInputSameFerrersPairScale_right_ring K D a b

/-- The sign stalk of the actual matching over the original Hilbert triple. -/
abbrev emptyInputMatchingOriginalSameFerrersPointSignModule : ModuleCat.{u} (B) :=
  schemeModuleStalk (Y) (y)

local notation "M" => emptyInputMatchingOriginalSameFerrersPointSignModule K D hn e eX p hp ev

/-- The actual fixed-point action on the original Hilbert local ring. -/
abbrev emptyInputOriginalSameFerrersPointRingScale : (B) ≃+* (B) :=
  (fixedPointStalkIso (η) (y) (hx)).commRingCatIsoToRingEquiv

local notation "β" => emptyInputOriginalSameFerrersPointRingScale K D hn a b eX ev hFix

/-- The chart coefficient map into the actual original Hilbert local ring. -/
def emptyInputOriginalSameFerrersPointGerm : R →+* (B) :=
  (germ).hom.comp (ε).symm.toRingHom

local notation "j" => emptyInputOriginalSameFerrersPointGerm K D hn eX ev
local notation "kerμ" => RingHom.ker (lmul' K : R →ₐ[K] A).toRingHom

/-- The cyclic sign module is cut out by the local extension of the literal
diagonal tensor-multiplication ideal. -/
abbrev emptyInputOriginalSameFerrersPointIdeal : Ideal (B) := (kerμ).map (j)

local notation "J" => emptyInputOriginalSameFerrersPointIdeal K D hn eX ev
local notation "w" => algebraMap K R (emptyInputDeterminantWeight K D a b)

/-- The same-scale action on the actual original sign stalk uses the two
distinct tensor factor inclusions, even on coincident Ferrers diagrams. -/
def emptyInputMatchingOriginalSameFerrersPointSignScale :
    (M) ⟶ (ModuleCat.restrictScalars (β).toRingHom).obj (M) :=
  @emptyInputMatchingOriginalPointSignScale K _ _ n hn a b W X e eX p D D R _ _
    leftAlgebra rightAlgebra (by infer_instance) right_isScalarTower
    (inferInstance : IsOpenImmersion (c)) hp (σ).toRingHom (hD) (hL)
    (y) (emptyInputOriginalSameFerrersPairPoint_mem K D hn eX ev) (hx)

local notation "g" => emptyInputMatchingOriginalSameFerrersPointSignScale K D hn a b e eX p hp ev hFix

/-- The actual matching sign stalk is a cyclic module over the diagonal
local ring, with multiplier given by the product of the Ferrers monomials. -/
theorem exists_emptyInputMatchingOriginalSameFerrersPointSignScale_frame_of_flat_of_socle
    [IsAlgClosed K] [hFlat : Flat (isospectralToHilbert K hn)]
    (hSocle : punctualOrderedFiberSocleOne K) :
    ∃ i : ((B) ⧸ J) ≃ₗ[(B)] (M), ((g) (i 1) : (M)) = (j) (w) • i 1 := by
  let s := (Units.mk0 (n.factorial : K)
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))).map (algebraMap K R).toMonoidHom
  have hs : (s : R) = (n.factorial : R) := map_natCast (algebraMap K R) _
  have hFrame := @exists_emptyInputMatchingOriginalPointSignScale_frame_of_flat_of_socle K _ _ n hn a b W X
    e eX p D D R _ _ leftAlgebra rightAlgebra (by infer_instance) right_isScalarTower
    (inferInstance : IsOpenImmersion (c)) hp (σ).toRingHom (hD) (hL)
    (y) (emptyInputOriginalSameFerrersPairPoint_mem K D hn eX ev) (hx) _ hFlat hSocle s hs
  let J₀ := @emptyInputMatchingOriginalCoefficientIdeal K _ n D D R _ _
    leftAlgebra rightAlgebra (by infer_instance) right_isScalarTower
  have hIdeal : J₀ = (kerμ) :=
    emptyInputSameFerrersPair_containmentIdeal_eq_ker K D hn
  have hJ : (J₀.comap (ε).toRingHom).map (germ).hom = J := by
    calc
      _ = ((kerμ).comap (ε).toRingHom).map (germ).hom :=
        congrArg (fun I : Ideal R ↦ (I.comap (ε).toRingHom).map (germ).hom) hIdeal
      _ = ((kerμ).map (ε).symm.toRingHom).map (germ).hom :=
        congrArg (Ideal.map (germ).hom) (Ideal.map_symm (I := (kerμ)) (ε)).symm
      _ = (J) := Ideal.map_map (ε).symm.toRingHom (germ).hom
  have hFrame' : ∃ i : ((B) ⧸ (J₀.comap (ε).toRingHom).map (germ).hom) ≃ₗ[(B)] (M),
      ((g) (i 1) : (M)) = (j) (w) • i 1 := hFrame
  rw [hJ] at hFrame'
  exact hFrame'

end QtSelection.Geometry.Character
