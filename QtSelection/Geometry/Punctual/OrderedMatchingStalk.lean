import QtSelection.Geometry.Punctual.GraphMatchingChartSections
import QtSelection.Geometry.Punctual.LocalizedSignGraphClosure
import QtSelection.Geometry.Punctual.OrderedMatchingSignEigenspace
import QtSelection.Geometry.Punctual.MatchingSignLocalization
import QtSelection.Geometry.Punctual.MatchingPushforwardStalk
import QtSelection.Geometry.Punctual.PushforwardStalkNaturality

/-!
# The sign summand in the actual affine matching pushforward stalk
-/

noncomputable section

open scoped TensorProduct
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable Character

universe u v w

set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
set_option hygiene false
local notation "c" => hilbertChartTriple K D E L R hn hm h
local notation "ρ" => orderedUnionTripleToAmbient K hn hm h
local notation "Z" => pullback c ρ
local notation "f" => pullback.fst c ρ
local notation "A" => orderedChartFiberRing K D R
local notation "B" => orderedChartFiberRing K E R
local notation "U" => A ⊗[R] B
local notation "I" => orderedChartMatchingIdeal K D E L R
local notation "P" => p.asIdeal.primeCompl
local notation "T" => Localization.AtPrime p.asIdeal
local notation "A₁" => orderedChartFiberRing K D T
local notation "B₁" => orderedChartFiberRing K E T
local notation "U₁" => A₁ ⊗[T] B₁
local notation "I₁" => orderedChartMatchingIdeal K D E L T
set_option hygiene true

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] {n m : ℕ}
variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (L : FerrersIndex.{u} (n + m))
variable (R : Type u) [CommRing R] [Algebra K R]
variable [Algebra (CoordinateRing K (ferrersWords D)) R]
variable [Algebra (CoordinateRing K (ferrersWords E)) R]
variable [Algebra (CoordinateRing K (ferrersWords L)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords E)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords L)) R]
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)
variable (p : PrimeSpectrum R)

local instance nativeMatchingStalkInputRing : CommRing U :=
  @Algebra.TensorProduct.instCommRing R A B inferInstance inferInstance inferInstance
    inferInstance inferInstance
local instance nativeMatchingStalkInputAlgebra : Algebra R U :=
  Algebra.TensorProduct.leftAlgebra (R := R) (S := R) («A» := A) («B» := B)
local instance nativeMatchingStalkLocRing : CommRing U₁ :=
  @Algebra.TensorProduct.instCommRing T A₁ B₁ inferInstance inferInstance inferInstance
    inferInstance inferInstance
local instance nativeMatchingStalkLocAlgebra : Algebra T U₁ :=
  Algebra.TensorProduct.leftAlgebra (R := T) (S := T) («A» := A₁) («B» := B₁)

/-- The stalk of the actual matching structure sheaf pushed to the Hilbert chart. -/
abbrev orderedMatchingChartPushforwardStalk : CommRingCat.{u} :=
  ((f).base _* (Z).presheaf).stalk (p : Spec (CommRingCat.of R))

local notation "Stalk" => orderedMatchingChartPushforwardStalk K D E L R hn hm h p

/-- The coefficient localization acts through the native map of structure
presheaves at the base point. -/
@[instance_reducible]
def orderedMatchingChartPushforwardStalkAlgebra : Algebra T Stalk :=
  ((Spec.stalkIso (CommRingCat.of R) p).inv ≫
    (TopCat.Presheaf.stalkFunctor (X := (Spec (CommRingCat.of R)).carrier) CommRingCat p).map (f).c).hom.toAlgebra

local instance nativeMatchingPushforwardStalkAlg : Algebra T Stalk :=
  orderedMatchingChartPushforwardStalkAlgebra K D E L R hn hm h p

/-- The actual matching pushforward stalk is the localized ordered input
tensor algebra modulo the actual localized matching ideal, over the base stalk. -/
def orderedMatchingChartPushforwardStalkAlgEquiv : Stalk ≃ₐ[T] (U₁ ⧸ I₁) := by
  let e := orderedUnionTripleOverHilbertChartMatchingSpecIso K D E L R hn hm h
  let f₀ := Spec.algebraMap R (U ⧸ I)
  have hInv : e.inv ≫ f = f₀ :=
    orderedUnionTripleOverHilbertChartMatchingSpecIso_inv_fst K D E L R hn hm h
  have hF : e.hom ≫ f₀ = f := by rw [← hInv, Iso.hom_inv_id_assoc]
  let e0 := Punctual.pushforwardStalkIsoOfSourceIso e f f₀ hF (p : Spec (CommRingCat.of R))
  let S := CommRingCat.of (U ⧸ I)
  let Q := Punctual.affinePushforwardStalk (CommRingCat.of R) S p
  let : Algebra T Q := Punctual.affinePushforwardStalkAtPrimeAlgebra (CommRingCat.of R) S p
  let eNative : Stalk ≃ₐ[T] Q :=
    { __ := e0.commRingCatIsoToRingEquiv
      commutes' := by
        intro r
        let F := TopCat.Presheaf.stalkFunctor (X := (Spec (CommRingCat.of R)).carrier) CommRingCat p
        change (((Spec.stalkIso (CommRingCat.of R) p).inv ≫ F.map (f).c) ≫ e0.hom) r =
          ((Spec.stalkIso (CommRingCat.of R) p).inv ≫ F.map f₀.c) r
        have hComp : F.map (f).c ≫ e0.hom = F.map f₀.c :=
          Punctual.pushforwardStalkIsoOfSourceIso_c e f f₀ hF (p : Spec (CommRingCat.of R))
        rw [Category.assoc, hComp]
        rfl }
  let e1 := Punctual.affinePushforwardStalkAtPrimeEquiv (CommRingCat.of R) S p
  let e2 := Punctual.localizedIdealQuotientEquivOverLocalization R U P I
  let e3 := orderedInputLocalizationEquiv K D E R P
  let IA := (I).map (algebraMap U (Localization (Algebra.algebraMapSubmonoid U P)))
  have hI : IA = (I₁).map e3.toRingHom := orderedChartMatchingIdeal_map_localization K D E L R P
  let e4 := Ideal.quotientEquivAlg I₁ IA e3 hI
  exact eNative.trans (e1.trans (e2.trans e4.symm))

local notation "eSt" => orderedMatchingChartPushforwardStalkAlgEquiv K D E L R hn hm h p

/-- The actual matching pushforward stalk's sign submodule for the two independent block actions. -/
def orderedMatchingChartPushforwardStalkSignSpace : Submodule T Stalk :=
  (orderedChartMatchingQuotientSignSpace K D E L T hn hm).comap (eSt).toLinearMap

variable [Flat (isospectralToHilbert K hn)] [Flat (isospectralToHilbert K hm)]
variable [Flat (isospectralToHilbert K h)]

end QtSelection.Geometry.MonomialChart.Atlas
