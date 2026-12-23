import QtSelection.Geometry.Punctual.IsospectralTripleDimension
import QtSelection.Geometry.Punctual.OrderedTripleLocalGeometry
import QtSelection.Geometry.Punctual.SmoothStalkDepth

/-!
# Regularity of the actual ordered equations under Haiman flatness
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingTheory.Sequence

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

noncomputable section

set_option quotPrecheck false
set_option hygiene false
local notation "q" => 2 * (n + m)
local notation "I" => orderedUnionTripleChartIdeal K hn hm h c
local notation "a" => orderedUnionTripleChartEquation K hn hm h c
set_option hygiene true

variable (K : Type u) [Field K] [CharZero K] {n m : ℕ}
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

private theorem smooth_pullbackToBase {X Y B : Scheme.{u}} (f : X ⟶ B) (g : Y ⟶ B)
    [Smooth f] [Smooth g] : Smooth (pullback.snd f g ≫ g) := inferInstance

private theorem unionGraphAmbientToBase_smooth :
    Smooth (unionGraphAmbientToBase K hn hm h) := by
  have hIn : Smooth (inputPairToBase K hn hm) := by
    unfold inputPairToBase
    infer_instance
  exact smooth_pullbackToBase (inputPairToBase K hn hm) (ferrersToBase K h)

/-- The product of the three isospectral projections is flat when the
three actual isospectral projections are flat. -/
theorem isospectralTripleToAmbient_flat
    [Flat (isospectralToHilbert K hn)] [Flat (isospectralToHilbert K hm)]
    [Flat (isospectralToHilbert K h)] : Flat (isospectralTripleToAmbient K hn hm h) := by
  have hPair : Flat (isospectralPairToHilbert K hn hm) :=
    MorphismProperty.pullbackMap (P := @Flat) (f := isospectralToBase K hn)
      (g := isospectralToBase K hm) (inferInstance : Flat (isospectralToHilbert K hn))
      (inferInstance : Flat (isospectralToHilbert K hm)) rfl rfl
  let f := isospectralPairToBase K hn hm
  have hf : f = isospectralPairToHilbert K hn hm ≫ inputPairToBase K hn hm := by
    rw [inputPairToBase, isospectralPairToHilbert_fst_assoc]
    rfl
  exact MorphismProperty.pullbackMap (P := @Flat) (f := f) (g := isospectralToBase K h)
    hPair (inferInstance : Flat (isospectralToHilbert K h)) hf rfl

/-- The ambient ordered triple has Cohen–Macaulay stalks under flatness of
the three isospectral projections. -/
theorem isospectralTriple_stalk_depth_eq_ringKrullDim
    [Flat (isospectralToHilbert K hn)] [Flat (isospectralToHilbert K hm)]
    [Flat (isospectralToHilbert K h)] (x : isospectralTriple K hn hm h) :
    (IsLocalRing.depth (ModuleCat.of ((isospectralTriple K hn hm h).presheaf.stalk x)
      ((isospectralTriple K hn hm h).presheaf.stalk x)) : WithBot ℕ∞) =
        ringKrullDim ((isospectralTriple K hn hm h).presheaf.stalk x) := by
  let π := unionGraphAmbientToBase K hn hm h
  let : Smooth π := unionGraphAmbientToBase_smooth K hn hm h
  let : IsLocallyNoetherian (unionGraphAmbient K hn hm h) :=
    LocallyOfFiniteType.isLocallyNoetherian π
  let f := isospectralTripleToAmbient K hn hm h
  let : Flat f := isospectralTripleToAmbient_flat K hn hm h
  let : IsLocallyNoetherian (isospectralTriple K hn hm h) :=
    LocallyOfFiniteType.isLocallyNoetherian f
  exact stalk_depth_eq_ringKrullDim_of_flat_locallyQuasiFinite f x
    (stalk_depth_eq_ringKrullDim_of_smooth π (f x))

variable [IsAlgClosed K]
variable {A : Type u} [CommRing A] [Nontrivial A]
variable (c : Spec (CommRingCat.of A) ⟶ isospectralTriple K hn hm h) [IsOpenImmersion c]

include c in
private theorem ambient_affine_dim :
    ringKrullDim A = ((q + q : ℕ) : WithBot ℕ∞) := by
  rw [isospectralTripleAffineChart_ringKrullDim K hn hm h c]
  exact congrArg (fun d : ℕ ↦ (d : WithBot ℕ∞)) (by omega)

include c in
omit [IsAlgClosed K] [Nontrivial A] in
private theorem ambient_affine_localDepth
    [Flat (isospectralToHilbert K hn)] [Flat (isospectralToHilbert K hm)]
    [Flat (isospectralToHilbert K h)] (P : Ideal A) [P.IsPrime] :
    (IsLocalRing.depth (ModuleCat.of (Localization.AtPrime P) (Localization.AtPrime P)) : WithBot ℕ∞) =
      ringKrullDim (Localization.AtPrime P) := by
  let : Algebra K A := isospectralTripleAffineChartAlgebra K hn hm h c
  let : Algebra.FiniteType K A := isospectralTripleAffineChart_finiteType K hn hm h c
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  let : IsLocallyNoetherian (isospectralTriple K hn hm h) :=
    LocallyOfFiniteType.isLocallyNoetherian (isospectralTripleToBase K hn hm h)
  exact atPrime_depth_eq_ringKrullDim_of_openAffine c P
    (isospectralTriple_stalk_depth_eq_ringKrullDim K hn hm h (c ⟨P, ‹_›⟩))

/-- Every component of the actual ordered triple on a nonempty affine
ambient chart meets the disjoint-input open. -/
theorem orderedUnionTripleChartComponent_meetsDisjoint_actual
    (P : Ideal A) (hP : P ∈ (I).minimalPrimes) :
    ∃ x : (Spec (CommRingCat.of (A ⧸ P)) : Scheme),
      ((orderedUnionTripleChartComponentMap K hn hm h c P hP.le ≫
        orderedUnionTripleToAmbient K hn hm h) ≫
        pullback.fst (inputPairToBase K hn hm) (ferrersToBase K h)) x ∈ disjointPairOpen K hn hm := by
  let : IsDomain A := isospectralTripleAffineChart_isDomain K hn hm h c
  let : Algebra K A := isospectralTripleAffineChartAlgebra K hn hm h c
  let : Algebra.FiniteType K A := isospectralTripleAffineChart_finiteType K hn hm h c
  exact orderedUnionTripleChartComponent_meetsDisjoint K hn hm h c
    (ambient_affine_dim K hn hm h c) P hP

variable [Flat (isospectralToHilbert K hn)] [Flat (isospectralToHilbert K hm)]
variable [Flat (isospectralToHilbert K h)]

/-- Under Haiman flatness, the actual coordinate Koszul complex is exact in
positive degrees on each nonempty affine chart. -/
theorem orderedUnionTripleChartEquation_koszul_exactAt_succ_of_flat_projections (p : ℕ) :
    (QtSelection.Geometry.Koszul.complex (QtSelection.Geometry.Koszul.finEquations a)).ExactAt (p + 1) := by
  let : IsDomain A := isospectralTripleAffineChart_isDomain K hn hm h c
  let : Algebra K A := isospectralTripleAffineChartAlgebra K hn hm h c
  let : Algebra.FiniteType K A := isospectralTripleAffineChart_finiteType K hn hm h c
  exact orderedUnionTripleChartEquation_koszul_exactAt_succ K hn hm h c
    (ambient_affine_dim K hn hm h c).ge (ambient_affine_localDepth K hn hm h c) p

/-- Under Haiman flatness, the actual ordered quotient is Cohen–Macaulay
at every prime on each nonempty affine chart. -/
theorem orderedUnionTripleChartQuotient_localDepth_eq_ringKrullDim_of_flat_projections
    (Q : Ideal (A ⧸ I)) [Q.IsPrime] :
    (IsLocalRing.depth (ModuleCat.of (Localization.AtPrime Q) (Localization.AtPrime Q)) : WithBot ℕ∞) =
      ringKrullDim (Localization.AtPrime Q) := by
  let : IsDomain A := isospectralTripleAffineChart_isDomain K hn hm h c
  let : Algebra K A := isospectralTripleAffineChartAlgebra K hn hm h c
  let : Algebra.FiniteType K A := isospectralTripleAffineChart_finiteType K hn hm h c
  exact orderedUnionTripleChartQuotient_localDepth_eq_ringKrullDim K hn hm h c
    (ambient_affine_dim K hn hm h c).ge (ambient_affine_localDepth K hn hm h c) Q

end

end QtSelection.Geometry.MonomialChart.Atlas
