import QtSelection.Algebra.SplitExactBaseChange
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.AdaptedExactComplex
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.AdaptedFrameBaseChange
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ParabolicGaugeQuotient
import Mathlib.LinearAlgebra.Dual.BaseChange

/-!
# Coefficient change of the adapted nested tangent complex
-/

noncomputable section

open scoped Matrix TensorProduct

namespace QtSelection.Geometry.NestedCommutator

set_option backward.isDefEq.respectTransparency false

open Matrix MonomialChart MonomialChart.Representable
open QuadraticChart (Plane)

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

private def coefficientLinearMap {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] [Module S N] [IsScalarTower R S N]
    (g : M →ₛₗ[algebraMap R S] N) : M →ₗ[R] N where
  toFun := g
  map_add' := g.map_add
  map_smul' r x := by
    change g (r • x) = r • g x
    rw [map_smulₛₗ, algebraMap_smul]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "Par[" A "]" => linePreserving (R := A) (ι := ι)
local notation "coeff" => algebraMap R S

/-- Coefficient change on the module of line-preserving matrices. -/
def linePreservingCoefficientMap : Par[R] →ₗ[R] Par[S] :=
  coefficientLinearMap (linePreservingLinearMap coeff)

@[simp] theorem linePreservingCoefficientMap_apply (C : Par[R]) :
    linePreservingCoefficientMap (S := S) C = linePreservingMap coeff C := rfl

theorem linePreservingEntries_coefficient (C : Par[R]) :
    linePreservingEntries (R := S) (linePreservingCoefficientMap (S := S) C) =
      coeff ∘ linePreservingEntries (R := R) C := by
  funext i
  cases i <;> rfl

theorem linePreservingBasis_coefficient (j : (Option ι × ι) ⊕ Unit) :
    linePreservingCoefficientMap (S := S) (linePreservingBasis (R := R) j) =
      linePreservingBasis (R := S) j := by
  apply (linePreservingEntries (R := S) (ι := ι)).injective
  rw [linePreservingEntries_coefficient]
  simp only [linePreservingBasis, Module.Basis.map_apply, LinearEquiv.apply_symm_apply,
    Pi.basisFun_apply]
  funext i
  by_cases hi : i = j <;> simp [hi]

/-- A finite set of independent matrix entries commutes with base change. -/
theorem linePreservingCoefficientMap_isBaseChange :
    IsBaseChange S (linePreservingCoefficientMap (R := R) (S := S) (ι := ι)) := by
  refine (IsBaseChange.iff_of_equiv_comm
    (linePreservingEntries (R := R) (ι := ι)) (linePreservingEntries (R := S) (ι := ι)) ?_).mpr
    ((IsBaseChange.linearMap R S).finitePow _)
  exact LinearMap.ext fun C ↦ (linePreservingEntries_coefficient (S := S) C).symm

section CoordinateAlgebras

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {e : κ → ℕ × ℕ}
  (P : MatrixPoint R e) (Q : MatrixPoint S e)

local notation "Ideal[" P "]" => Operators.ideal (MatrixPoint.toOperators P)
local notation "QR" => Plane (R := R) ⧸ Ideal[P]
local notation "QS" => Plane (R := S) ⧸ Ideal[Q]

/-- The algebra map induced by changing coefficients of a monomial point. -/
def matrixPointQuotientCoefficientMap (h : Q = P.map coeff) : QR →ₐ[R] QS :=
  Ideal.quotientMapₐ (R₁ := R) (I := Ideal[P]) Ideal[Q] (MvPolynomial.mapAlgHom (Algebra.ofId R S)) (by
    intro p hp
    rw [Operators.mem_ideal_iff_orbit_eq_zero] at hp
    change MvPolynomial.map coeff p ∈ Q.toOperators.ideal
    rw [h, Operators.mem_ideal_iff_orbit_eq_zero, MatrixPoint.map_orbit, hp]
    funext i
    exact map_zero coeff)

@[simp] theorem matrixPointQuotientCoefficientMap_mk
    (h : Q = P.map coeff) (p : Plane (R := R)) :
    matrixPointQuotientCoefficientMap P Q h (Ideal.Quotient.mk Ideal[P] p) =
      Ideal.Quotient.mk Ideal[Q] (MvPolynomial.map coeff p) :=
  rfl

theorem matrixPointQuotientCoefficientMap_coordinates (h : Q = P.map coeff) (z : QR) :
    Q.toOperators.quotientEquiv (matrixPointQuotientCoefficientMap P Q h z) =
      coeff ∘ P.toOperators.quotientEquiv z := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  simp only [matrixPointQuotientCoefficientMap_mk P Q h p, Operators.quotientEquiv_mk]
  rw [h, MatrixPoint.map_orbit]

/-- The algebra map of a monomial point exhibits the change of coefficients
of its affine quotient. -/
theorem matrixPointQuotientCoefficientMap_isBaseChange (h : Q = P.map coeff) :
    IsBaseChange S (matrixPointQuotientCoefficientMap P Q h).toLinearMap := by
  refine (IsBaseChange.iff_of_equiv_comm (S := S) P.toOperators.quotientEquiv
    Q.toOperators.quotientEquiv ?_).mpr ((IsBaseChange.linearMap R S).finitePow κ)
  apply LinearMap.ext
  intro z
  exact (matrixPointQuotientCoefficientMap_coordinates P Q h z).symm

end CoordinateAlgebras

section Adapted

variable {e : Option ι → ℕ × ℕ} (P : AdaptedNestedPoint R e)
local notation "smallIdeal[" P "]" => Operators.ideal (MatrixPoint.toOperators (AdaptedNestedPoint.smallerPoint P))
local notation "largeIdeal[" P "]" => Operators.ideal (MatrixPoint.toOperators (AdaptedNestedPoint.largerPoint P))
local notation "P'" => AdaptedNestedPoint.map P coeff
local notation "W" => Plane (R := R) ⧸ smallIdeal[P]
local notation "W'" => Plane (R := S) ⧸ smallIdeal[P']

/-- Coefficient change on the smaller coordinate algebra of an adapted point. -/
abbrev adaptedSmallQuotientCoefficientMap : W →ₐ[R] W' :=
  matrixPointQuotientCoefficientMap P.smallerPoint (P').smallerPoint (P.map_smallerPoint coeff)

/-- Coefficient change on the larger coordinate algebra of an adapted point. -/
abbrev adaptedLargeQuotientCoefficientMap :
    (Plane (R := R) ⧸ largeIdeal[P]) →ₐ[R] (Plane (R := S) ⧸ largeIdeal[P']) :=
  matrixPointQuotientCoefficientMap P.largerPoint (P').largerPoint (P.map_largerPoint coeff)

theorem adaptedSmallQuotientCoefficientMap_isBaseChange :
    IsBaseChange S (adaptedSmallQuotientCoefficientMap (S := S) P).toLinearMap :=
  matrixPointQuotientCoefficientMap_isBaseChange _ _ _

/-- The commutative square for the quotient cutting out the shorter family. -/
theorem adaptedResidualQuotient_coefficient (z : Plane (R := R) ⧸ largeIdeal[P]) :
    adaptedResidualQuotient (P') (adaptedLargeQuotientCoefficientMap (S := S) P z) =
      adaptedSmallQuotientCoefficientMap (S := S) P (adaptedResidualQuotient P z) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  simp only [adaptedLargeQuotientCoefficientMap, adaptedSmallQuotientCoefficientMap,
    matrixPointQuotientCoefficientMap_mk, Ideal.Quotient.factorₐ_apply_mk]

/-- Coefficient change on the trace functional and scalar test space. -/
def adaptedTestCoefficientMap : (Module.Dual R W × R) →ₗ[R] (Module.Dual S W' × S) :=
  ((adaptedSmallQuotientCoefficientMap_isBaseChange (S := S) P).toDual).prodMap
    (Algebra.linearMap R S)

theorem adaptedTestCoefficientMap_isBaseChange :
    IsBaseChange S (adaptedTestCoefficientMap (S := S) P) := by
  let B := P.smallerPoint.toOperators.quotientBasis
  let _ : Module.Free R W := Module.Free.of_basis B
  let _ : Module.Finite R W := Module.Finite.of_basis B
  exact IsBaseChange.prodMap _ _
    ((adaptedSmallQuotientCoefficientMap_isBaseChange (S := S) P).dual)
    (IsBaseChange.linearMap R S)

private theorem canonicalTestWordCoefficient (C : Par[R]) (w : ℕ × ℕ) :
    coeff (((word P.x P.y w).val * C.val).trace - lineScalar (word P.x P.y w) * lineScalar C) =
      (((word (P').x (P').y w).val * (linePreservingMap coeff C).val).trace -
        lineScalar (word (P').x (P').y w) * lineScalar (linePreservingMap coeff C)) := by
  have ha (M : Par[R]) : lineScalar (linePreservingMap coeff M) = coeff (lineScalar M) := rfl
  change coeff _ = (((word (linePreservingMap coeff P.x) (linePreservingMap coeff P.y) w).val *
    (linePreservingMap coeff C).val).trace - lineScalar
      (word (linePreservingMap coeff P.x) (linePreservingMap coeff P.y) w) *
        lineScalar (linePreservingMap coeff C))
  simp only [← linePreservingMap_word, map_sub, map_mul, ha, AddMonoidHom.map_trace]
  change ((algebraMap R S).mapMatrix ((word P.x P.y w).val * C.val)).trace - _ =
    (((algebraMap R S).mapMatrix (word P.x P.y w).val) *
      (algebraMap R S).mapMatrix C.val).trace - _
  rw [map_mul]

/-- The trace and scalar tests of the actual linearized complex commute
with coefficient change. -/
theorem canonicalLineMomentTest_coefficient (C : Par[R]) :
    adaptedTestCoefficientMap (S := S) P (canonicalLineMomentTest P C) =
      canonicalLineMomentTest (P') (linePreservingCoefficientMap (S := S) C) := by
  apply Prod.ext
  · apply (adaptedSmallQuotientCoefficientMap_isBaseChange (S := S) P).algHom_ext
    intro z
    change ((adaptedSmallQuotientCoefficientMap_isBaseChange (S := S) P).toDual
      (canonicalLineMomentTest P C).1) ((adaptedSmallQuotientCoefficientMap (S := S) P).toLinearMap z) =
      (canonicalLineMomentTest (P') (linePreservingMap coeff C)).1
        (adaptedSmallQuotientCoefficientMap (S := S) P z)
    rw [IsBaseChange.toDual_comp_apply (adaptedSmallQuotientCoefficientMap_isBaseChange (S := S) P)
      (canonicalLineMomentTest P C).1 z]
    let l := (Algebra.linearMap R S).comp (canonicalLineMomentTest P C).1
    let r := ((canonicalLineMomentTest (P') (linePreservingMap coeff C)).1.restrictScalars R).comp
      (adaptedSmallQuotientCoefficientMap (S := S) P).toLinearMap
    have hlr : l = r := by
      apply P.smallerPoint.toOperators.quotientBasis.ext
      intro j
      rw [Operators.quotientBasis_apply]
      let w := e (some j)
      change coeff ((canonicalLineMomentTest P C).1 (Ideal.Quotient.mk smallIdeal[P]
          (MonomialChart.word w))) =
        (canonicalLineMomentTest (P') (linePreservingMap coeff C)).1
          (adaptedSmallQuotientCoefficientMap (S := S) P (Ideal.Quotient.mk smallIdeal[P]
            (MonomialChart.word w)))
      have hw : MvPolynomial.map coeff (MonomialChart.word (R := R) w) =
          MonomialChart.word (R := S) w := by simp [MonomialChart.word]
      rw [adaptedSmallQuotientCoefficientMap, matrixPointQuotientCoefficientMap_mk, hw,
        canonicalLineMomentTest_word, canonicalLineMomentTest_word]
      exact canonicalTestWordCoefficient P C w
    exact DFunLike.congr_fun hlr z
  · rfl

/-- The map on the kernel of the quotient between the two actual
coordinate algebras. -/
def adaptedResidualLineCoefficientMap : AdaptedResidualLine P →ₗ[R] AdaptedResidualLine (P') :=
  ((adaptedLargeQuotientCoefficientMap (S := S) P).toLinearMap.comp
    (AdaptedResidualLine P).subtype).codRestrict ((AdaptedResidualLine (P')).restrictScalars R) (fun z ↦ by
    change adaptedLargeQuotientCoefficientMap (S := S) P z.val ∈ AdaptedResidualLine (P')
    apply (LinearMap.mem_ker (f := (adaptedResidualQuotient (P')).toLinearMap)).2
    change adaptedResidualQuotient (P') (adaptedLargeQuotientCoefficientMap (S := S) P z.val) = 0
    have hz : adaptedResidualQuotient P z.val = 0 := LinearMap.mem_ker.mp z.prop
    rw [adaptedResidualQuotient_coefficient P, hz, map_zero])

theorem adaptedLargeCoordinateEquiv_coefficient (z : Plane (R := R) ⧸ largeIdeal[P]) :
    adaptedLargeCoordinateEquiv (P') (adaptedLargeQuotientCoefficientMap (S := S) P z) =
      coeff ∘ adaptedLargeCoordinateEquiv P z := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  simp only [adaptedLargeQuotientCoefficientMap, matrixPointQuotientCoefficientMap_mk,
    adaptedLargeCoordinateEquiv_map_mk]

theorem adaptedResidualLineEquivScalar_coefficient (z : AdaptedResidualLine P) :
    adaptedResidualLineEquivScalar (P') (adaptedResidualLineCoefficientMap (S := S) P z) =
      coeff (adaptedResidualLineEquivScalar P z) := by
  change adaptedLargeCoordinateEquiv (P') (adaptedLargeQuotientCoefficientMap (S := S) P z.val) none =
    coeff (adaptedLargeCoordinateEquiv P z.val none)
  exact congrFun (adaptedLargeCoordinateEquiv_coefficient (S := S) P z.val) none

/-- The explicit splitting by the actual residual line and smaller
algebra commutes with the change of coefficients. -/
theorem adaptedResidualSplitEquiv_coefficient (z : Option ι → R) :
    adaptedResidualSplitEquiv (P') (coeff ∘ z) =
      ((adaptedResidualLineCoefficientMap (S := S) P).prodMap
        (adaptedSmallQuotientCoefficientMap (S := S) P).toLinearMap) (adaptedResidualSplitEquiv P z) := by
  apply Prod.ext
  · apply (adaptedResidualLineEquivScalar (P')).injective
    change (adaptedResidualLineEquivScalar (P'))
        ((adaptedResidualLineEquivScalar (P')).symm (coeff (z none))) =
      (adaptedResidualLineEquivScalar (P'))
        (adaptedResidualLineCoefficientMap (S := S) P
          ((adaptedResidualLineEquivScalar P).symm (z none)))
    rw [LinearEquiv.apply_symm_apply, adaptedResidualLineEquivScalar_coefficient,
      LinearEquiv.apply_symm_apply]
  · obtain ⟨p, rfl⟩ := (adaptedLargeCoordinateEquiv P).surjective z
    change (adaptedResidualSplitEquiv (P') (coeff ∘ adaptedLargeCoordinateEquiv P p)).2 =
      adaptedSmallQuotientCoefficientMap (S := S) P ((adaptedResidualSplitEquiv P
        (adaptedLargeCoordinateEquiv P p)).2)
    rw [← adaptedLargeCoordinateEquiv_coefficient P p, adaptedResidualSplitEquiv_snd,
      adaptedResidualSplitEquiv_snd, adaptedResidualQuotient_coefficient]

local notation "testKernel[" P "]" => LinearMap.ker (canonicalLineMomentTest P)
local notation "momentKernel[" P "]" => LinearMap.ker (lineMoment (AdaptedNestedPoint.x P) (AdaptedNestedPoint.y P))
local notation "parMap" => linePreservingCoefficientMap (R := R) (S := S) (ι := ι)

/-- The trace-test kernel in the actual nested matrix complex. -/
def adaptedTestKernelCoefficientMap : testKernel[P] →ₗ[R] testKernel[P'] :=
  ((parMap).comp (testKernel[P]).subtype).codRestrict ((testKernel[P']).restrictScalars R) (fun z ↦ by
    change parMap z.val ∈ testKernel[P']
    apply (LinearMap.mem_ker (f := canonicalLineMomentTest (P'))).2
    change canonicalLineMomentTest (P') (parMap z.val) = 0
    rw [← canonicalLineMomentTest_coefficient P z.val, LinearMap.mem_ker.mp z.prop, map_zero])

theorem adaptedTestKernelCoefficientMap_isBaseChange :
    IsBaseChange S (adaptedTestKernelCoefficientMap (S := S) P) := by
  exact IsBaseChange.of_split_kernel (R := R) (S := S)
    (K := testKernel[P]) (K' := testKernel[P'])
    (adaptedTestKernelCoefficientMap (S := S) P) parMap (adaptedTestCoefficientMap (S := S) P)
    (canonicalLineMomentTest P) (canonicalLineMomentTest (P'))
    (fun _ ↦ rfl) (canonicalLineMomentTest_coefficient (S := S) P)
    linePreservingCoefficientMap_isBaseChange (adaptedTestCoefficientMap_isBaseChange (S := S) P)
    rfl rfl (canonicalLineMomentSection P) (canonicalLineMomentTest_comp_section P)

/-- Coefficient change on the kernel of the actual commutator linearization. -/
def adaptedMomentKernelCoefficientMap : momentKernel[P] →ₗ[R] momentKernel[P'] :=
  coefficientLinearMap (R := R) (S := S) (lineMomentKernelMap coeff P.x P.y)

theorem adaptedMomentToTestKernel_coefficient (z : Par[R] × Par[R]) :
    adaptedTestKernelCoefficientMap (S := S) P (adaptedMomentToTestKernel P z) =
      adaptedMomentToTestKernel (P') (((parMap).prodMap parMap) z) := by
  apply Subtype.ext
  apply Subtype.ext
  exact lineMoment_map coeff P.x P.y z

theorem adaptedMomentKernelCoefficientMap_isBaseChange :
    IsBaseChange S (adaptedMomentKernelCoefficientMap (S := S) P) := by
  let a := adaptedMomentToTestKernel P
  let _ : Module.Projective R testKernel[P] := (canonicalTestKernel_finite_projective P).2
  obtain ⟨s, hs⟩ := a.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (adaptedMomentToTestKernel_surjective P))
  let a' := adaptedMomentToTestKernel (P')
  let u := adaptedMomentKernelCoefficientMap (S := S) P
  let v := (parMap).prodMap parMap
  let w := adaptedTestKernelCoefficientMap (S := S) P
  have hv : IsBaseChange S v :=
    IsBaseChange.prodMap _ _ linePreservingCoefficientMap_isBaseChange linePreservingCoefficientMap_isBaseChange
  have hw : IsBaseChange S w := adaptedTestKernelCoefficientMap_isBaseChange (S := S) P
  have hi (z : momentKernel[P]) : (u z).val = v z.val := rfl
  have hp (z : Par[R] × Par[R]) : w (a z) = a' (v z) :=
    adaptedMomentToTestKernel_coefficient (S := S) P z
  have hker : LinearMap.ker a = momentKernel[P] := ker_adaptedMomentToTestKernel P
  have hker' : LinearMap.ker a' = momentKernel[P'] := ker_adaptedMomentToTestKernel (P')
  have hBase := IsBaseChange.of_split_kernel (R := R) (S := S)
    (N := Par[R] × Par[R]) (N' := Par[S] × Par[S])
    (Q := ↥(testKernel[P])) (Q' := ↥(testKernel[P']))
    (K := momentKernel[P]) (K' := momentKernel[P']) u v w a a' hi hp hv hw hker hker' s hs
  exact hBase

/-- The two commuting directions and the cyclic-vector direction. -/
def adaptedFramedDirectionsCoefficientMap : FramedDirections P →ₗ[R] FramedDirections (P') :=
  (adaptedMomentKernelCoefficientMap (S := S) P).prodMap ((Algebra.linearMap R S).compLeft (Option ι))

@[simp] theorem adaptedFramedDirectionsCoefficientMap_apply (z : FramedDirections P) :
    adaptedFramedDirectionsCoefficientMap (S := S) P z = lineFramedDirectionsMap coeff P.x P.y z :=
  rfl

theorem adaptedFramedDirectionsCoefficientMap_isBaseChange :
    IsBaseChange S (adaptedFramedDirectionsCoefficientMap (S := S) P) :=
  IsBaseChange.prodMap _ _ (adaptedMomentKernelCoefficientMap_isBaseChange (S := S) P)
    ((IsBaseChange.linearMap R S).finitePow (Option ι))

/-- Coefficient change on the slice complementary to frame changes. -/
def adaptedSliceCoefficientMap : AdaptedDirectionSlice P →ₗ[R] AdaptedDirectionSlice (P') :=
  coefficientLinearMap (R := R) (S := S) (lineFramedGaugeSliceMap coeff P.x P.y P.vector e)

/-- The retraction of the infinitesimal gauge is compatible with the
coefficient maps on the actual framed directions. -/
theorem adaptedGaugeRetraction_coefficient (z : FramedDirections P) :
    parMap (lineFramedGaugeRetraction P.x P.y P.vector e z) =
      lineFramedGaugeRetraction (P').x (P').y (P').vector e
        (adaptedFramedDirectionsCoefficientMap (S := S) P z) :=
  lineFramedGaugeRetraction_map coeff P.x P.y P.vector e z

theorem lineFramedGaugeLinear_coefficient (C : Par[R]) :
    adaptedFramedDirectionsCoefficientMap (S := S) P
        (lineFramedGaugeLinear P.x P.y P.commute P.vector C) =
      lineFramedGaugeLinear (P').x (P').y (P').commute (P').vector (parMap C) :=
  lineFramedGaugeLinear_map coeff P.x P.y P.commute P.vector C

theorem adaptedGaugeSplitEquiv_coefficient (z : FramedDirections P) :
    adaptedGaugeSplitEquiv (P') (adaptedFramedDirectionsCoefficientMap (S := S) P z) =
      ((parMap).prodMap (adaptedSliceCoefficientMap (S := S) P)) (adaptedGaugeSplitEquiv P z) := by
  let r := lineFramedGaugeRetraction P.x P.y P.vector e
  let r' := lineFramedGaugeRetraction (P').x (P').y (P').vector e
  let g := lineFramedGaugeLinear P.x P.y P.commute P.vector
  let g' := lineFramedGaugeLinear (P').x (P').y (P').commute (P').vector
  let a := adaptedFramedDirectionsCoefficientMap (S := S) P
  apply Prod.ext
  · exact (adaptedGaugeRetraction_coefficient P z).symm
  · apply Subtype.ext
    change a z + (-1 : S) • g' (r' (a z)) = a (z + (-1 : R) • g (r z))
    have hr : r' (a z) = parMap (r z) := (adaptedGaugeRetraction_coefficient P z).symm
    have hg : a (g (r z)) = g' (parMap (r z)) := lineFramedGaugeLinear_coefficient P (r z)
    rw [hr, map_add, map_smul, hg]
    have hs := algebraMap_smul S (-1 : R) (g' (parMap (r z)))
    rw [map_neg, map_one] at hs
    exact congrArg (fun y ↦ a z + y) hs

/-- The normalized tangent slice commutes with extending coefficients. -/
theorem adaptedSliceCoefficientMap_isBaseChange :
    IsBaseChange S (adaptedSliceCoefficientMap (S := S) P) := by
  let u := adaptedSliceCoefficientMap (S := S) P
  let v := adaptedFramedDirectionsCoefficientMap (S := S) P
  let w := parMap
  let g := lineFramedGaugeRetraction P.x P.y P.vector e
  let g' := lineFramedGaugeRetraction (P').x (P').y (P').vector e
  let s := lineFramedGaugeLinear P.x P.y P.commute P.vector
  have hincl (z : AdaptedDirectionSlice P) : (u z).val = v z.val := rfl
  have hproj (z : FramedDirections P) : w (g z) = g' (v z) :=
    adaptedGaugeRetraction_coefficient (S := S) P z
  have hv : IsBaseChange S v := adaptedFramedDirectionsCoefficientMap_isBaseChange (S := S) P
  have hw : IsBaseChange S w := linePreservingCoefficientMap_isBaseChange
  have hker : LinearMap.ker g = AdaptedDirectionSlice P := rfl
  have hker' : LinearMap.ker g' = AdaptedDirectionSlice (P') := rfl
  have hs : g.comp s = LinearMap.id :=
    lineFramedGaugeRetraction_comp P.x P.y P.commute P.vector e P.someWord P.lastWord
  have hBase := IsBaseChange.of_split_kernel (R := R) (S := S)
    (N := FramedDirections P) (N' := FramedDirections (P'))
    (Q := ↥(Par[R])) (Q' := ↥(Par[S]))
    (K := AdaptedDirectionSlice P) (K' := AdaptedDirectionSlice (P'))
    u v w g g' hincl hproj hv hw hker hker' s hs
  exact hBase

theorem adaptedMomentSplitEquiv_snd_coefficient (z : Par[R] × Par[R]) :
    (adaptedMomentSplitEquiv (P') (((parMap).prodMap parMap) z)).2 =
      adaptedTestKernelCoefficientMap (S := S) P (adaptedMomentSplitEquiv P z).2 := by
  simp only [adaptedMomentSplitEquiv_snd]
  exact (adaptedMomentToTestKernel_coefficient (S := S) P z).symm

theorem adaptedMomentSplitEquiv_symm_inl_coefficient (z : momentKernel[P]) :
    ((parMap).prodMap parMap) ((adaptedMomentSplitEquiv P).symm (z, 0)) =
      (adaptedMomentSplitEquiv (P')).symm (adaptedMomentKernelCoefficientMap (S := S) P z, 0) := by
  rw [(LinearEquiv.symm_apply_eq _).mpr (adaptedMomentSplitEquiv_apply_kernel P z).symm,
    (LinearEquiv.symm_apply_eq _).mpr
      (adaptedMomentSplitEquiv_apply_kernel (P') (adaptedMomentKernelCoefficientMap (S := S) P z)).symm]
  rfl

theorem adaptedTestSplitEquiv_snd_coefficient (C : Par[R]) :
    (adaptedTestSplitEquiv (P') (parMap C)).2 =
      adaptedTestCoefficientMap (S := S) P (adaptedTestSplitEquiv P C).2 := by
  simp only [adaptedTestSplitEquiv_snd]
  exact (canonicalLineMomentTest_coefficient (S := S) P C).symm

theorem adaptedTestSplitEquiv_symm_inl_coefficient (z : testKernel[P]) :
    parMap ((adaptedTestSplitEquiv P).symm (z, 0)) =
      (adaptedTestSplitEquiv (P')).symm (adaptedTestKernelCoefficientMap (S := S) P z, 0) := by
  rw [(LinearEquiv.symm_apply_eq _).mpr (adaptedTestSplitEquiv_apply_kernel P z).symm,
    (LinearEquiv.symm_apply_eq _).mpr
      (adaptedTestSplitEquiv_apply_kernel (P') (adaptedTestKernelCoefficientMap (S := S) P z)).symm]
  rfl

end Adapted

end QtSelection.Geometry.NestedCommutator
