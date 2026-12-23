import QtSelection.Geometry.Canonical.ProjectiveNativeTopQuotient
import QtSelection.Geometry.Canonical.ProjectiveNegativeCechMultiplication
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme

/-!
# Naturality of the actual projective trace for coordinate monomials

The map on standard Čech cohomology induced by a coordinate monomial
is adjoint to the corresponding multiplication on complementary twists.
At the canonical twist this equality expresses the geometric coefficient trace.
-/

noncomputable section

open scoped ProjSpaceCech.Twist ProjSpaceCech.GradedModule
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProjSpace ProjSpaceCech
open QtSelection.Geometry.Canonical.ProjectiveCech
open AlgebraicCurves.Cohomology.Cech.Proofs.ProjSpaceCech_GradedModule_nonempty_HEquiv_FD.ProjSpaceCech
  (GradedModule.cochainTwistEquiv)
open AlgebraicCurves.Cohomology.Cech.Proofs.ProjSpaceCech_Twist_finite_cohomology.ProjSpaceCech.Twist
  (sfull)

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u
variable (R : Type u) [CommRing R] (m d e : ℕ)

attribute [local instance] GradedModule.acg GradedModule.modR GradedModule.Frac.setoid
  GradedModule.sec.instAddCommGroup GradedModule.sec.instModule MvPolynomial.gradedAlgebra

local notation "N" => (m + 1)
local notation "K" => (m + 1 + 1)
local notation "Cover" => stdCoverPullback (𝟙 (projectiveSpace R (m + 1)))
local notation "Pres" => negativeTwistingSectionPresheaf R N
local notation "Complement" t => (-(K : ℤ) - -(t : ℤ))

private def modelCochainEquiv (t q : ℕ) :
    Twist.cochain R N (-(t : ℤ)) q ≃ₗ[R] ((Pres) t).cochain (Cover) q :=
  (GradedModule.cochainTwistEquiv (R := R) (n := N) (-(t : ℤ)) q).trans
    (negativeTwistingCochainEquiv R N t q)

private theorem actualNegativeTopQuotientEquiv_mk (t : ℕ)
    (x : LinearMap.ker (((Pres) t).d (Cover) (m + 1))) :
    actualNegativeTopQuotientEquiv R m t (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (nativeTopCochainEquiv R m (-(t : ℤ))
        ((modelCochainEquiv R m t (m + 1)).symm x.val)) := rfl

/-- Multiplication of complementary polynomial monomials. -/
def negativeComplementaryMonomial (a : PolynomialExponent K (e : ℤ))
    (b : PolynomialExponent K (Complement d)) : PolynomialExponent K (Complement (d + e)) :=
  ⟨⟨fun j => b.val.val j + a.val.val j, by
    rw [Finset.sum_add_distrib, b.val.property, a.val.property]
    omega⟩, fun j => add_nonneg (b.property j) (a.property j)⟩

private theorem negativeTwistTranslateMonomial_injective
    (a : PolynomialExponent K (e : ℤ)) (I : Finset (Fin K)) :
    Function.Injective (negativeTwistTranslateMonomial N d e a (I := I)) := by
  intro b c h
  apply Subtype.ext
  funext j
  have hj := congrArg (fun z : Twist.Mon N (-(d : ℤ)) I => z.val j) h
  change b.val j + a.val.val j = c.val j + a.val.val j at hj
  exact add_right_cancel hj

set_option maxHeartbeats 2500000 in
/-- On standard top Čech cohomology, the actual map of twisting sheaves
is adjoint to multiplying a complementary polynomial monomial. -/
theorem actualNegativeTopDualEquiv_monomial (a : PolynomialExponent K (e : ℤ))
    (x : ((Pres) (d + e)).HSucc (Cover) m) (b : PolynomialExponent K (Complement d)) :
    actualNegativeTopDualEquiv R m d
        (negativeTwistCechCohomologyMultiplication R N d e
          (negativeTwistMonomialPolynomial R N e a) m x) (Finsupp.single b 1) =
      actualNegativeTopDualEquiv R m (d + e) x
        (Finsupp.single (negativeComplementaryMonomial m d e a b) 1) := by
  let F := (Pres) (d + e)
  let Z := LinearMap.ker (F.d (Cover) N)
  let D := (LinearMap.range (F.d (Cover) m)).comap Z.subtype
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective D x
  let p := negativeTwistMonomialPolynomial R N e a
  let f := (modelCochainEquiv R m (d + e) N).symm x.val
  let translate : Twist.cochain R N (-(d : ℤ)) N := fun s =>
    Finsupp.lmapDomain R R (negativeTwistTranslateMonomial N d e a) (f s)
  let y := negativeTwistCechCycleMultiplication R N d e p N x
  have hy : (modelCochainEquiv R m d N).symm y.val = translate := by
    apply (modelCochainEquiv R m d N).injective
    rw [LinearEquiv.apply_symm_apply, negativeTwistCechCycleMultiplication_coe]
    have hx : x.val = modelCochainEquiv R m (d + e) N f :=
      ((modelCochainEquiv R m (d + e) N).apply_symm_apply _).symm
    rw [hx]
    exact negativeTwistCechMultiplication_monomial R N d e a N f
  rw [negativeTwistCechCohomologyMultiplication_mk]
  change topQuotientDualEquiv R K (-(d : ℤ))
      (actualNegativeTopQuotientEquiv R m d (Submodule.Quotient.mk y)) (Finsupp.single b 1) =
    topQuotientDualEquiv R K (-((d + e : ℕ) : ℤ))
      (actualNegativeTopQuotientEquiv R m (d + e) (Submodule.Quotient.mk x))
      (Finsupp.single (negativeComplementaryMonomial m d e a b) 1)
  rw [actualNegativeTopQuotientEquiv_mk, actualNegativeTopQuotientEquiv_mk, hy,
    topQuotientDualEquiv_mk_single, topQuotientDualEquiv_mk_single, one_mul, one_mul]
  rw [nativeTopCochainEquiv_apply, nativeTopCochainEquiv_apply]
  let s := sfull (m := m)
  let b₀ := (nativeTopMonomialEquiv m (-(d : ℤ))).symm
    ((reflectNegativeExponent K (-(d : ℤ))).symm b).val
  let b₁ := (nativeTopMonomialEquiv m (-((d + e : ℕ) : ℤ))).symm
    ((reflectNegativeExponent K (-((d + e : ℕ) : ℤ))).symm
      (negativeComplementaryMonomial m d e a b)).val
  have hb : negativeTwistTranslateMonomial N d e a b₁ = b₀ := by
    apply Subtype.ext
    funext j
    change (-1 - (b.val.val j + a.val.val j)) + a.val.val j = -1 - b.val.val j
    omega
  change Finsupp.mapDomain (negativeTwistTranslateMonomial N d e a) (f s) b₀ = f s b₁
  rw [← hb, Finsupp.mapDomain_apply_of_injective
    (negativeTwistTranslateMonomial_injective m d e a _)]

/-- Multiplication by one coordinate monomial on the complementary
polynomial modules. -/
def negativeComplementaryMonomialMultiplication (a : PolynomialExponent K (e : ℤ)) :
    (PolynomialExponent K (Complement d) →₀ R) →ₗ[R]
      PolynomialExponent K (Complement (d + e)) →₀ R :=
  Finsupp.lmapDomain R R (negativeComplementaryMonomial m d e a)

set_option maxHeartbeats 1100000 in
/-- The perfect coefficient duality is natural for each actual
coordinate-monomial morphism of negative twisting sheaves. -/
theorem actualNegativeTopDualEquiv_monomial_natural (a : PolynomialExponent K (e : ℤ))
    (x : ((Pres) (d + e)).HSucc (Cover) m) :
    actualNegativeTopDualEquiv R m d
        (negativeTwistCechCohomologyMultiplication R N d e
          (negativeTwistMonomialPolynomial R N e a) m x) =
      (actualNegativeTopDualEquiv R m (d + e) x).comp
        (negativeComplementaryMonomialMultiplication R m d e a) := by
  apply (Finsupp.basisSingleOne (R := R)).ext
  intro b
  change actualNegativeTopDualEquiv R m d
      (negativeTwistCechCohomologyMultiplication R N d e
        (negativeTwistMonomialPolynomial R N e a) m x) (Finsupp.single b 1) =
    actualNegativeTopDualEquiv R m (d + e) x (Finsupp.mapDomain
      (negativeComplementaryMonomial m d e a) (Finsupp.single b 1))
  rw [Finsupp.mapDomain_single]
  exact actualNegativeTopDualEquiv_monomial R m d e a x b

/-- The constant monomial in the complementary degree of the canonical twist. -/
def canonicalComplementaryMonomial : PolynomialExponent K (Complement K) :=
  ⟨⟨fun _ => 0, by simp⟩, fun _ => le_rfl⟩

private theorem canonicalDual_apply (v : TopQuotient R K (-(K : ℤ))) :
    topQuotientDualEquiv R K (-(K : ℤ)) v (Finsupp.single (canonicalComplementaryMonomial m) 1) =
      canonicalTrace R K v := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  rw [topQuotientDualEquiv_mk_single, canonicalTrace_mk, one_mul]
  have h : Subsingleton (NegativeExponent K (-(Int.ofNat K))) := inferInstance
  exact congrArg (fun a : NegativeExponent K (-(Int.ofNat K)) => f a.val) (h.elim _ _)

/-- The actual top Čech trace of multiplication by a complementary monomial
is evaluation of the perfect duality on that monomial. -/
theorem actualNegativeCanonicalTrace_monomial (a : PolynomialExponent K (e : ℤ))
    (x : ((Pres) (K + e)).HSucc (Cover) m) :
    actualNegativeCanonicalTrace R m
      (negativeTwistCechCohomologyMultiplication R N K e (negativeTwistMonomialPolynomial R N e a) m x) =
    actualNegativeTopDualEquiv R m (K + e) x
      (Finsupp.single (negativeComplementaryMonomial m K e a (canonicalComplementaryMonomial m)) 1) := by
  change canonicalTrace R K (actualNegativeTopQuotientEquiv R m K
    (negativeTwistCechCohomologyMultiplication R N K e
      (negativeTwistMonomialPolynomial R N e a) m x)) = _
  rw [← canonicalDual_apply R m]
  exact actualNegativeTopDualEquiv_monomial R m K e a x (canonicalComplementaryMonomial m)

end QtSelection.Geometry.Canonical.ProjectiveSpace
