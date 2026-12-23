import QtSelection.Geometry.Canonical.ProjectiveNegativeCech
import QtSelection.Geometry.Canonical.ProjectiveNegativeMultiplication
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Canonical.ProjectiveTopTrace

/-!
# Homogeneous multiplication on the standard projective Čech complex

The maps induced by the actual sheaf morphism multiply numerators in the
homogeneous-fraction model. In the Laurent model a coordinate monomial adds
its exponent vector on every intersection.
-/

noncomputable section

open scoped ProjSpaceCech.Twist ProjSpaceCech.GradedModule
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProjSpace ProjSpaceCech Scheme.Modules
open AlgebraicCurves.Cohomology.Cech.Proofs
open OModulePresheaf_cechFinite_unit_of_isClosedImmersion_proj.AlgebraicGeometry.ProjSpace
open QtSelection.Geometry.Canonical.ProjectiveCech
open AlgebraicCurves.Cohomology.Cech.Proofs.ProjSpaceCech_GradedModule_nonempty_HEquiv_FD.ProjSpaceCech
  (GradedModule.cochainTwistEquiv GradedModule.twistToGradSec GradedModule.twistToGradSec_single
    GradedModule.twistFrac GradedModule.Xprod GradedModule.Xprod_mul GradedModule.sec_mk_Xprod_eq_twistFrac
    GradedModule.toNat_sub_neg_toNat)

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u
variable (R : Type u) [CommRing R] (n d e : ℕ)

attribute [local instance] GradedModule.acg GradedModule.modR GradedModule.Frac.setoid
  GradedModule.sec.instAddCommGroup GradedModule.sec.instModule MvPolynomial.gradedAlgebra

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
local notation "P" => projectiveSpace R n
local notation "B" => ((𝟙 P) ≫ projectiveSpaceToSpec R n)
local notation "Cover" => stdCoverPullback (𝟙 P)
local notation "Src" => GradedModule.FD R n (-((d + e : ℕ) : ℤ))
local notation "Tgt" => GradedModule.FD R n (-(d : ℤ))
local notation "PresSrc" => negativeTwistingSectionPresheaf R n (d + e)
local notation "PresTgt" => negativeTwistingSectionPresheaf R n d

private abbrev polynomialCechHom (p : 𝒜 e) : OModulePresheaf.Hom PresSrc PresTgt :=
  toOModulePresheafHom B (negativeTwistMultiplication R n d e p)

/-- The map in each degree of the actual standard Čech complex induced
by a homogeneous polynomial acting on negative twisting sheaves. -/
def negativeTwistCechMultiplication (p : 𝒜 e) (q : ℕ) :
    (PresSrc).cochain (Cover) q →ₗ[R] (PresTgt).cochain (Cover) q :=
  (polynomialCechHom R n d e p).toAffHom.cochainMap (Cover) q

/-- The actual Čech map acts on the fraction model by multiplying numerators. -/
theorem negativeTwistCechMultiplication_equiv (p : 𝒜 e) (q : ℕ)
    (z : GradedModule.cochain Src q) :
    negativeTwistCechMultiplication R n d e p q (negativeTwistingCochainEquiv R n (d + e) q z) =
      negativeTwistingCochainEquiv R n d q ((negativeTwistPolynomialHom R n d e p).cochainMap q z) := by
  funext s
  simp only [negativeTwistCechMultiplication, OModulePresheaf.AffHom.cochainMap_apply,
    negativeTwistingCochainEquiv_apply]
  let a := ClosedImmCech.idxEquiv (𝟙 P) q s
  let I := Idx.img n a
  let hI : I.Nonempty := ClosedImmCech.altImg_nonempty _
  let i := I.min' hI
  have hi : i ∈ I := Finset.min'_mem I hI
  let h : (Cover).inter s ≤ coordinateIntersection R n I :=
    (ClosedImmCech.altOpen_eq (𝟙 P) q s).le
  let φ := polynomialCechHom R n d e p
  let x : (PresSrc).obj (coordinateIntersection R n I) :=
    negativeTwistingSectionEquivAt R n (d + e) i hi (z a)
  change φ.app _ ((PresSrc).res h x) = (PresTgt).res h _
  rw [φ.naturality_apply]
  apply congrArg ((PresTgt).res h)
  exact negativeTwistMultiplicationSections_equivAt R n d e p i hi (z a)

/-- The action on Čech cocycles of a homogeneous polynomial. -/
def negativeTwistCechCycleMultiplication (p : 𝒜 e) (q : ℕ) :
    LinearMap.ker ((PresSrc).d (Cover) q) →ₗ[R] LinearMap.ker ((PresTgt).d (Cover) q) :=
  (polynomialCechHom R n d e p).toAffHom.kerMap (Cover) q

@[simp]
theorem negativeTwistCechCycleMultiplication_coe (p : 𝒜 e) (q : ℕ)
    (x : LinearMap.ker ((PresSrc).d (Cover) q)) :
    (negativeTwistCechCycleMultiplication R n d e p q x).val =
      negativeTwistCechMultiplication R n d e p q x.val := rfl

/-- The positive-degree cohomology map furnished by the actual sheaf morphism. -/
def negativeTwistCechCohomologyMultiplication (p : 𝒜 e) (q : ℕ) :
    (PresSrc).HSucc (Cover) q →ₗ[R] (PresTgt).HSucc (Cover) q :=
  (polynomialCechHom R n d e p).toAffHom.HSuccMap (Cover) q

theorem negativeTwistCechCohomologyMultiplication_mk (p : 𝒜 e) (q : ℕ)
    (x : LinearMap.ker ((PresSrc).d (Cover) (q + 1))) :
    negativeTwistCechCohomologyMultiplication R n d e p q (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (negativeTwistCechCycleMultiplication R n d e p (q + 1) x) := rfl

/-- The coordinate monomial with the specified nonnegative exponents. -/
def negativeTwistMonomialPolynomial (a : PolynomialExponent (n + 1) (e : ℤ)) : 𝒜 e :=
  ⟨GradedModule.Xprod (fun j => (a.val.val j).toNat), by
    have hsum : ∑ j, (a.val.val j).toNat = e := by
      have hcast : ((∑ j, (a.val.val j).toNat : ℕ) : ℤ) = e := by
        rw [Nat.cast_sum]
        simp_rw [Int.toNat_of_nonneg (a.property _)]
        exact a.val.property
      exact_mod_cast hcast
    rw [MvPolynomial.mem_homogeneousSubmodule]
    change (∏ j, (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) R) ^ (a.val.val j).toNat).IsHomogeneous e
    simpa only [hsum] using (GradedModule.isHomogeneous_prod_X_pow (R := R) (fun j => (a.val.val j).toNat))⟩

/-- Multiplication by a polynomial monomial translates the exponents of a
Laurent monomial. Its negative support is still contained in the same face. -/
def negativeTwistTranslateMonomial (a : PolynomialExponent (n + 1) (e : ℤ))
    {I : Finset (Fin (n + 1))} (b : Twist.Mon n (-((d + e : ℕ) : ℤ)) I) :
    Twist.Mon n (-(d : ℤ)) I :=
  ⟨fun j => b.val j + a.val.val j, by
    rw [Finset.sum_add_distrib, b.property.1, a.val.property]
    omega, by
    intro j hj
    rw [Twist.mem_negSupp] at hj
    exact b.property.2 ((Twist.mem_negSupp n).mpr (by have := a.property j; omega))⟩

private theorem negativeTwistPolynomialHom_monomialFrac
    (a : PolynomialExponent (n + 1) (e : ℤ)) {I : Finset (Fin (n + 1))}
    (b : Twist.Mon n (-((d + e : ℕ) : ℤ)) I) :
    (negativeTwistPolynomialHom R n d e (negativeTwistMonomialPolynomial R n e a)).secMap I
        (GradedModule.sec.mk Src I (GradedModule.twistFrac (-((d + e : ℕ) : ℤ)) b)) =
      GradedModule.sec.mk Tgt I (GradedModule.twistFrac (-(d : ℤ))
        (negativeTwistTranslateMonomial n d e a b)) := by
  let g := negativeTwistPolynomialHom R n d e (negativeTwistMonomialPolynomial R n e a)
  let f : GradedModule.Frac Src I := GradedModule.twistFrac (-((d + e : ℕ) : ℤ)) b
  let exps : Fin (n + 1) → ℕ := (fun j => (a.val.val j).toNat) + (fun j => (b.val j).toNat)
  have hnum : g.toLinearMap f.num = GradedModule.Xprod exps :=
    GradedModule.Xprod_mul _ _
  have hg : GradedModule.Xprod exps ∈ (Tgt).grade (∑ j, (f.denExp j : ℤ)) :=
    hnum ▸ g.mem_grade _ _ f.hnum
  have hb (j : Fin (n + 1)) :
      (negativeTwistTranslateMonomial n d e a b).val j = (exps j : ℤ) - (f.denExp j : ℤ) := by
    let aj : ℤ := a.val.val j
    let bj : ℤ := b.val j
    change bj + aj = ((aj.toNat + bj.toNat : ℕ) : ℤ) - ((-bj).toNat : ℤ)
    have ha : 0 ≤ aj := a.property j
    simp only [Nat.cast_add, Int.toNat_of_nonneg ha]
    have h := GradedModule.toNat_sub_neg_toNat bj
    omega
  calc
    _ = GradedModule.sec.mk Tgt I ⟨f.denExp, f.hden, g.toLinearMap f.num, g.mem_grade _ _ f.hnum⟩ := rfl
    _ = GradedModule.sec.mk Tgt I ⟨f.denExp, f.hden, GradedModule.Xprod exps, hg⟩ := by
      congr 1
      exact (GradedModule.Frac.mk.injEq _ _ _ _ _ _ _ _).mpr ⟨rfl, hnum⟩
    _ = _ := GradedModule.sec_mk_Xprod_eq_twistFrac (-(d : ℤ)) I _ _ f.hden hg _ hb

private theorem negativeTwistPolynomialHom_monomialSections
    (a : PolynomialExponent (n + 1) (e : ℤ)) (I : Finset (Fin (n + 1)))
    (z : Twist.Sec R n (-((d + e : ℕ) : ℤ)) I) :
    (negativeTwistPolynomialHom R n d e (negativeTwistMonomialPolynomial R n e a)).secMap I
        (GradedModule.twistToGradSec (-((d + e : ℕ) : ℤ)) I z) =
      GradedModule.twistToGradSec (-(d : ℤ)) I
        (Finsupp.lmapDomain R R (negativeTwistTranslateMonomial n d e a) z) := by
  suffices h : (negativeTwistPolynomialHom R n d e (negativeTwistMonomialPolynomial R n e a)).secMap I ∘ₗ
      GradedModule.twistToGradSec (-((d + e : ℕ) : ℤ)) I =
    (GradedModule.twistToGradSec (-(d : ℤ)) I).comp
      (Finsupp.lmapDomain R R (negativeTwistTranslateMonomial n d e a)) by
    exact LinearMap.congr_fun h z
  refine Finsupp.lhom_ext fun b r => ?_
  simp only [LinearMap.comp_apply, GradedModule.twistToGradSec_single,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rw [LinearMap.map_smulₛₗ, RingHom.id_apply]
  exact congrArg (r • ·) (negativeTwistPolynomialHom_monomialFrac R n d e a b)

/-- Actual multiplication by a coordinate monomial translates Laurent
exponents on each term of the original standard Čech complex. -/
theorem negativeTwistCechMultiplication_monomial (a : PolynomialExponent (n + 1) (e : ℤ))
    (q : ℕ) (z : Twist.cochain R n (-((d + e : ℕ) : ℤ)) q) :
    negativeTwistCechMultiplication R n d e (negativeTwistMonomialPolynomial R n e a) q
      (negativeTwistingCochainEquiv R n (d + e) q
        (GradedModule.cochainTwistEquiv (R := R) (n := n) (-((d + e : ℕ) : ℤ)) q z)) =
      negativeTwistingCochainEquiv R n d q
        (GradedModule.cochainTwistEquiv (R := R) (n := n) (-(d : ℤ)) q
          (fun s => Finsupp.lmapDomain R R (negativeTwistTranslateMonomial n d e a) (z s))) := by
  rw [negativeTwistCechMultiplication_equiv]
  apply congrArg (negativeTwistingCochainEquiv R n d q)
  funext s
  exact negativeTwistPolynomialHom_monomialSections R n d e a (Idx.img n s) (z s)

end QtSelection.Geometry.Canonical.ProjectiveSpace
