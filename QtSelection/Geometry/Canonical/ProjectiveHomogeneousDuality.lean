import QtSelection.Geometry.Canonical.ProjectiveGeometricTraceMultiplication
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme

/-!
# Projective top Čech duality for homogeneous polynomials

The native polynomial monomials form a basis in each nonnegative degree.
The perfect top cohomology pairing with those polynomials is induced by
multiplication of the actual sheaves followed by the canonical coefficient
trace. It is natural for arbitrary homogeneous polynomial morphisms.
-/

noncomputable section

open scoped ProjSpaceCech.GradedModule
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProjSpace ProjSpaceCech

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u
variable (R : Type u) [CommRing R] (n d e : ℕ)

attribute [local instance] GradedModule.acg GradedModule.modR GradedModule.Frac.setoid
  GradedModule.sec.instAddCommGroup GradedModule.sec.instModule MvPolynomial.gradedAlgebra

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
local notation "Cover" => stdCoverPullback (𝟙 (projectiveSpace R n))
local notation "Src" => GradedModule.FD R n (-((d + e : ℕ) : ℤ))
local notation "Tgt" => GradedModule.FD R n (-(d : ℤ))
local notation "PresSrc" => negativeTwistingSectionPresheaf R n (d + e)
local notation "PresTgt" => negativeTwistingSectionPresheaf R n d

private def fixedFractionMultiplication {I : Finset (Fin (n + 1))}
    (f : GradedModule.Frac Src I) : 𝒜 e →ₗ[R] GradedModule.sec Tgt I := by
  let l : 𝒜 e →ₗ[R] (Tgt).grade (∑ j, (f.denExp j : ℤ)) :=
    { toFun := fun p => ⟨(negativeTwistPolynomialHom R n d e p).toLinearMap f.num,
        (negativeTwistPolynomialHom R n d e p).mem_grade _ _ f.hnum⟩
      map_add' p q := by
        apply Subtype.ext
        exact add_mul (p : MvPolynomial (Fin (n + 1)) R) q f.num
      map_smul' r p := by
        apply Subtype.ext
        exact smul_mul_assoc r (p : MvPolynomial (Fin (n + 1)) R)
          (show MvPolynomial (Fin (n + 1)) R from f.num) }
  exact (GradedModule.secMkAt Tgt I f.denExp f.hden).comp l

private def fractionMultiplicationAt {I : Finset (Fin (n + 1))}
    (z : GradedModule.sec Src I) : 𝒜 e →ₗ[R] GradedModule.sec Tgt I where
  toFun p := (negativeTwistPolynomialHom R n d e p).secMap I z
  map_add' p q := by
    obtain ⟨f, rfl⟩ := Quotient.exists_rep z
    change fixedFractionMultiplication R n d e f (p + q) =
      fixedFractionMultiplication R n d e f p + fixedFractionMultiplication R n d e f q
    exact (fixedFractionMultiplication R n d e f).map_add p q
  map_smul' r p := by
    obtain ⟨f, rfl⟩ := Quotient.exists_rep z
    change fixedFractionMultiplication R n d e f (r • p) =
      r • fixedFractionMultiplication R n d e f p
    exact (fixedFractionMultiplication R n d e f).map_smul r p

/-- For a fixed Čech cochain of a negative twist, its image under
multiplication depends linearly on the homogeneous polynomial. -/
def negativeTwistCechMultiplicationAt (q : ℕ) (z : (PresSrc).cochain (Cover) q) :
    𝒜 e →ₗ[R] (PresTgt).cochain (Cover) q :=
  let f := (negativeTwistingCochainEquiv R n (d + e) q).symm z
  (negativeTwistingCochainEquiv R n d q).toLinearMap.comp
    (LinearMap.pi fun s => fractionMultiplicationAt R n d e (f s))

@[simp]
theorem negativeTwistCechMultiplicationAt_apply (q : ℕ) (z : (PresSrc).cochain (Cover) q)
    (p : 𝒜 e) :
    negativeTwistCechMultiplicationAt R n d e q z p = negativeTwistCechMultiplication R n d e p q z := by
  let source := negativeTwistingCochainEquiv R n (d + e) q
  let f := source.symm z
  change negativeTwistingCochainEquiv R n d q ((negativeTwistPolynomialHom R n d e p).cochainMap q f) = _
  exact (negativeTwistCechMultiplication_equiv R n d e p q f).symm.trans
    (congrArg (negativeTwistCechMultiplication R n d e p q) (source.apply_symm_apply z))

private def cyclesMultiplicationAt (q : ℕ) (z : LinearMap.ker ((PresSrc).d (Cover) q)) :
    𝒜 e →ₗ[R] LinearMap.ker ((PresTgt).d (Cover) q) :=
  (negativeTwistCechMultiplicationAt R n d e q z.val).codRestrict _ fun p =>
    (negativeTwistCechMultiplicationAt_apply R n d e q z.val p).symm ▸
      (negativeTwistCechCycleMultiplication R n d e p q z).property

private theorem cyclesMultiplicationAt_apply (q : ℕ) (z : LinearMap.ker ((PresSrc).d (Cover) q))
    (p : 𝒜 e) :
    cyclesMultiplicationAt R n d e q z p = negativeTwistCechCycleMultiplication R n d e p q z :=
  Subtype.ext (negativeTwistCechMultiplicationAt_apply R n d e q z.val p)

set_option maxHeartbeats 800000 in
private theorem exists_cohomologyMultiplicationAt (q : ℕ) (x : (PresSrc).HSucc (Cover) q) :
    ∃ l : 𝒜 e →ₗ[R] (PresTgt).HSucc (Cover) q,
      ∀ p : 𝒜 e, l p = negativeTwistCechCohomologyMultiplication R n d e p q x := by
  let P := (LinearMap.range ((PresSrc).d (Cover) q)).comap
    (LinearMap.ker ((PresSrc).d (Cover) (q + 1))).subtype
  let Q := (LinearMap.range ((PresTgt).d (Cover) q)).comap
    (LinearMap.ker ((PresTgt).d (Cover) (q + 1))).subtype
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective P x
  refine ⟨Q.mkQ.comp (cyclesMultiplicationAt R n d e (q + 1) z), fun p => ?_⟩
  exact (congrArg Q.mkQ (cyclesMultiplicationAt_apply R n d e (q + 1) z p)).trans
    (negativeTwistCechCohomologyMultiplication_mk R n d e p q z).symm

/-- For a fixed standard Čech class, the geometric cohomology action is
linear in the homogeneous polynomial. -/
def negativeTwistCechCohomologyMultiplicationAt (q : ℕ) (x : (PresSrc).HSucc (Cover) q) :
    𝒜 e →ₗ[R] (PresTgt).HSucc (Cover) q :=
  (exists_cohomologyMultiplicationAt R n d e q x).choose

@[simp]
theorem negativeTwistCechCohomologyMultiplicationAt_apply (q : ℕ) (x : (PresSrc).HSucc (Cover) q)
    (p : 𝒜 e) :
    negativeTwistCechCohomologyMultiplicationAt R n d e q x p =
      negativeTwistCechCohomologyMultiplication R n d e p q x :=
  (exists_cohomologyMultiplicationAt R n d e q x).choose_spec p

open QtSelection.Geometry.Canonical.ProjectiveCech
open AlgebraicCurves.Cohomology.Cech.Proofs.ProjSpaceCech_GradedModule_nonempty_HEquiv_FD.ProjSpaceCech
  (GradedModule.Xprod)

/-- The homogeneous polynomial associated to finitely supported
coefficients of coordinate monomials. -/
def negativeTwistPolynomialLinearCombination :
    (PolynomialExponent (n + 1) (e : ℤ) →₀ R) →ₗ[R] 𝒜 e :=
  Finsupp.linearCombination R (negativeTwistMonomialPolynomial R n e)

private def polynomialExponentOfFinsupp (a : Fin (n + 1) →₀ ℕ) (ha : a.degree = e) :
    PolynomialExponent (n + 1) (e : ℤ) :=
  ⟨⟨fun j => (a j : ℤ), by
    rw [← Nat.cast_sum, ← Finsupp.degree_eq_sum, ha]⟩, fun _ => Int.natCast_nonneg _⟩

private theorem negativeTwistMonomialPolynomial_ofFinsupp (a : Fin (n + 1) →₀ ℕ)
    (ha : a.degree = e) :
    (negativeTwistMonomialPolynomial R n e (polynomialExponentOfFinsupp n e a ha)).val =
      MvPolynomial.monomial a 1 := by
  change GradedModule.Xprod (fun j => a j) = _
  unfold GradedModule.Xprod
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_one, one_mul]

/-- Every homogeneous polynomial has an expansion in the coordinate
monomials used by the standard Čech trace. -/
theorem negativeTwistPolynomialLinearCombination_surjective :
    Function.Surjective (negativeTwistPolynomialLinearCombination R n e) := by
  intro p
  have hp : p.val.IsHomogeneous e := p.property
  let exponents (a : p.val.support) : PolynomialExponent (n + 1) (e : ℤ) :=
    polynomialExponentOfFinsupp n e a.val (by
      by_contra! h
      exact (MvPolynomial.mem_support_iff.mp a.property) (hp.coeff_eq_zero h))
  refine ⟨∑ a ∈ p.val.support.attach, Finsupp.single (exponents a) (p.val.coeff a.val), ?_⟩
  refine Subtype.ext ?_
  rw [map_sum, Submodule.coe_sum]
  calc
    _ = ∑ a ∈ p.val.support.attach, MvPolynomial.monomial a.val (p.val.coeff a.val) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [negativeTwistPolynomialLinearCombination, Finsupp.linearCombination_single, SetLike.val_smul]
      rw [negativeTwistMonomialPolynomial_ofFinsupp R n e a.val, MvPolynomial.smul_monomial,
          smul_eq_mul, mul_one]
    _ = _ := (Finset.sum_attach _ _).trans p.val.as_sum.symm

private def monomialMultiIndex (a : PolynomialExponent (n + 1) (e : ℤ)) : Fin (n + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => (a.val.val j).toNat

private theorem monomialMultiIndex_injective : Function.Injective (monomialMultiIndex n e) := by
  intro a b h
  apply Subtype.ext
  apply Subtype.ext
  funext j
  have hj := congrArg (fun t : Fin (n + 1) →₀ ℕ => t j) h
  change (a.val.val j).toNat = (b.val.val j).toNat at hj
  have ha := a.property j
  have hb := b.property j
  omega

private theorem negativeTwistMonomialPolynomial_eq_monomial
    (a : PolynomialExponent (n + 1) (e : ℤ)) :
    (negativeTwistMonomialPolynomial R n e a).val = MvPolynomial.monomial (monomialMultiIndex n e a) 1 := by
  let b := monomialMultiIndex n e a
  have hb : b.degree = e := by
    have hsum : ((∑ j, b j : ℕ) : ℤ) = e := by
      rw [Nat.cast_sum]
      change ∑ j, ((a.val.val j).toNat : ℤ) = e
      simp_rw [Int.toNat_of_nonneg (a.property _)]
      exact a.val.property
    rw [Finsupp.degree_eq_sum]
    exact_mod_cast hsum
  have he : polynomialExponentOfFinsupp n e b hb = a := by
    apply Subtype.ext
    apply Subtype.ext
    funext j
    change ((a.val.val j).toNat : ℤ) = a.val.val j
    exact Int.toNat_of_nonneg (a.property j)
  rw [← he]
  exact negativeTwistMonomialPolynomial_ofFinsupp R n e b hb

private theorem negativeTwistPolynomialLinearCombination_coeff
    (p : PolynomialExponent (n + 1) (e : ℤ) →₀ R) :
    AddMonoidAlgebra.coeff (negativeTwistPolynomialLinearCombination R n e p).val =
      Finsupp.mapDomain (monomialMultiIndex n e) p := by
  induction p using Finsupp.induction_linear with
  | zero => simp only [map_zero, Submodule.coe_zero, AddMonoidAlgebra.coeff_zero, Finsupp.mapDomain_zero]
  | add p q hp hq =>
    simp only [map_add, Submodule.coe_add, AddMonoidAlgebra.coeff_add, hp, hq, Finsupp.mapDomain_add]
  | single a r =>
    rw [negativeTwistPolynomialLinearCombination, Finsupp.linearCombination_single, SetLike.val_smul,
      negativeTwistMonomialPolynomial_eq_monomial, AddMonoidAlgebra.coeff_smul, Finsupp.mapDomain_single]
    exact Finsupp.smul_single_one _ _

/-- Coordinate monomial coefficients give a basis of the actual homogeneous
polynomial module over an arbitrary commutative base ring. -/
def negativeTwistPolynomialEquiv : (PolynomialExponent (n + 1) (e : ℤ) →₀ R) ≃ₗ[R] 𝒜 e :=
  LinearEquiv.ofBijective (negativeTwistPolynomialLinearCombination R n e) ⟨by
    intro p q hpq
    apply Finsupp.mapDomain_injective (monomialMultiIndex_injective n e)
    rw [← negativeTwistPolynomialLinearCombination_coeff R n e p,
      ← negativeTwistPolynomialLinearCombination_coeff R n e q, hpq],
    negativeTwistPolynomialLinearCombination_surjective R n e⟩

section Top

variable (m : ℕ)

local notation "N" => (m + 1)
local notation "K" => (m + 1 + 1)
local notation "ProjCover" => stdCoverPullback (𝟙 (projectiveSpace R (m + 1)))
local notation "ProjPres" t => negativeTwistingSectionPresheaf R N t
local notation "Complement" t => (-(K : ℤ) - -(t : ℤ))

/-- Multiplication by a homogeneous polynomial in the complementary degrees. -/
def negativeComplementaryPolynomialMultiplication (p : PolynomialExponent K (e : ℤ) →₀ R) :
    (PolynomialExponent K (Complement d) →₀ R) →ₗ[R]
      PolynomialExponent K (Complement (d + e)) →₀ R :=
  Finsupp.linearCombination R (negativeComplementaryMonomialMultiplication R m d e) p

set_option maxHeartbeats 1400000 in
/-- The top coefficient duality intertwines every actual homogeneous
polynomial morphism of negative twisting sheaves with complementary multiplication. -/
theorem actualNegativeTopDualEquiv_polynomial_natural (p : PolynomialExponent K (e : ℤ) →₀ R)
    (x : (ProjPres (d + e)).HSucc (ProjCover) m) :
    actualNegativeTopDualEquiv R m d
        (negativeTwistCechCohomologyMultiplication R N d e
          (negativeTwistPolynomialLinearCombination R N e p) m x) =
      (actualNegativeTopDualEquiv R m (d + e) x).comp
        (negativeComplementaryPolynomialMultiplication R (m := m) (d := d) (e := e) p) := by
  rw [← negativeTwistCechCohomologyMultiplicationAt_apply]
  unfold negativeComplementaryPolynomialMultiplication
  induction p using Finsupp.induction_linear with
  | zero => simp only [map_zero, LinearMap.comp_zero]
  | add p q hp hq => simp only [map_add, LinearMap.comp_add, hp, hq]
  | single a r =>
    simp only [negativeTwistPolynomialLinearCombination, Finsupp.linearCombination_single,
      map_smul, LinearMap.comp_smul, negativeTwistCechCohomologyMultiplicationAt_apply,
      actualNegativeTopDualEquiv_monomial_natural]

set_option maxHeartbeats 1400000 in
/-- In the canonical twist the geometric trace is evaluation against every
homogeneous polynomial in the complementary degree. -/
theorem actualNegativeCanonicalTrace_polynomial (p : PolynomialExponent K (e : ℤ) →₀ R)
    (x : (ProjPres (K + e)).HSucc (ProjCover) m) :
    actualNegativeCanonicalTrace R m
      (negativeTwistCechCohomologyMultiplication R N K e
        (negativeTwistPolynomialLinearCombination R N e p) m x) =
    actualNegativeTopDualEquiv R m (K + e) x
      (negativeComplementaryPolynomialMultiplication R (m := m) (d := K) (e := e) p
        (Finsupp.single (canonicalComplementaryMonomial m) 1)) := by
  rw [← negativeTwistCechCohomologyMultiplicationAt_apply]
  unfold negativeComplementaryPolynomialMultiplication
  induction p using Finsupp.induction_linear with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | single a r =>
    simp only [negativeTwistPolynomialLinearCombination, Finsupp.linearCombination_single,
      map_smul, LinearMap.smul_apply, negativeTwistCechCohomologyMultiplicationAt_apply,
      actualNegativeCanonicalTrace_monomial, negativeComplementaryMonomialMultiplication,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- At a negative twist of absolute degree `K + e`, the complementary
exponent vectors have degree `e`. -/
def complementaryPolynomialExponentEquiv :
    PolynomialExponent K (e : ℤ) ≃ PolynomialExponent K (Complement (K + e)) where
  toFun a := ⟨⟨a.val.val, a.val.property.trans (by omega)⟩, a.property⟩
  invFun a := ⟨⟨a.val.val, a.val.property.trans (by omega)⟩, a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem negativeComplementaryPolynomialMultiplication_unit
    (p : PolynomialExponent K (e : ℤ) →₀ R) :
    negativeComplementaryPolynomialMultiplication R (m := m) (d := K) (e := e) p
        (Finsupp.single (canonicalComplementaryMonomial m) 1) =
      Finsupp.domLCongr (R := R) (M := R) (complementaryPolynomialExponentEquiv (m := m) (e := e)) p := by
  induction p using Finsupp.induction_linear with
  | zero => simp only [negativeComplementaryPolynomialMultiplication, map_zero, LinearMap.zero_apply]
  | add p q hp hq =>
    simp only [negativeComplementaryPolynomialMultiplication, map_add, LinearMap.add_apply] at *
    rw [hp, hq]
  | single a r =>
    simp only [negativeComplementaryPolynomialMultiplication, Finsupp.linearCombination_single,
      LinearMap.smul_apply, negativeComplementaryMonomialMultiplication, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, Finsupp.domLCongr_single]
    rw [Finsupp.smul_single_one]
    congr 1
    apply Subtype.ext
    apply Subtype.ext
    funext j
    exact zero_add (a.val.val j)

/-- Standard top Čech cohomology of `O(-K-e)` is the linear dual of
actual homogeneous polynomials of degree `e`. -/
def actualNegativeTopHomogeneousDualEquiv :
    (ProjPres (K + e)).HSucc (ProjCover) m ≃ₗ[R]
      Module.Dual R (MvPolynomial.homogeneousSubmodule (Fin K) R e) :=
  (actualNegativeTopDualEquiv R m (K + e)).trans
    (((negativeTwistPolynomialEquiv R N e).symm.trans
      (Finsupp.domLCongr (R := R) (M := R) (complementaryPolynomialExponentEquiv (m := m) (e := e)))).dualMap)

set_option maxHeartbeats 1200000 in
/-- The perfect pairing with actual homogeneous polynomials is induced by
sheaf multiplication followed by the geometric canonical trace. -/
theorem actualNegativeTopHomogeneousDualEquiv_apply
    (x : (ProjPres (K + e)).HSucc (ProjCover) m)
    (p : MvPolynomial.homogeneousSubmodule (Fin K) R e) :
    actualNegativeTopHomogeneousDualEquiv R (m := m) (e := e) x p =
      actualNegativeCanonicalTrace R m (negativeTwistCechCohomologyMultiplication R N K e p m x) := by
  let E := negativeTwistPolynomialEquiv R N e
  let q := E.symm p
  have hp : negativeTwistPolynomialLinearCombination R N e q = p := E.apply_symm_apply p
  change actualNegativeTopDualEquiv R m (K + e) x
      (Finsupp.domLCongr (R := R) (M := R) (complementaryPolynomialExponentEquiv (m := m) (e := e)) q) = _
  rw [← negativeComplementaryPolynomialMultiplication_unit R (m := m) (e := e)]
  exact (actualNegativeCanonicalTrace_polynomial R (m := m) (e := e) q x).symm.trans
    (congrArg (fun z => actualNegativeCanonicalTrace R m
      (negativeTwistCechCohomologyMultiplication R N K e z m x)) hp)

end Top

end QtSelection.Geometry.Canonical.ProjectiveSpace
