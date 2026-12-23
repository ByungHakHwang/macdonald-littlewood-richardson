import QtSelection.Algebra.FiniteDependentMatrixDual
import QtSelection.Geometry.Canonical.ProjectivePositiveCohomology
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Canonical.ProjectiveTwistMatrixEntry

/-!
# Projective trace duality for finite matrices of twists

Finite products of top standard Čech cohomology pair perfectly with the
complementary positive global section modules by the sum of canonical
traces. Homogeneous polynomial matrices act adjointly to their transposes.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProjSpace Scheme.Modules
open QtSelection.Geometry.Canonical.ProjectiveCech

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u i j
variable (R : Type u) [CommRing R] (m : ℕ)

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "N" => (m + 1)
local notation "K" => (m + 1 + 1)
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin K) R
local notation "P" => projectiveSpace R (m + 1)
local notation "Cover" => stdCoverPullback (𝟙 P)
local notation "S" => (𝟙 P) ≫ projectiveSpaceToSpec R N
private abbrev complementaryCoefficients (t : ℕ) := PolynomialExponent K (-(K : ℤ) - -(t : ℤ)) →₀ R

-- `Top t` is the top Čech cohomology group of a negative twist, and `Global t` is the module of
-- global sections of a positive twist. These are notations, because the value of an abbreviation
-- would abstract the instance proof of `P`, and each comparison with a lemma would unfold `HSucc`.
set_option quotPrecheck false in
local notation:max "Top" t:max => (negativeTwistingSectionPresheaf R (m + 1) t).HSucc (Cover) m
local notation:max "Global" t:max => sectionModuleOverBase (S) (positiveTwistingSheaf R (m + 1) t) ⊤
local notation "Comp" => complementaryCoefficients R m

private def positiveTwistGlobalModelEquiv (a e : ℕ) (ha : a = K + e) :
    Global e ≃ₗ[R] Comp a := by
  subst a
  exact ((actualPositiveTwistGlobalSectionsEquiv R m e).trans (negativeTwistPolynomialEquiv R N e).symm).trans
    (Finsupp.domLCongr (R := R) (M := R) (complementaryPolynomialExponentEquiv (m := m) (e := e)))

/-- The top classes of a sufficiently negative twist are perfectly dual
to the global sections of its complementary positive twist. -/
def projectiveTopGlobalDualEquiv (a e : ℕ) (ha : a = K + e) :
    Top a ≃ₗ[R] Module.Dual R (Global e) :=
  (actualNegativeTopDualEquiv R m a).trans (positiveTwistGlobalModelEquiv R m a e ha).dualMap

/-- Evaluation of this pairing is multiplication by the actual homogeneous
polynomial of the global section, followed by the geometric canonical trace. -/
theorem projectiveTopGlobalDualEquiv_apply (e : ℕ) (x : Top (K + e)) (s : Global e) :
    projectiveTopGlobalDualEquiv R m (K + e) e rfl x s =
      actualNegativeCanonicalTrace R m
        (negativeTwistCechCohomologyMultiplication R N K e
          (actualPositiveTwistGlobalSectionsEquiv R m e s) m x) :=
  actualNegativeTopHomogeneousDualEquiv_apply R (m := m) (e := e) x
    (actualPositiveTwistGlobalSectionsEquiv R m e s)

/-- An entry acts on the top classes by the actual sheaf morphism
induced by its homogeneous polynomial. -/
def projectiveTwistMatrixEntryTop {a b : ℕ} (p : ProjectiveTwistMatrixEntry R m a b) :
    Top a →ₗ[R] Top b := by
  rcases p with _ | ⟨e, he, p⟩
  · exact 0
  · subst a
    exact negativeTwistCechCohomologyMultiplication R N b e p m

/-- The contravariant entry on the complementary global section modules
is homogeneous polynomial multiplication in their monomial coordinates. -/
def projectiveTwistMatrixEntryGlobal {a b e₁ e₂ : ℕ} (ha : a = K + e₁) (hb : b = K + e₂)
    (p : ProjectiveTwistMatrixEntry R m a b) : Global e₂ →ₗ[R] Global e₁ := by
  rcases p with _ | ⟨d, hd, p⟩
  · exact 0
  · revert ha
    subst a
    intro ha
    exact (positiveTwistGlobalModelEquiv R m (b + d) e₁ ha).symm.toLinearMap.comp
      ((negativeComplementaryPolynomialMultiplication R (m := m) (d := b) (e := d)
        ((negativeTwistPolynomialEquiv R N d).symm p)).comp
          (positiveTwistGlobalModelEquiv R m b e₂ hb).toLinearMap)

set_option maxHeartbeats 1600000 in
/-- Each actual coordinate polynomial map is adjoint to its map on the
complementary global sections. -/
theorem projectiveTwistMatrixEntry_adjoint {a b e₁ e₂ : ℕ} (ha : a = K + e₁) (hb : b = K + e₂)
    (p : ProjectiveTwistMatrixEntry R m a b) (x : Top a) :
    projectiveTopGlobalDualEquiv R m b e₂ hb (projectiveTwistMatrixEntryTop R m p x) =
      (projectiveTopGlobalDualEquiv R m a e₁ ha x).comp (projectiveTwistMatrixEntryGlobal R m ha hb p) := by
  rcases p with _ | ⟨d, hd, p⟩
  · simp [projectiveTwistMatrixEntryTop, projectiveTwistMatrixEntryGlobal]
  · revert ha
    subst a
    intro ha
    apply LinearMap.ext
    intro s
    let f := positiveTwistGlobalModelEquiv R m b e₂ hb
    let g := positiveTwistGlobalModelEquiv R m (b + d) e₁ ha
    let E := negativeTwistPolynomialEquiv R N d
    let q := E.symm p
    let mul := negativeComplementaryPolynomialMultiplication R (m := m) (d := b) (e := d) q
    change actualNegativeTopDualEquiv R m b
        (negativeTwistCechCohomologyMultiplication R N b d p m x) (f s) =
      actualNegativeTopDualEquiv R m (b + d) x (g (g.symm (mul (f s))))
    rw [g.apply_symm_apply]
    have hq : negativeTwistPolynomialLinearCombination R N d q = p := E.apply_symm_apply p
    calc
      _ = actualNegativeTopDualEquiv R m b
          (negativeTwistCechCohomologyMultiplication R N b d
            (negativeTwistPolynomialLinearCombination R N d q) m x) (f s) :=
        congrArg (fun u => actualNegativeTopDualEquiv R m b
          (negativeTwistCechCohomologyMultiplication R N b d u m x) (f s)) hq.symm
      _ = _ := LinearMap.congr_fun
        (actualNegativeTopDualEquiv_polynomial_natural R (m := m) (d := b) (e := d) q x) (f s)

open scoped ProjSpaceCech.GradedModule
open AlgebraicCurves.Cohomology.Cech.Proofs.ProjSpaceCech_GradedModule_nonempty_HEquiv_FD.ProjSpaceCech
  (GradedModule.Xprod GradedModule.Xprod_mul)

private def complementaryExponentFor (a e : ℕ) (ha : a = K + e) :
    PolynomialExponent K (e : ℤ) ≃ PolynomialExponent K (-(K : ℤ) - -(a : ℤ)) where
  toFun x := ⟨⟨x.val.val, x.val.property.trans (by omega)⟩, x.property⟩
  invFun x := ⟨⟨x.val.val, x.val.property.trans (by omega)⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def complementaryPolynomialOfCoefficients (a e : ℕ) (ha : a = K + e) :
    Comp a ≃ₗ[R] 𝒜 e :=
  (Finsupp.domLCongr (R := R) (M := R) (complementaryExponentFor m a e ha).symm).trans
    (negativeTwistPolynomialEquiv R N e)

set_option maxRecDepth 2200 in
private theorem modelEquiv_symm_toPolynomial (a e : ℕ) (ha : a = K + e) (q : Comp a) :
    actualPositiveTwistGlobalSectionsEquiv R m e ((positiveTwistGlobalModelEquiv R m a e ha).symm q) =
      complementaryPolynomialOfCoefficients R m a e ha q := by
  subst a
  let E := actualPositiveTwistGlobalSectionsEquiv R m e
  let p := complementaryPolynomialOfCoefficients R m (K + e) e rfl q
  change E (E.symm p) = p
  exact E.apply_symm_apply _

private theorem complementaryPolynomialOfCoefficients_single {a e : ℕ} (ha : a = K + e)
    (q : PolynomialExponent K (-(K : ℤ) - -(a : ℤ))) (r : R) :
    complementaryPolynomialOfCoefficients R m a e ha (Finsupp.single q r) =
      r • negativeTwistMonomialPolynomial R N e ((complementaryExponentFor m a e ha).symm q) := by
  change negativeTwistPolynomialLinearCombination R N e
    (Finsupp.domLCongr (R := R) (M := R) (complementaryExponentFor m a e ha).symm (Finsupp.single q r)) = _
  rw [Finsupp.domLCongr_single, negativeTwistPolynomialLinearCombination, Finsupp.linearCombination_single]

private theorem complementaryEntryMonomial_val {b d e₁ e₂ : ℕ}
    (ha : b + d = K + e₁) (hb : b = K + e₂)
    (x : PolynomialExponent K (d : ℤ)) (y : PolynomialExponent K (-(K : ℤ) - -(b : ℤ))) :
    (complementaryPolynomialOfCoefficients R m (b + d) e₁ ha
      (negativeComplementaryMonomialMultiplication R m b d x (Finsupp.single y 1))).val =
    (negativeTwistMonomialPolynomial R N d x).val *
      (complementaryPolynomialOfCoefficients R m b e₂ hb (Finsupp.single y 1)).val := by
  rw [show negativeComplementaryMonomialMultiplication R m b d x (Finsupp.single y 1) =
    Finsupp.single (negativeComplementaryMonomial m b d x y) 1 from Finsupp.mapDomain_single]
  rw [complementaryPolynomialOfCoefficients_single, complementaryPolynomialOfCoefficients_single, one_smul, one_smul]
  change GradedModule.Xprod (fun j => (y.val.val j + x.val.val j).toNat) =
    GradedModule.Xprod (fun j => (x.val.val j).toNat) * GradedModule.Xprod (fun j => (y.val.val j).toNat)
  rw [GradedModule.Xprod_mul]
  apply congrArg (GradedModule.Xprod (R := R))
  funext j
  have hx := x.property j
  have hy := y.property j
  change (y.val.val j + x.val.val j).toNat = (x.val.val j).toNat + (y.val.val j).toNat
  omega

private theorem complementaryEntryPolynomial_val {b d e₁ e₂ : ℕ}
    (ha : b + d = K + e₁) (hb : b = K + e₂)
    (p : PolynomialExponent K (d : ℤ) →₀ R) (q : Comp b) :
    (complementaryPolynomialOfCoefficients R m (b + d) e₁ ha
      (negativeComplementaryPolynomialMultiplication R (m := m) (d := b) (e := d) p q)).val =
    (negativeTwistPolynomialLinearCombination R N d p).val *
      (complementaryPolynomialOfCoefficients R m b e₂ hb q).val := by
  unfold negativeComplementaryPolynomialMultiplication
  induction p using Finsupp.induction_linear with
  | zero => simp only [map_zero, LinearMap.zero_apply, Submodule.coe_zero, zero_mul]
  | add p p' hp hp' =>
    simp only [map_add, LinearMap.add_apply, Submodule.coe_add, add_mul, hp, hp']
  | single x r =>
    let A := complementaryPolynomialOfCoefficients R m (b + d) e₁ ha
    let B := complementaryPolynomialOfCoefficients R m b e₂ hb
    let M := negativeComplementaryMonomialMultiplication R m b d x
    let u := (negativeTwistMonomialPolynomial R N d x).val
    have h : (A (M q)).val = u * (B q).val := by
      induction q using Finsupp.induction_linear with
      | zero => simp only [map_zero, Submodule.coe_zero, mul_zero]
      | add q q' hq hq' => simp only [map_add, Submodule.coe_add, mul_add, hq, hq']
      | single y c =>
        rw [← Finsupp.smul_single_one y c, M.map_smul, A.map_smul, B.map_smul]
        exact (congrArg (c • ·) (complementaryEntryMonomial_val R m ha hb x y)).trans
          (mul_smul_comm c u (B (Finsupp.single y 1)).val).symm
    simp only [negativeTwistPolynomialLinearCombination, Finsupp.linearCombination_single,
      LinearMap.smul_apply]
    change (A (r • M q)).val = (r • u) * (B q).val
    rw [A.map_smul]
    change r • (A (M q)).val = (r • u) * (B q).val
    rw [h, smul_mul_assoc]

/-- In actual homogeneous global sections, the complementary transpose
entry is ordinary multiplication by the same coordinate polynomial. -/
theorem projectiveTwistMatrixEntryGlobal_apply_polynomial {b d e₁ e₂ : ℕ}
    (ha : b + d = K + e₁) (hb : b = K + e₂) (p : 𝒜 d) (s : Global e₂) :
    (actualPositiveTwistGlobalSectionsEquiv R m e₁
      (projectiveTwistMatrixEntryGlobal R m ha hb
        (ProjectiveTwistMatrixEntry.polynomial d rfl p) s)).val =
      p.val * (actualPositiveTwistGlobalSectionsEquiv R m e₂ s).val := by
  let E := negativeTwistPolynomialEquiv R N d
  let q := E.symm p
  let u := positiveTwistGlobalModelEquiv R m b e₂ hb s
  let v := negativeComplementaryPolynomialMultiplication R (m := m) (d := b) (e := d) q u
  change (actualPositiveTwistGlobalSectionsEquiv R m e₁
    ((positiveTwistGlobalModelEquiv R m (b + d) e₁ ha).symm v)).val = _
  rw [modelEquiv_symm_toPolynomial]
  have hq : negativeTwistPolynomialLinearCombination R N d q = p := E.apply_symm_apply p
  have hu := modelEquiv_symm_toPolynomial R m b e₂ hb u
  rw [LinearEquiv.symm_apply_apply] at hu
  exact (complementaryEntryPolynomial_val R m ha hb q u).trans
    (congrArg₂ (· * ·) (congrArg Subtype.val hq) (congrArg Subtype.val hu.symm))

section Matrix

variable {I : Type i} {J : Type j} [Fintype I] [Fintype J]

/-- Finite sums of the actual trace evaluations give a perfect pairing for
finite families of projective twists. -/
def projectiveTwistFamilyDualEquiv (a e : I → ℕ) (ha : ∀ i, a i = K + e i) :
    (∀ i, Top (a i)) ≃ₗ[R] Module.Dual R (∀ i, Global (e i)) :=
  (LinearEquiv.piCongrRight (fun i => projectiveTopGlobalDualEquiv R m (a i) (e i) (ha i))).trans
    (QtSelection.finitePiDualEquiv R (fun i => Global (e i)))

set_option maxRecDepth 2200 in
/-- On a finite family, evaluation is the sum of geometric canonical traces. -/
theorem projectiveTwistFamilyDualEquiv_apply (e : I → ℕ)
    (x : ∀ i, Top (K + e i)) (s : ∀ i, Global (e i)) :
    projectiveTwistFamilyDualEquiv R m (fun i => K + e i) e (fun _ => rfl) x s =
      ∑ i, actualNegativeCanonicalTrace R m
        (negativeTwistCechCohomologyMultiplication R N K (e i)
          (actualPositiveTwistGlobalSectionsEquiv R m (e i) (s i)) m (x i)) := by
  change QtSelection.finitePiDualEquiv R (fun i => Global (e i))
      (fun i => projectiveTopGlobalDualEquiv R m (K + e i) (e i) rfl (x i)) s = _
  calc
    _ = ∑ i, projectiveTopGlobalDualEquiv R m (K + e i) (e i) rfl (x i) (s i) :=
      QtSelection.finitePiDualEquiv_apply R (fun i => Global (e i)) _ s
    _ = _ := Finset.sum_congr rfl (fun i _ => projectiveTopGlobalDualEquiv_apply R m (e i) (x i) (s i))

/-- The matrix of actual twist morphisms acts on each finite family of
top cohomology groups by its componentwise sums. -/
def projectiveTwistMatrixTop (a : I → ℕ) (b : J → ℕ)
    (p : ∀ j i, ProjectiveTwistMatrixEntry R m (a i) (b j)) :
    (∀ i, Top (a i)) →ₗ[R] ∀ j, Top (b j) :=
  QtSelection.finiteDependentMatrixMap R _ _ (fun j i => projectiveTwistMatrixEntryTop R m (p j i))

/-- The transposed homogeneous matrix acts on complementary global sections. -/
def projectiveTwistMatrixGlobal {a e₁ : I → ℕ} {b e₂ : J → ℕ}
    (ha : ∀ i, a i = K + e₁ i) (hb : ∀ j, b j = K + e₂ j)
    (p : ∀ j i, ProjectiveTwistMatrixEntry R m (a i) (b j)) :
    (∀ j, Global (e₂ j)) →ₗ[R] ∀ i, Global (e₁ i) :=
  QtSelection.finiteDependentMatrixMap R _ _
    (fun i j => projectiveTwistMatrixEntryGlobal R m (ha i) (hb j) (p j i))

/-- Finite matrix maps on the actual top classes are adjoint to the
transposed homogeneous matrix on complementary global sections. -/
theorem projectiveTwistFamilyDualEquiv_matrix_natural {a e₁ : I → ℕ} {b e₂ : J → ℕ}
    (ha : ∀ i, a i = K + e₁ i) (hb : ∀ j, b j = K + e₂ j)
    (p : ∀ j i, ProjectiveTwistMatrixEntry R m (a i) (b j)) (x : ∀ i, Top (a i)) :
    projectiveTwistFamilyDualEquiv R m b e₂ hb (projectiveTwistMatrixTop R m a b p x) =
      (projectiveTwistFamilyDualEquiv R m a e₁ ha x).comp (projectiveTwistMatrixGlobal R m ha hb p) := by
  have key := QtSelection.finitePiDualEquiv_matrixMap_adjoint R (fun i ↦ Global (e₁ i))
    (fun j ↦ Global (e₂ j))
    (fun i ↦ projectiveTopGlobalDualEquiv R m (a i) (e₁ i) (ha i))
    (fun j ↦ projectiveTopGlobalDualEquiv R m (b j) (e₂ j) (hb j))
    (fun j i ↦ projectiveTwistMatrixEntryTop R m (p j i))
    (fun i j ↦ projectiveTwistMatrixEntryGlobal R m (ha i) (hb j) (p j i))
    (fun i j t ↦ projectiveTwistMatrixEntry_adjoint R m (ha i) (hb j) (p j i) t) x
  delta projectiveTwistFamilyDualEquiv projectiveTwistMatrixTop projectiveTwistMatrixGlobal
  with_reducible_and_instances exact key

end Matrix
end QtSelection.Geometry.Canonical.ProjectiveSpace
