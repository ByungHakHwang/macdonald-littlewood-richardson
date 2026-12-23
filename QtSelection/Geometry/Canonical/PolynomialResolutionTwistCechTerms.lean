import QtSelection.Geometry.Canonical.PolynomialResolutionTwistDualTerms
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Canonical.ProjectiveTwistCechDualFamilies
import QtSelection.Geometry.Cohomology.BicomplexRowTruncation

/-!
# Projective twist cohomology terms in the canonical dual resolution
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory CategoryTheory.Limits
open CochainComplex HomologicalComplex
open QtSelection.Geometry.Cohomology QtSelection.Algebra

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type u} [CommRing R] [hNontriv : Nontrivial R] {m lower len len' : ℕ}
  {M M' : FiniteGradedModule (polynomialHomogeneousGrade R (Fin (m + 1 + 1))) lower}

local notation "N" => (m + 1)
local notation "J" => ((m + 1 : ℕ) : ℤ)
local notation "CP" => projectiveSpace R (m + 1)
local notation "F" => (𝟙 CP) ≫ projectiveSpaceToSpec R N
local notation "Cover" => stdCoverPullback (𝟙 CP)
local notation "H" => projectiveOrderedCechIntHomologyFunctor R m
local notation "Neg" => projectiveTwistSheafBiproduct R m
local notation "Pos" => projectivePositiveTwistBiproduct R m
local notation "C" => polynomialResolutionTwistCochainComplex
local notation "D" => polynomialResolutionTwistDualComplex
local notation "B" => orderedSchemeCechBicomplex F (Scheme.OrderedAffineCover.U (Cover))
local notation "Row" => fun K q => bicomplexColumnCohomology (B K) q

section Transport

variable {I₁ I₂ : Type} [Fintype I₁] [Fintype I₂]

def projectiveTwistCechPairTransport
    {X Y : (CP).Modules} (a e : I₁ → ℕ) (ha : ∀ i, a i = m + 2 + e i)
    (n : X ≅ Neg a) (p : Pos e ≅ Y) :
    (H 0).obj Y ≃ₗ[R] Module.Dual R ((H J).obj X) :=
  ((H 0).mapIso p.symm).toLinearEquiv.trans
    ((projectiveTwistCechFamilyPair R m a e ha).trans ((H J).mapIso n).toLinearEquiv.dualMap)

omit hNontriv in
theorem projectiveTwistCechPairTransport_adjoint
    {X X' Y Y' : (CP).Modules} {a e : I₁ → ℕ} {b f : I₂ → ℕ}
    (ha : ∀ i, a i = m + 2 + e i) (hb : ∀ j, b j = m + 2 + f j)
    (n : X ≅ Neg a) (n' : X' ≅ Neg b) (p : Pos e ≅ Y) (p' : Pos f ≅ Y')
    (d : X ⟶ X') (d' : Y' ⟶ Y)
    (A : ∀ j i, ProjectiveTwistMatrixEntry R m (a i) (b j))
    (hn : d ≫ n'.hom = n.hom ≫ projectiveTwistSheafMatrixMap R m a b A)
    (hp : p'.hom ≫ d' =
      (projectivePositiveTwistSheafMatrixMap R m a e b f ha hb A : Pos f ⟶ Pos e) ≫ p.hom)
    (x : (H 0).obj Y') :
    projectiveTwistCechPairTransport a e ha n p ((H 0).map d' x) =
      ((H J).map d).hom.dualMap (projectiveTwistCechPairTransport b f hb n' p' x) := by
  let aN := projectiveTwistSheafMatrixMap R m a b A
  let aP := projectivePositiveTwistSheafMatrixMap R m a e b f ha hb A
  have hp' : d' ≫ p.inv = p'.inv ≫ aP := by
    apply (cancel_epi p'.hom).mp
    rw [← Category.assoc, hp, Category.assoc, p.hom_inv_id, p'.hom_inv_id_assoc]
    exact Category.comp_id _
  have hneg : (H J).map d ≫ (H J).map n'.hom = (H J).map n.hom ≫ (H J).map aN := by
    simpa only [Functor.map_comp, aN] using congrArg (fun g => (H J).map g) hn
  have hpos : (H 0).map d' ≫ (H 0).map p.inv = (H 0).map p'.inv ≫ (H 0).map aP := by
    simpa only [Functor.map_comp] using congrArg (fun g => (H 0).map g) hp'
  apply LinearMap.ext
  intro y
  change projectiveTwistCechFamilyPair R m a e ha (((H 0).map d' ≫ (H 0).map p.inv) x)
        ((H J).map n.hom y) =
    projectiveTwistCechFamilyPair R m b f hb ((H 0).map p'.inv x)
      (((H J).map d ≫ (H J).map n'.hom) y)
  rw [hpos, hneg]
  have h := projectiveTwistCechFamilyPair_positiveMatrix R m ha hb A ((H 0).map p'.inv x)
  exact congrArg (fun g : Module.Dual R ((H J).obj (Neg a)) => g ((H J).map n.hom y)) h

end Transport

variable (P : FiniteGradedFreeResolution M len) (hLower : m + 2 ≤ lower)

private def dualEquivOfZero {X Y : ModuleCat.{u} R} (hx : IsZero X) (hy : IsZero Y) :
    Y ≃ₗ[R] Module.Dual R X := by
  let _ : Subsingleton X := ModuleCat.isZero_iff_subsingleton.mp hx
  let _ : Subsingleton Y := ModuleCat.isZero_iff_subsingleton.mp hy
  refine LinearEquiv.ofBijective (0 : Y →ₗ[R] Module.Dual R X) ⟨fun _ _ _ => Subsingleton.elim _ _, ?_⟩
  intro g
  refine ⟨0, LinearMap.ext fun x => ?_⟩
  rw [Subsingleton.elim x (0 : X), map_zero, map_zero]

omit hNontriv in
private theorem negativeRow_isZero (p : ℤ) (hp : 0 < p) (q : ℤ) :
    IsZero ((H q).obj ((C P).X p)) :=
  (H q).map_isZero ((C P).isZero_of_isStrictlyLE 0 p hp)

omit hNontriv in
theorem polynomialResolutionTwistDualCech_isZero_negative (p : ℤ) (hp : p < 0) (q : ℤ) :
    IsZero ((H q).obj ((D P).X p)) := by
  let _ := polynomialResolutionTwistDualComplex_isStrictlyGE P
  exact (H q).map_isZero ((D P).isZero_of_isStrictlyGE 0 p hp)

def polynomialResolutionTwistCechPair (p : ℤ) :
    (H 0).obj ((D P).X p) ≃ₗ[R] Module.Dual R ((H J).obj ((C P).X (-p))) := by
  by_cases hp : 0 ≤ p
  · let i := p.toNat
    have h : (i : ℤ) = p := by dsimp [i]; omega
    exact projectiveTwistCechPairTransport (P.homogeneousBasis i).degree (polynomialResolutionTwistComplementDegree P i)
      (polynomialResolutionTwistComplementDegree_add P hLower i)
      (polynomialResolutionTwistCochainTermIso P (congrArg (fun z : ℤ => -z) h))
      (polynomialResolutionTwistDualTermIso P hLower h)
  · exact dualEquivOfZero (negativeRow_isZero P (-p) (by omega) J)
      (polynomialResolutionTwistDualCech_isZero_negative P p (by omega) 0)

theorem polynomialResolutionTwistCechPair_eq {i : ℕ} {p : ℤ} (h : (i : ℤ) = p) :
    polynomialResolutionTwistCechPair P hLower p =
      projectiveTwistCechPairTransport (P.homogeneousBasis i).degree (polynomialResolutionTwistComplementDegree P i)
        (polynomialResolutionTwistComplementDegree_add P hLower i)
        (polynomialResolutionTwistCochainTermIso P (congrArg (fun z : ℤ => -z) h))
        (polynomialResolutionTwistDualTermIso P hLower h) := by
  subst p
  simp only [polynomialResolutionTwistCechPair, Int.natCast_nonneg, dite_eq_left, Int.toNat_natCast]

include hNontriv hLower in
/-- The negative resolution terms have Čech cohomology only in projective top degree. -/
theorem polynomialResolutionTwistCechColumn_isZero
    (p q : ℤ) (hq : q ≠ J) : IsZero (((B (C P)).X p).homology q) := by
  by_cases hp : 0 < p
  · exact negativeRow_isZero P p hp q
  · let i := (-p).toNat
    have h : -(i : ℤ) = p := by dsimp [i]; omega
    let e := (H q).mapIso (polynomialResolutionTwistCochainTermIso P h)
    have hb (j : Fin (P.homogeneousBasis i).rank) : 0 < (P.homogeneousBasis i).degree j :=
      lt_of_lt_of_le (by omega : 0 < lower) ((P.homogeneousBasis i).le_degree j)
    exact (projectiveNegativeCechIntBiproduct_isZero R m (P.homogeneousBasis i).degree hb q hq).of_iso e

include hNontriv hLower in
/-- The canonical-dual resolution terms have Čech cohomology only in degree zero. -/
theorem polynomialResolutionTwistDualCechColumn_isZero
    (p q : ℤ) (hq : q ≠ 0) : IsZero (((B (D P)).X p).homology q) := by
  by_cases hp : 0 ≤ p
  · let i := p.toNat
    have h : (i : ℤ) = p := by dsimp [i]; omega
    let e := (H q).mapIso (polynomialResolutionTwistDualTermIso P hLower h)
    exact (projectivePositiveCechIntBiproduct_isZero R m (polynomialResolutionTwistComplementDegree P i) q hq)
      |>.of_iso e.symm
  · exact polynomialResolutionTwistDualCech_isZero_negative P p (by omega) q

include hNontriv hLower in
/-- The retained Čech column cohomologies of the negative resolution are projective over the base. -/
theorem polynomialResolutionTwistCechRow_projective (p : ℤ) :
    Projective ((Row (C P) J).X p) := by
  by_cases hp : 0 < p
  · exact (negativeRow_isZero P p hp J).projective
  · let i := (-p).toNat
    have h : -(i : ℤ) = p := by dsimp [i]; omega
    let e := (H J).mapIso (polynomialResolutionTwistCochainTermIso P h)
    exact Projective.of_iso e.symm (projectiveTwistCechFamily_projective R m (P.homogeneousBasis i).degree
      (polynomialResolutionTwistComplementDegree P i) (polynomialResolutionTwistComplementDegree_add P hLower i))

end QtSelection.Geometry.Canonical.ProjectiveSpace
