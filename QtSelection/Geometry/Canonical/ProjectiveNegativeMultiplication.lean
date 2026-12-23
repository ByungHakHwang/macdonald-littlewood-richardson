import QtSelection.Geometry.Canonical.ProjectiveNegativeSections
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme

/-!
# Homogeneous multiplication on negative projective twists

A homogeneous polynomial defines a morphism of twisting sheaves through its
ratios on the coordinate charts. On each coordinate intersection, the induced
map sends a homogeneous fraction to the fraction with its numerator multiplied
by the polynomial.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProjSpace Opposite HomogeneousLocalization
open Scheme.Modules Scheme.Modules.GlueOfCocycle

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u
variable (R : Type u) [CommRing R] (n d e : ℕ)

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
local notation "P" => projectiveSpace R n
local notation "U" => twistingCover R n
local notation "c" => negativeTwistingCocycle R n
local notation "t" => twistingCocycle R n

private theorem negativeTwistMultiplier_transition
    (p : 𝒜 e) (i j : ULift.{u} (Fin (n + 1))) {W : (P).Opens} (h : W ≤ U i ⊓ U j) :
    rO (h.trans inf_le_left) (homogeneousRatioSection R n e p i.down) * rO h ((c (d + e)).u i j) =
      rO h ((c d).u i j) * rO (h.trans inf_le_right) (homogeneousRatioSection R n e p j.down) := by
  let v := rO h (rO (le_of_eq (inf_comm (U i) (U j))) ((t).u j i))
  let u := rO h ((t).u i j)
  let z := rO (h.trans inf_le_right) (homogeneousRatioSection R n e p j.down)
  have huv : u * v = 1 := by
    have hmul := congrArg (rO h) ((t).mul_symm i j)
    rwa [map_mul, map_one] at hmul
  have hpoly : rO (h.trans inf_le_left) (homogeneousRatioSection R n e p i.down) = u ^ e * z := by
    change _ = rO h (rO inf_le_left (coordinateRatioSection R n i.down j.down)) ^ e * z
    rw [rO_rO]
    exact homogeneousRatioSection_transition R n e p i.down j.down _ _
  rw [hpoly]
  change u ^ e * z * rO h ((rO (le_of_eq (inf_comm (U i) (U j))) ((t).u j i)) ^ (d + e)) =
    rO h ((rO (le_of_eq (inf_comm (U i) (U j))) ((t).u j i)) ^ d) * z
  simp only [map_pow]
  change u ^ e * z * v ^ (d + e) = v ^ d * z
  calc
    _ = (u * v) ^ e * (v ^ d * z) := by rw [pow_add, mul_pow]; ring
    _ = _ := by rw [huv, one_pow, one_mul]

/-- Multiplication by a homogeneous polynomial on sections of negative
projective twists. Locally it multiplies by `p / Xᵢ^e`. -/
def negativeTwistMultiplicationSections (p : 𝒜 e) (T : (P).Opens) :
    Γ(glueOfCocycle (c (d + e)), T) →+ Γ(glueOfCocycle (c d), T) where
  toFun s := glueMk (c d) T (fun i =>
    rO inf_le_right (homogeneousRatioSection R n e p i.down) * glueComponent (c (d + e)) T i s) <| by
      intro i j
      simp only [map_mul, rO_rO]
      rw [glueComponent_transition (c (d + e)) T i j s]
      let W := T ⊓ (U i ⊓ U j)
      let h : W ≤ U i ⊓ U j := inf_le_right
      have hp := negativeTwistMultiplier_transition R n d e p i j h
      calc
        _ = (rO (h.trans inf_le_left) (homogeneousRatioSection R n e p i.down) *
            rO h ((c (d + e)).u i j)) * rO (leTj T i j) (glueComponent (c (d + e)) T j s) :=
          (mul_assoc _ _ _).symm
        _ = _ := by rw [hp, mul_assoc]
  map_zero' := by
    apply glue_ext (c d)
    intro i
    rw [glueComponent_glueMk, map_zero, mul_zero, map_zero]
  map_add' s₁ s₂ := by
    apply glue_ext (c d)
    intro i
    change glueComponent (c d) T i (glueMk (c d) T _ _) =
      glueComponent (c d) T i (glueMk (c d) T _ _ + glueMk (c d) T _ _)
    simp only [glueComponent_glueMk, map_add, mul_add]

private theorem negativeTwistMultiplicationSections_restrict (p : 𝒜 e)
    {T S : (P).Opens} (h : S ≤ T) (x : Γ(glueOfCocycle (c (d + e)), T)) :
    negativeTwistMultiplicationSections R n d e p S
        ((glueOfCocycle (c (d + e))).presheaf.map (homOfLE h).op x) =
      (glueOfCocycle (c d)).presheaf.map (homOfLE h).op
        (negativeTwistMultiplicationSections R n d e p T x) := by
  apply glue_ext (c d)
  intro i
  dsimp only [negativeTwistMultiplicationSections, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [glueComponent_glueMk, glueComponent_map, glueComponent_map,
    glueComponent_glueMk, map_mul, rO_rO]

private theorem negativeTwistMultiplicationSections_smul (p : 𝒜 e)
    (T : (P).Opens) (r : Γ(P, T)) (s : Γ(glueOfCocycle (c (d + e)), T)) :
    negativeTwistMultiplicationSections R n d e p T (r • s) =
      r • negativeTwistMultiplicationSections R n d e p T s := by
  apply glue_ext (c d)
  intro i
  dsimp only [negativeTwistMultiplicationSections, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [glueComponent_glueMk, glueComponent_smul, glueComponent_smul, glueComponent_glueMk]
  ring

/-- Multiplication by a homogeneous polynomial is an actual morphism of
projective twisting sheaves. -/
def negativeTwistMultiplication (p : 𝒜 e) :
    glueOfCocycle (c (d + e)) ⟶ glueOfCocycle (c d) :=
  ⟨PresheafOfModules.homMk
    { app := fun T => AddCommGrpCat.ofHom (negativeTwistMultiplicationSections R n d e p T.unop)
      naturality := by
        intro T S f
        ext x
        exact negativeTwistMultiplicationSections_restrict R n d e p (leOfHom f.unop) x }
    (fun T r s => negativeTwistMultiplicationSections_smul R n d e p T.unop r s)⟩

open ProjSpaceCech
open scoped ProjSpaceCech.GradedModule

attribute [local instance] GradedModule.acg GradedModule.modR GradedModule.Frac.setoid
  GradedModule.sec.instAddCommGroup GradedModule.sec.instModule

local notation "S" => GradedModule.FD R n (-((d + e : ℕ) : ℤ))
local notation "T" => GradedModule.FD R n (-(d : ℤ))
local notation "F" => GradedModule.free R n
local notation "X" => (MvPolynomial.X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R)

/-- Polynomial multiplication preserving the shifted grading. -/
def negativeTwistPolynomialHom (p : 𝒜 e) : GradedModule.Hom S T where
  toLinearMap :=
    { toFun := fun a => p.val * (show MvPolynomial (Fin (n + 1)) R from a)
      map_add' := fun a b => mul_add p.val a b
      map_smul' := fun r a => mul_smul_comm r p.val a }
  mem_grade k a ha := by
    let b : MvPolynomial (Fin (n + 1)) R := a
    change b ∈ GradedModule.freeGrade R n (k + -((d + e : ℕ) : ℤ)) at ha
    change p.val * b ∈ GradedModule.freeGrade R n (k + -(d : ℤ))
    by_cases hk : 0 ≤ k + -((d + e : ℕ) : ℤ)
    · rw [GradedModule.freeGrade_of_nonneg R n hk] at ha
      rw [GradedModule.freeGrade_of_nonneg R n (by omega), MvPolynomial.mem_homogeneousSubmodule]
      have hdeg : (k + -(d : ℤ)).toNat = e + (k + -((d + e : ℕ) : ℤ)).toNat := by omega
      rw [hdeg]
      exact (show p.val.IsHomogeneous e from p.property).mul ha
    · have hb : b = 0 := by simpa only [GradedModule.freeGrade, hk, ite_false, Submodule.mem_bot] using ha
      simp [hb]
  xMul_comm j := by
    ext a
    let b : MvPolynomial (Fin (n + 1)) R := a
    change p.val * (X j * b) = X j * (p.val * b)
    ring

/-- In every localized degree-zero ring, multiplying the shifted numerator
by `p` multiplies the regular coefficient by `p / Xᵢ^e`. -/
theorem negativeTwistingCoefficientEquiv_polynomial
    (p : 𝒜 e) {I : Finset (Fin (n + 1))} (i : Fin (n + 1)) (hi : i ∈ I)
    (z : GradedModule.sec S I) :
    (show Γ(P, coordinateIntersection R n I) from
      negativeTwistingCoefficientEquiv R n d i hi ((negativeTwistPolynomialHom R n d e p).secMap I z)) =
      rO (coordinateIntersection_le_standardOpen R n hi) (homogeneousRatioSection R n e p i) *
        (show Γ(P, coordinateIntersection R n I) from
          negativeTwistingCoefficientEquiv R n (d + e) i hi z) := by
  obtain ⟨q, rfl⟩ := Quotient.exists_rep z
  let g := negativeTwistPolynomialHom R n d e p
  let q' : GradedModule.Frac T I := ⟨q.denExp, q.hden, g.toLinearMap q.num, g.mem_grade _ _ q.hnum⟩
  let qnum : MvPolynomial (Fin (n + 1)) R := q.num
  let a := negativeShiftRaiseFrac R n d i q'
  let b := negativeShiftRaiseFrac R n (d + e) i q
  let v := coordinateIntersection R n I
  let r : Γ(P, v) := rO (coordinateIntersection_le_standardOpen R n hi)
    (homogeneousRatioSection R n e p i)
  change (show Γ(P, v) from negativeTwistingCoefficientEquiv R n d i hi (GradedModule.sec.mk T I q')) =
    r * (show Γ(P, v) from negativeTwistingCoefficientEquiv R n (d + e) i hi (GradedModule.sec.mk S I q))
  have ha : (show Γ(P, v) from negativeTwistingCoefficientEquiv R n d i hi (GradedModule.sec.mk T I q')) =
      unitFreeFractionEquiv R n I ⟨i, hi⟩ (GradedModule.sec.mk F I a) :=
    congrArg (unitFreeFractionEquiv R n I ⟨i, hi⟩)
      (negativeShiftCoordinateEquiv_apply_mk R n d i hi q')
  have hb : (show Γ(P, v) from negativeTwistingCoefficientEquiv R n (d + e) i hi (GradedModule.sec.mk S I q)) =
      unitFreeFractionEquiv R n I ⟨i, hi⟩ (GradedModule.sec.mk F I b) :=
    congrArg (unitFreeFractionEquiv R n I ⟨i, hi⟩)
      (negativeShiftCoordinateEquiv_apply_mk R n (d + e) i hi q)
  rw [ha, hb]
  apply Subtype.ext
  funext x
  let point : ProjectiveSpectrum 𝒜 := x.val
  have : point.asHomogeneousIdeal.toIdeal.IsPrime := point.isPrime
  let Ux := point.asHomogeneousIdeal.toIdeal.primeCompl
  have hx : X i ∈ Ux := coordinateIntersection_le_standardOpen R n hi x.property
  let den : Ux := ⟨∏ j, X j ^ q.denExp j,
    coordinateMonomial_mem_of_supported R n Ux I q.denExp q.hden
      (fun j hj => coordinateIntersection_le_standardOpen R n (i := j) hj x.property)⟩
  let sa : HomogeneousLocalization 𝒜 Ux :=
    (unitFreeFractionEquiv R n I ⟨i, hi⟩ (GradedModule.sec.mk F I a)).val x
  let sb : HomogeneousLocalization 𝒜 Ux :=
    (unitFreeFractionEquiv R n I ⟨i, hi⟩ (GradedModule.sec.mk F I b)).val x
  let sr : HomogeneousLocalization 𝒜 Ux := r.val x
  have hsa : sa.val = Localization.mk (X i ^ d * (p.val * qnum)) den :=
    unitFreeFractionEquiv_apply_mk_val R n I ⟨i, hi⟩ a x
  have hsb : sb.val = Localization.mk (X i ^ (d + e) * qnum) den :=
    unitFreeFractionEquiv_apply_mk_val R n I ⟨i, hi⟩ b x
  have hsr : sr.val = Localization.mk p.val ⟨X i ^ e, pow_mem hx e⟩ := rfl
  apply HomogeneousLocalization.val_injective
  change sa.val = (sr * sb).val
  rw [HomogeneousLocalization.val_mul, hsa, hsb, hsr, Localization.mk_mul,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp only [Submonoid.coe_one, Submonoid.coe_mul, one_mul, pow_add]; ring⟩

private theorem negativeTwistMultiplicationSections_frame_restrict (p : 𝒜 e)
    {V : (P).Opens} (i : ULift.{u} (Fin (n + 1))) (hi : V ≤ U i) :
    negativeTwistMultiplicationSections R n d e p V
        ((glueOfCocycle (c (d + e))).presheaf.map (homOfLE hi).op (glueFrame (c (d + e)) i)) =
      rO hi (homogeneousRatioSection R n e p i.down) •
        (glueOfCocycle (c d)).presheaf.map (homOfLE hi).op (glueFrame (c d) i) := by
  apply glue_ext (c d)
  intro j
  dsimp only [negativeTwistMultiplicationSections, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [glueComponent_glueMk, glueComponent_smul, glueComponent_map, glueComponent_map,
    glueComponent_glueFrame, glueComponent_glueFrame]
  simp only [rO_rO]
  rw [mul_comm (rO (inf_le_left.trans hi) (homogeneousRatioSection R n e p i.down))]
  exact negativeTwistMultiplier_transition R n d e p j i (le_inf inf_le_right (inf_le_left.trans hi))

/-- The actual sheaf multiplication agrees with multiplying the numerator of
a homogeneous fraction on every coordinate intersection. -/
theorem negativeTwistMultiplicationSections_equivAt (p : 𝒜 e) {I : Finset (Fin (n + 1))}
    (i : Fin (n + 1)) (hi : i ∈ I) (z : GradedModule.sec S I) :
    negativeTwistMultiplicationSections R n d e p (coordinateIntersection R n I)
      (negativeTwistingSectionEquivAt R n (d + e) i hi z) =
    negativeTwistingSectionEquivAt R n d i hi ((negativeTwistPolynomialHom R n d e p).secMap I z) := by
  let V := coordinateIntersection R n I
  let h : V ≤ U (ULift.up i) := coordinateIntersection_le_standardOpen R n hi
  let cs : Γ(P, V) := negativeTwistingCoefficientEquiv R n (d + e) i hi z
  let ct : Γ(P, V) := negativeTwistingCoefficientEquiv R n d i hi
    ((negativeTwistPolynomialHom R n d e p).secMap I z)
  let fs : Γ(glueOfCocycle (c (d + e)), V) := (glueOfCocycle (c (d + e))).presheaf.map
    (homOfLE h).op (glueFrame (c (d + e)) (ULift.up i))
  let ft : Γ(glueOfCocycle (c d), V) := (glueOfCocycle (c d)).presheaf.map
    (homOfLE h).op (glueFrame (c d) (ULift.up i))
  change negativeTwistMultiplicationSections R n d e p V (cs • fs) = ct • ft
  rw [negativeTwistMultiplicationSections_smul,
    negativeTwistMultiplicationSections_frame_restrict R n d e p (ULift.up i) h, ← mul_smul]
  apply congrArg (· • ft)
  rw [mul_comm]
  exact (negativeTwistingCoefficientEquiv_polynomial R n d e p i hi z).symm

end QtSelection.Geometry.Canonical.ProjectiveSpace
