import QtSelection.Geometry.Canonical.ProjectivePositiveCohomology
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme

/-!
# Coordinate formulas for positive projective global sections

The homogeneous polynomial correspondence sends a degree-`d` polynomial
to the section whose coefficient on the `i`-th chart is `p / Xᵢ^d`.
-/

noncomputable section

open scoped ProjSpaceCech.GradedModule ProjSpaceCech.Twist
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProjSpace HomogeneousLocalization Opposite
open ProjSpaceCech Scheme.Modules Scheme.Modules.GlueOfCocycle
open QtSelection.Geometry.Canonical.ProjectiveCech
open QtSelection.Geometry.Cohomology.IncreasingCech
open AlgebraicCurves.Cohomology.Cech.Proofs
open OModulePresheaf_cechFinite_unit_of_isClosedImmersion_proj.AlgebraicGeometry.ProjSpace
open ProjSpaceCech_Twist_finite_cohomology.ProjSpaceCech.Twist
  (constSec constSec_mem_ker vtx img_vtx eq_vtx)
open ProjSpaceCech_GradedModule_nonempty_HEquiv_FD.ProjSpaceCech
  (GradedModule.cochainTwistEquiv GradedModule.twistToGradSec GradedModule.twistToGradSec_single
    GradedModule.twistFrac)

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u

variable (R : Type u) [CommRing R] (n d : ℕ)

attribute [local instance] GradedModule.acg GradedModule.modR GradedModule.Frac.setoid
  GradedModule.sec.instAddCommGroup GradedModule.sec.instModule MvPolynomial.gradedAlgebra

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
local notation "D" => GradedModule.FD R n (d : ℤ)
local notation "P" => projectiveSpace R n
local notation "B" => (𝟙 P) ≫ projectiveSpaceToSpec R n

private def unitFraction (I : Finset (Fin (n + 1))) : 𝒜 d →ₗ[R] GradedModule.sec D I := by
  let h : 𝒜 d ≤ (D).grade (∑ _ : Fin (n + 1), (0 : ℤ)) := by
    intro p hp
    change p ∈ GradedModule.freeGrade R n ((∑ _ : Fin (n + 1), (0 : ℤ)) + (d : ℤ))
    simpa only [Finset.sum_const_zero, zero_add,
      GradedModule.freeGrade_of_nonneg R n (Int.natCast_nonneg d), Int.toNat_natCast] using hp
  exact (GradedModule.secMkAt D I (fun _ => 0) (fun _ _ => rfl)).comp (Submodule.inclusion h)

private theorem unitFraction_has_ratio
    {I : Finset (Fin (n + 1))} (i : Fin (n + 1)) (hi : i ∈ I) (p : 𝒜 d) :
    (show Γ(P, coordinateIntersection R n I) from
      positiveTwistingCoefficientEquiv R n d i hi (unitFraction R n d I p)) =
      rO (coordinateIntersection_le_standardOpen R n hi) (homogeneousRatioSection R n d p i) := by
  let q : GradedModule.Frac D I :=
    ⟨fun _ => 0, fun _ _ => rfl, p.val, by
      change p.val ∈ GradedModule.freeGrade R n ((∑ _ : Fin (n + 1), (0 : ℤ)) + (d : ℤ))
      simpa only [Finset.sum_const_zero, zero_add,
        GradedModule.freeGrade_of_nonneg R n (Int.natCast_nonneg d), Int.toNat_natCast] using p.property⟩
  let q' := GradedModule.coordinateDenominatorFrac (GradedModule.free R n) d i hi q
  let f : Γ(P, coordinateIntersection R n I) :=
    unitFreeFractionEquiv R n I ⟨i, hi⟩ (GradedModule.sec.mk _ I q')
  have hu : (show Γ(P, coordinateIntersection R n I) from
        positiveTwistingCoefficientEquiv R n d i hi (unitFraction R n d I p)) = f :=
    congrArg (unitFreeFractionEquiv R n I ⟨i, hi⟩)
      (GradedModule.coordinateShiftEquiv_apply_mk (GradedModule.free R n) d i hi q)
  rw [hu]
  apply Subtype.ext
  funext x
  let Xx : ProjectiveSpectrum 𝒜 := x.val
  have instPrime : Xx.asHomogeneousIdeal.toIdeal.IsPrime := Xx.isPrime
  let hxi : (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R) ∈
      Xx.asHomogeneousIdeal.toIdeal.primeCompl :=
    coordinateIntersection_le_standardOpen R n hi x.property
  let r : Γ(P, coordinateIntersection R n I) :=
    rO (coordinateIntersection_le_standardOpen R n hi) (homogeneousRatioSection R n d p i)
  change f.val x = r.val x
  apply HomogeneousLocalization.val_injective
  have hleft := unitFreeFractionEquiv_apply_mk_val R n I ⟨i, hi⟩ q' x
  change (f.val x).val = _ at hleft
  rw [hleft]
  have hden :
      (∏ j, (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) R) ^ q'.denExp j) =
        MvPolynomial.X i ^ d := by
    change (∏ j, (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) R) ^
      ((0 : Fin (n + 1) → ℕ) + Pi.single (M := fun _ : Fin (n + 1) => ℕ) i d) j) = _
    rw [zero_add, Finset.prod_eq_single i]
    · rw [Pi.single_eq_same]
    · intro j _ hji
      rw [Pi.single_eq_of_ne (M := fun _ : Fin (n + 1) => ℕ) hji d, pow_zero]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have hr : (r.val x).val = Localization.mk p.val ⟨MvPolynomial.X i ^ d, pow_mem hxi d⟩ := rfl
  rw [hr]
  exact congrArg (Localization.mk p.val) (Subtype.ext hden)

end QtSelection.Geometry.Canonical.ProjectiveSpace

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u
variable (R : Type u) [CommRing R] (n d : ℕ)
attribute [local instance] GradedModule.acg GradedModule.modR GradedModule.Frac.setoid
  GradedModule.sec.instAddCommGroup GradedModule.sec.instModule MvPolynomial.gradedAlgebra

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
local notation "D" => GradedModule.FD R n (d : ℤ)

private def polynomialLaurentMonomial (b : PolynomialExponent (n + 1) (d : ℤ)) :
    Twist.Mon n (d : ℤ) ∅ :=
  ⟨b.val.val, b.val.property, fun j hj =>
    (not_lt_of_ge (b.property j) ((Twist.mem_negSupp n).mp hj)).elim⟩

private theorem inversePolynomialModel_single (hn : 1 ≤ n)
    (b : PolynomialExponent (n + 1) (d : ℤ)) (c : R) :
    (projectivePolynomialModelZeroEquiv R n d hn).symm
        (negativeTwistPolynomialEquiv R n d (Finsupp.single b c)) =
      ⟨constSec R (d : ℤ) (Finsupp.single (polynomialLaurentMonomial n d b) c),
        constSec_mem_ker R (d : ℤ) _⟩ := by
  unfold projectivePolynomialModelZeroEquiv
  simp only [LinearEquiv.trans_symm, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    Finsupp.domLCongr_symm, Finsupp.domLCongr_single, LinearEquiv.symm_symm]
  rfl

private theorem positiveModel_unitFraction (hn : 1 ≤ n) (p : 𝒜 d) (v : Idx n 0) :
    GradedModule.cochainTwistEquiv (R := R) (n := n) (d : ℤ) 0
        ((projectivePolynomialModelZeroEquiv R n d hn).symm p).val v =
      unitFraction R n d (Idx.img n v) p := by
  let E := negativeTwistPolynomialEquiv R n d
  let F : 𝒜 d →ₗ[R] GradedModule.sec D (Idx.img n v) :=
    (LinearMap.proj v).comp
      ((GradedModule.cochainTwistEquiv (R := R) (n := n) (d : ℤ) 0).toLinearMap.comp
        ((LinearMap.ker (Twist.d R n (d : ℤ) 0)).subtype.comp
          (projectivePolynomialModelZeroEquiv R n d hn).symm.toLinearMap))
  have h : F.comp E.toLinearMap = (unitFraction R n d (Idx.img n v)).comp E.toLinearMap := by
    apply Finsupp.lhom_ext
    intro b c
    change GradedModule.twistToGradSec (d : ℤ) (Idx.img n v)
      (((projectivePolynomialModelZeroEquiv R n d hn).symm (E (Finsupp.single b c))).val v) =
      unitFraction R n d (Idx.img n v) (E (Finsupp.single b c))
    rw [inversePolynomialModel_single]
    change GradedModule.twistToGradSec (d : ℤ) (Idx.img n v)
      (Finsupp.mapDomain (Twist.Mon.incl n (d : ℤ) (Finset.empty_subset (Idx.img n v)))
        (Finsupp.single (polynomialLaurentMonomial n d b) c)) = _
    rw [Finsupp.mapDomain_single, GradedModule.twistToGradSec_single]
    have hE : E (Finsupp.single b c) = c • negativeTwistMonomialPolynomial R n d b := by
      change negativeTwistPolynomialLinearCombination R n d (Finsupp.single b c) = _
      exact Finsupp.linearCombination_single _ _ _
    rw [hE, LinearMap.map_smul]
    apply congrArg (c • ·)
    apply congrArg (GradedModule.sec.mk D (Idx.img n v))
    apply (GradedModule.Frac.mk.injEq _ _ _ _ _ _ _ _).mpr
    constructor
    · funext j
      change (-b.val.val j).toNat = 0
      have hm := b.property j
      omega
    · rfl
  have hp := LinearMap.congr_fun h (E.symm p)
  change F (E (E.symm p)) = unitFraction R n d (Idx.img n v) (E (E.symm p)) at hp
  rw [E.apply_symm_apply] at hp
  exact hp

end QtSelection.Geometry.Canonical.ProjectiveSpace

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u
variable (R : Type u) [CommRing R] (m d : ℕ)
attribute [local instance] GradedModule.acg GradedModule.modR GradedModule.Frac.setoid
  GradedModule.sec.instAddCommGroup GradedModule.sec.instModule MvPolynomial.gradedAlgebra

local notation "N" => (m + 1)
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) R
local notation "P" => projectiveSpace R (m + 1)
local notation "B" => (𝟙 P) ≫ projectiveSpaceToSpec R N
local notation "Cover" => stdCoverPullback (𝟙 P)
local notation "M" => positiveTwistingSheaf R N d
local notation "F" => positiveTwistingSectionPresheaf R N d
local notation "C" => positiveTwistingCocycle R N d

set_option maxRecDepth 3000 in
private theorem globalPolynomial_restrictionToVertex (s : sectionModuleOverBase B M ⊤)
    (t : (Cover).Idx 0) :
    let a := ClosedImmCech.idxEquiv (𝟙 P) 0 t
    let I := Idx.img N a
    let p := actualPositiveTwistGlobalSectionsEquiv R m d s
    (F).res (le_top : (Cover).inter t ≤ ⊤) s =
      (F).res (ClosedImmCech.altOpen_eq (𝟙 P) 0 t).le
        (positiveTwistingSectionEquiv R N d I (ClosedImmCech.altImg_nonempty a)
          (unitFraction R N d I p)) := by
  let a := ClosedImmCech.idxEquiv (𝟙 P) 0 t
  let I := Idx.img N a
  let y := nativeGlobalSectionsCechZeroEquiv B M (Cover) s
  let z := actualPositiveTwistModelCechEquiv_zero R m d y
  let E := projectivePolynomialModelZeroEquiv R N d (Nat.succ_le_succ (Nat.zero_le _))
  let p := actualPositiveTwistGlobalSectionsEquiv R m d s
  have hp : E.symm p = z := E.symm_apply_apply z
  let H := actualPositiveTwistModelCechEquiv_zero R m d
  have hc (q : Twist.H R N (d : ℤ) 0) :
      (H.symm q).val =
        positiveTwistingCochainEquiv R N d 0
          (GradedModule.cochainTwistEquiv (R := R) (n := N) (d : ℤ) 0 q.val) := rfl
  have hyt :
      y.val t = positiveTwistingCochainEquiv R N d 0
          (GradedModule.cochainTwistEquiv (R := R) (n := N) (d : ℤ) 0 z.val) t :=
    congrFun ((congrArg Subtype.val (H.symm_apply_apply y)).symm.trans (hc z)) t
  have ht :
      GradedModule.cochainTwistEquiv (R := R) (n := N) (d : ℤ) 0 z.val a =
        unitFraction R N d I p := by
    rw [← hp]
    exact positiveModel_unitFraction R N d (Nat.succ_le_succ (Nat.zero_le _)) p a
  change y.val t = _
  rw [hyt, positiveTwistingCochainEquiv_apply, ht]

private def coverVertex (i : Fin (m + 1 + 1)) : (Cover).Idx 0 :=
  ⟨fun _ => ULift.up i, fun a b h =>
    False.elim ((ne_of_lt h) ((Fin.eq_zero a).trans (Fin.eq_zero b).symm))⟩

/-- Under the polynomial equivalence, restriction to a standard chart
has coefficient `p / Xᵢ^d` in the original glued frame. -/
theorem actualPositiveTwistGlobalSectionsEquiv_standardOpen
    (s : sectionModuleOverBase B M ⊤) (i : Fin (m + 1 + 1)) :
    (M).presheaf.map (homOfLE (le_top : standardOpen R N i ≤ ⊤)).op s =
      homogeneousRatioSection R N d (actualPositiveTwistGlobalSectionsEquiv R m d s) i •
        glueFrame (C) (ULift.up i) := by
  let U := standardOpen R N i
  let t := coverVertex R m i
  let a := ClosedImmCech.idxEquiv (𝟙 P) 0 t
  let I := Idx.img N a
  let V := coordinateIntersection R N I
  let p := actualPositiveTwistGlobalSectionsEquiv R m d s
  let g := homogeneousRatioSection R N d p i
  let f := glueFrame (C) (ULift.up i)
  have ha : a = vtx i := Subtype.ext rfl
  have hI : I = {i} := by
    change Idx.img N a = {i}
    rw [ha, img_vtx]
  have hi : i ∈ I := by simp [hI]
  have hVU : V = U := by
    change coordinateIntersection R N I = U
    rw [hI]
    change Proj.basicOpen 𝒜 (∏ j ∈ {i}, MvPolynomial.X j) = U
    rw [Finset.prod_singleton]
  have hWV : (Cover).inter t = V :=
    (ClosedImmCech.altOpen_eq (𝟙 P) 0 t).trans (Scheme.Hom.id_preimage V)
  let q := unitFraction R N d I p
  let hV : V ≤ U := coordinateIntersection_le_standardOpen R N hi
  let qV := positiveTwistingSectionEquivAt R N d i hi q
  have hqV : positiveTwistingSectionEquiv R N d I (ClosedImmCech.altImg_nonempty a) q = qV := by
    change positiveTwistingSectionEquivAt R N d (I.min' (ClosedImmCech.altImg_nonempty a)) _ q = _
    exact positiveTwistingSectionEquivAt_independent R N d _ _ i hi q
  have hw : (F).res (le_top : (Cover).inter t ≤ ⊤) s =
      (F).res hWV.le qV := by
    have h := globalPolynomial_restrictionToVertex R m d s t
    exact h.trans (congrArg ((F).res hWV.le) hqV)
  have hv : (F).res (le_top : V ≤ ⊤) s = qV := by
    apply (negativeRestrictionAlongEquality (F) hWV.symm).injective
    change (F).res hWV.le ((F).res (le_top : V ≤ ⊤) s) = (F).res hWV.le qV
    exact ((F).res_res hWV.le (le_top : V ≤ ⊤) s).trans hw
  have hframe :
      qV = rO hV g • (M).presheaf.map (homOfLE hV).op f := by
    change (show Γ(P, V) from positiveTwistingCoefficientEquiv R N d i hi q) •
          (M).presheaf.map (homOfLE hV).op f =
        rO hV g • (M).presheaf.map (homOfLE hV).op f
    rw [unitFraction_has_ratio]
  apply (negativeRestrictionAlongEquality (F) hVU.symm).injective
  change (F).res hV ((F).res (le_top : U ≤ ⊤) s) = (F).res hV (g • f)
  have hs : (F).res hV ((F).res (le_top : U ≤ ⊤) s) = (F).res (le_top : V ≤ ⊤) s :=
    (F).res_res hV (le_top : U ≤ ⊤) s
  have hf : (F).res hV (g • f) = (rO hV g) • (M).presheaf.map (homOfLE hV).op f :=
    (M).map_smul (homOfLE hV) g f
  exact hs.trans (hv.trans (hframe.trans hf.symm))

/-- The top section's component in the gluing presentation is the chart ratio,
pulled back along the inclusion of the top intersection. -/
theorem actualPositiveTwistGlobalSectionsEquiv_glueComponent
    (s : sectionModuleOverBase B M ⊤) (j : ULift.{u} (Fin (m + 1 + 1))) :
    glueComponent (C) ⊤ j s =
      rO (inf_le_right : (⊤ : (P).Opens) ⊓ standardOpen R N j.down ≤ standardOpen R N j.down)
        (homogeneousRatioSection R N d (actualPositiveTwistGlobalSectionsEquiv R m d s) j.down) := by
  let U := standardOpen R N j.down
  let g := homogeneousRatioSection R N d (actualPositiveTwistGlobalSectionsEquiv R m d s) j.down
  let k : U ⊓ U ≤ (⊤ : (P).Opens) ⊓ U := inf_le_inf_right U le_top
  let l : (⊤ : (P).Opens) ⊓ U ≤ U ⊓ U := le_inf inf_le_right inf_le_right
  let x := glueComponent (C) ⊤ j s
  have h := congrArg (glueComponent (C) U j)
    (actualPositiveTwistGlobalSectionsEquiv_standardOpen R m d s j.down)
  change glueComponent (C) U j ((glueOfCocycle (C)).presheaf.map
    (homOfLE (le_top : U ≤ ⊤)).op s) = glueComponent (C) U j (g • glueFrame (C) j) at h
  have hleft : glueComponent (C) U j ((glueOfCocycle (C)).presheaf.map
      (homOfLE (le_top : U ≤ ⊤)).op s) = rO k x :=
    glueComponent_map (C) (le_top : U ≤ ⊤) j s
  have hright : glueComponent (C) U j (g • glueFrame (C) j) =
      rO (inf_le_left : U ⊓ U ≤ U) g :=
    (glueComponent_smul (C) (T := U) g j (glueFrame (C) j)).trans
      (by rw [glueComponent_glueFrame_self, mul_one])
  have h' : rO l (rO k x) = rO l (rO (inf_le_left : U ⊓ U ≤ U) g) :=
    congrArg (rO l) (hleft.symm.trans (h.trans hright))
  change x = rO (inf_le_right : (⊤ : (P).Opens) ⊓ U ≤ U) g
  exact ((rO_rO k l x).trans (rO_refl x)).symm.trans
    (h'.trans (rO_rO inf_le_left l g))

end QtSelection.Geometry.Canonical.ProjectiveSpace
