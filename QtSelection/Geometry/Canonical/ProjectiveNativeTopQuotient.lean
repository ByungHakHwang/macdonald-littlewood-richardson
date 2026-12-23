import QtSelection.Geometry.Canonical.ProjectiveCanonicalTrace
import QtSelection.Geometry.Canonical.ProjectiveNegativeCech
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Upstream.NYLL.SchemeTheory.Cohomology.Cech.ProjSpaceCechGradedModuleHEquivFD
import QtSelection.Upstream.NYLL.SchemeTheory.Cohomology.Cech.ProjSpaceCechTwistFiniteCohomology

noncomputable section

open scoped ProjSpaceCech.Twist
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProjSpace ProjSpaceCech
open QtSelection.Geometry.Canonical.ProjectiveCech
open AlgebraicCurves.Cohomology.Cech.Proofs.ProjSpaceCech_Twist_finite_cohomology.ProjSpaceCech.Twist
  (sfull img_sfull eq_sfull coeff_eq coeff_d coeff_of_not basis_mem_range)
open AlgebraicCurves.Cohomology.Cech.Proofs.ProjSpaceCech_GradedModule_nonempty_HEquiv_FD.ProjSpaceCech
  (GradedModule.cochainTwistEquiv GradedModule.cochainTwistEquiv_comm)

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u
variable (R : Type u) [CommRing R] (m : ℕ) (d : ℤ)

local notation "N" => (m + 1)
local notation "K" => (m + 1 + 1)
local notation "s" => (sfull (m := m))

/-- The last coordinate intersection admits every homogeneous Laurent monomial. -/
def nativeTopMonomialEquiv :
    Twist.Mon N d (Idx.img N s) ≃ LaurentExponent K d where
  toFun a := ⟨a.val, a.property.1⟩
  invFun a := ⟨a.val, a.property, by rw [img_sfull]; exact Finset.subset_univ _⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def nativeTopCochainEvaluation :
    Twist.cochain R N d N ≃ₗ[R] Twist.Sec R N d (Idx.img N s) where
  toFun f := f s
  invFun f t := (eq_sfull t).symm ▸ f
  left_inv f := funext (fun t => by obtain rfl := eq_sfull t; rfl)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A cochain in the last degree is its Laurent polynomial on the full
coordinate intersection. -/
def nativeTopCochainEquiv : Twist.cochain R N d N ≃ₗ[R] LaurentTerm R K d :=
  (nativeTopCochainEvaluation R m d).trans
    (Finsupp.domLCongr (R := R) (M := R) (nativeTopMonomialEquiv m d))

theorem nativeTopCochainEquiv_apply (f : Twist.cochain R N d N) (a : LaurentExponent K d) :
    nativeTopCochainEquiv R m d f a = f s ((nativeTopMonomialEquiv m d).symm a) := rfl

private theorem omittedCoordinate_notMem (j : Fin K) :
    j ∉ Idx.img N (Idx.face N s j) := by
  intro h
  simp only [Idx.img, Finset.mem_image, Finset.mem_univ, true_and, Idx.face, sfull,
    Function.comp_apply, id_eq] at h
  obtain ⟨i, hi⟩ := h
  exact Fin.succAbove_ne j i hi

private theorem nativeTopCochainEquiv_single (a : LaurentExponent K d) (r : R) :
    nativeTopCochainEquiv R m d (Pi.single s (Finsupp.single ((nativeTopMonomialEquiv m d).symm a) r)) =
      Finsupp.single a r := by
  let f : Twist.cochain R N d N :=
    Pi.single s (Finsupp.single ((nativeTopMonomialEquiv m d).symm a) r)
  have hf : f s = Finsupp.single ((nativeTopMonomialEquiv m d).symm a) r :=
    Pi.single_eq_same _ _
  change Finsupp.domLCongr (R := R) (M := R) (nativeTopMonomialEquiv m d) (f s) = _
  rw [hf, Finsupp.domLCongr_single, Equiv.apply_symm_apply]

/-- The boundary image of the actual ordered Laurent Čech model is the
last boundary submodule in the explicit projective top quotient. -/
theorem nativeTopCochainEquiv_range :
    (LinearMap.range (Twist.d R N d m)).map (nativeTopCochainEquiv R m d).toLinearMap =
      LinearMap.range (topBoundary R K d) := by
  rw [range_topBoundary]
  apply le_antisymm
  · rintro f ⟨g, ⟨q, rfl⟩, rfl⟩
    apply LinearMap.mem_ker.mpr
    ext a
    simp only [negativeCoefficients_apply, Finsupp.zero_apply, LinearEquiv.coe_coe,
      nativeTopCochainEquiv_apply]
    let b := (nativeTopMonomialEquiv m d).symm a.val
    change Twist.d R N d m q s b = 0
    rw [← coeff_eq R d (Twist.d R N d m q) s b, coeff_d]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [coeff_of_not, smul_zero]
    exact fun h => omittedCoordinate_notMem m j
      (h ((Twist.mem_negSupp N).mpr (a.property j)))
  · intro f hf
    have hz (a : NegativeExponent K d) : f a.val = 0 :=
      DFunLike.congr_fun (LinearMap.mem_ker.mp hf) a
    rw [← f.sum_single]
    apply Submodule.sum_mem
    intro a ha
    have hNeg : Twist.negSupp N a.val ≠ Finset.univ := by
      intro h
      exact (Finsupp.mem_support_iff.mp ha) (hz ⟨a, fun j =>
        (Twist.mem_negSupp N).mp (h.symm ▸ Finset.mem_univ j)⟩)
    refine ⟨Pi.single s (Finsupp.single ((nativeTopMonomialEquiv m d).symm a) (f a)),
      basis_mem_range R d ((nativeTopMonomialEquiv m d).symm a) hNeg (f a), ?_⟩
    exact nativeTopCochainEquiv_single R m d a (f a)

private def nativeTopKernelEquiv : LinearMap.ker (Twist.d R N d N) ≃ₗ[R] Twist.cochain R N d N :=
  LinearEquiv.ofTop _ (LinearMap.ker_eq_top.mpr (LinearMap.ext fun _ ↦
    (Twist.cochain_subsingleton_of_lt R N d (Nat.lt_succ_self _)).elim _ _))

/-- The explicit last Laurent quotient agrees with the top cohomology of
the signed Čech model in positive projective dimension. -/
def nativeTopQuotientEquiv : Twist.H R N d N ≃ₗ[R] TopQuotient R K d := by
  let e := nativeTopKernelEquiv R m d
  let E := nativeTopCochainEquiv R m d
  let P := LinearMap.range (Twist.d R N d m)
  let Q := P.comap (LinearMap.ker (Twist.d R N d N)).subtype
  have he : Q.map (e.trans E).toLinearMap = LinearMap.range (topBoundary R K d) := by
    change Q.map (E.toLinearMap.comp e.toLinearMap) = _
    rw [Submodule.map_comp, ← nativeTopCochainEquiv_range]
    congr 1
    change (P.comap (LinearMap.ker (Twist.d R N d N)).subtype).map
      (LinearMap.ker (Twist.d R N d N)).subtype = P
    exact Submodule.map_comap_eq_of_surjective e.surjective P
  exact Submodule.Quotient.equiv _ _ (e.trans E) he

section Transport

variable {A B C A' B' C' : Type u}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C']
  [Module R A] [Module R B] [Module R C]
  [Module R A'] [Module R B'] [Module R C']

/-- A commuting pair of linear equivalences restricts to an equivalence of kernels. -/
def cochainKernelEquiv (g : B →ₗ[R] C) (g' : B' →ₗ[R] C')
    (eB : B ≃ₗ[R] B') (eC : C ≃ₗ[R] C')
    (h : ∀ x : B, eC (g x) = g' (eB x)) : LinearMap.ker g ≃ₗ[R] LinearMap.ker g' := by
  exact
    { toFun := fun x ↦ ⟨eB x.val, LinearMap.mem_ker.mpr <|
        (h x.val).symm.trans (by rw [LinearMap.mem_ker.mp x.property, map_zero])⟩
      invFun := fun y ↦ ⟨eB.symm y.val, LinearMap.mem_ker.mpr <| eC.injective <| by
        rw [h, eB.apply_symm_apply, LinearMap.mem_ker.mp y.property, map_zero]⟩
      left_inv := fun x ↦ Subtype.ext (eB.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (eB.apply_symm_apply y.val)
      map_add' := fun x y ↦ Subtype.ext (eB.map_add x.val y.val)
      map_smul' := fun r x ↦ Subtype.ext (eB.map_smul r x.val) }

/-- A cochain equivalence identifies cycles modulo boundaries in the
intermediate degree. -/
def cochainQuotientKernelEquiv
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (f' : A' →ₗ[R] B') (g' : B' →ₗ[R] C')
    (eA : A ≃ₗ[R] A') (eB : B ≃ₗ[R] B') (eC : C ≃ₗ[R] C')
    (hf : ∀ x : A, eB (f x) = f' (eA x))
    (hg : ∀ x : B, eC (g x) = g' (eB x)) :
    ((LinearMap.ker g) ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype) ≃ₗ[R]
      ((LinearMap.ker g') ⧸ (LinearMap.range f').comap (LinearMap.ker g').subtype) := by
  let ek := cochainKernelEquiv R g g' eB eC hg
  refine Submodule.Quotient.equiv _ _ ek ?_
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨z, hz⟩ : x.val ∈ LinearMap.range f := hx
    exact ⟨eA z, (hf z).symm.trans (congrArg eB hz)⟩
  · intro hy
    obtain ⟨z, hz⟩ : y.val ∈ LinearMap.range f' := hy
    refine ⟨ek.symm y, ⟨eA.symm z, ?_⟩, ek.apply_symm_apply _⟩
    apply eB.injective
    change eB (f (eA.symm z)) = eB (eB.symm y.val)
    rw [hf, eA.apply_symm_apply, eB.apply_symm_apply, hz]

end Transport

attribute [local instance] GradedModule.acg GradedModule.modR GradedModule.Frac.setoid
  GradedModule.sec.instAddCommGroup GradedModule.sec.instModule
  MvPolynomial.gradedAlgebra

open scoped ProjSpaceCech.GradedModule
local notation "Cover" => stdCoverPullback (𝟙 (projectiveSpace R (m + 1)))

private def negativeTwistingModelCochainEquiv (e q : ℕ) :
    Twist.cochain R N (-(e : ℤ)) q ≃ₗ[R]
      (negativeTwistingSectionPresheaf R N e).cochain (Cover) q :=
  (GradedModule.cochainTwistEquiv (R := R) (n := N) (-(e : ℤ)) q).trans
    (negativeTwistingCochainEquiv R N e q)

private theorem negativeTwistingModelCochainEquiv_d (e q : ℕ)
    (x : Twist.cochain R N (-(e : ℤ)) q) :
    negativeTwistingModelCochainEquiv R m e (q + 1) (Twist.d R N (-(e : ℤ)) q x) =
      (negativeTwistingSectionPresheaf R N e).d (Cover) q
        (negativeTwistingModelCochainEquiv R m e q x) := by
  let F (i : ℕ) := GradedModule.cochainTwistEquiv (R := R) (n := N) (-(e : ℤ)) i
  let E (i : ℕ) := negativeTwistingCochainEquiv R N e i
  change E (q + 1) (F (q + 1) (Twist.d R N (-(e : ℤ)) q x)) =
    (negativeTwistingSectionPresheaf R N e).d (Cover) q (E q (F q x))
  calc
    _ = E (q + 1) (GradedModule.d (GradedModule.FD R N (-(e : ℤ))) q (F q x)) :=
      congrArg (E (q + 1)) (LinearMap.congr_fun (GradedModule.cochainTwistEquiv_comm (R := R)
        (n := N) (-(e : ℤ)) q) x).symm
    _ = _ := negativeTwistingCochainEquiv_d R N e q (F q x)

/-- The actual negative twist and Laurent Čech model have equivalent
cohomology in every positive degree. -/
def actualNegativePositiveCechEquiv (e i : ℕ) :
    (negativeTwistingSectionPresheaf R N e).HSucc (Cover) i ≃ₗ[R]
      Twist.H R N (-(e : ℤ)) (i + 1) := by
  let S := negativeTwistingSectionPresheaf R N e
  let E := negativeTwistingModelCochainEquiv R m e
  exact (cochainQuotientKernelEquiv R (Twist.d R N (-(e : ℤ)) i) (Twist.d R N (-(e : ℤ)) (i + 1))
    (S.d (Cover) i) (S.d (Cover) (i + 1)) (E i) (E (i + 1)) (E (i + 2))
    (negativeTwistingModelCochainEquiv_d R m e i)
    (negativeTwistingModelCochainEquiv_d R m e (i + 1))).symm

/-- The actual negative twist and Laurent model have equivalent Čech
cocycles in degree zero. -/
def actualNegativeZeroCechEquiv (e : ℕ) :
    (negativeTwistingSectionPresheaf R N e).H0 (Cover) ≃ₗ[R]
      Twist.H R N (-(e : ℤ)) 0 :=
  (cochainKernelEquiv R (Twist.d R N (-(e : ℤ)) 0)
    ((negativeTwistingSectionPresheaf R N e).d (Cover) 0)
    (negativeTwistingModelCochainEquiv R m e 0)
    (negativeTwistingModelCochainEquiv R m e 1)
    (negativeTwistingModelCochainEquiv_d R m e 0)).symm

/-- The actual sheaf's standard ordered Čech cohomology in top degree
is the explicit Laurent top quotient. -/
def actualNegativeTopQuotientEquiv (e : ℕ) :
    (negativeTwistingSectionPresheaf R N e).HSucc (Cover) m ≃ₗ[R]
      TopQuotient R K (-(e : ℤ)) :=
  (actualNegativePositiveCechEquiv R m e m).trans (nativeTopQuotientEquiv R m (-(e : ℤ)))

/-- Coefficient trace for the negative twisting sheaf in standard
projective Čech cohomology. -/
def actualNegativeCanonicalTrace :
    (negativeTwistingSectionPresheaf R N K).HSucc (Cover) m ≃ₗ[R] R :=
  (actualNegativeTopQuotientEquiv R m K).trans (canonicalTrace R K)

/-- Perfect coefficient pairing of standard top Čech cohomology with
polynomial monomials of complementary degree. -/
def actualNegativeTopDualEquiv (e : ℕ) :
    (negativeTwistingSectionPresheaf R N e).HSucc (Cover) m ≃ₗ[R]
      Module.Dual R (PolynomialExponent K (-(K : ℤ) - -(e : ℤ)) →₀ R) :=
  (actualNegativeTopQuotientEquiv R m e).trans (topQuotientDualEquiv R K (-(e : ℤ)))

end QtSelection.Geometry.Canonical.ProjectiveSpace
