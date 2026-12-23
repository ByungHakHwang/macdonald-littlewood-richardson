import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.AdaptedTangent
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.CanonicalTrace

/-!
# The two split exact sequences of the adapted commutator complex
-/

noncomputable section

open scoped Matrix

namespace QtSelection.Geometry.NestedCommutator


open Matrix MonomialChart MonomialChart.Representable
open QuadraticChart (Plane)

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

local notation "Par" => linePreserving (R := R) (ι := ι)

private abbrev LineEntries (ι : Type*) := (Option ι × ι) ⊕ Unit

/-- The line-preserving matrix module has one free coordinate for every
ordinary column entry and for the scalar action on the line. -/
def linePreservingEntries : Par ≃ₗ[R] (LineEntries ι → R) where
  toFun C := fun
    | .inl (i, j) => C.val i (some j)
    | .inr _ => C.val none none
  invFun a := ⟨Matrix.of (fun i j ↦ j.elim (i.elim (a (.inr ())) (fun _ ↦ 0))
    (fun k ↦ a (.inl (i, k)))), (mem_linePreserving_iff _).mpr (fun _ ↦ rfl)⟩
  left_inv C := by
    apply Subtype.ext
    ext i j
    cases j with
    | some j => rfl
    | none =>
      cases i with
      | none => rfl
      | some i => exact ((mem_linePreserving_iff _).mp C.property i).symm
  right_inv a := funext fun k ↦ by cases k with
    | inl p => cases p; rfl
    | inr s => cases s; rfl
  map_add' C D := funext fun k ↦ by cases k with
    | inl p => cases p; rfl
    | inr s => rfl
  map_smul' a C := funext fun k ↦ by cases k with
    | inl p => cases p; rfl
    | inr s => rfl

/-- A basis for the line-preserving endomorphism module. -/
def linePreservingBasis : Module.Basis (LineEntries ι) R Par :=
  (Pi.basisFun R (LineEntries ι)).map linePreservingEntries.symm

variable {e : Option ι → ℕ × ℕ} (P : AdaptedNestedPoint R e)

local notation "W" => (Plane (R := R) ⧸ P.smallerPoint.toOperators.ideal)
local notation "Test" => Module.Dual R W × R
local notation "I" => LinearMap.ker (canonicalLineMomentTest P)
local notation "K" => LinearMap.ker (lineMoment P.x P.y)

private def testKernelProjection : Par →ₗ[R] I :=
  (LinearMap.id - (canonicalLineMomentSection P).comp (canonicalLineMomentTest P)).codRestrict I
    fun C ↦ by
      apply LinearMap.mem_ker.mpr
      change canonicalLineMomentTest P (C - canonicalLineMomentSection P (canonicalLineMomentTest P C)) = 0
      rw [map_sub, ← LinearMap.comp_apply, canonicalLineMomentTest_comp_section,
        LinearMap.id_apply, sub_self]

@[simp] private theorem testKernelProjection_subtype (C : I) :
    testKernelProjection P C.val = C := by
  apply Subtype.ext
  change C.val - canonicalLineMomentSection P (canonicalLineMomentTest P C.val) = C.val
  rw [LinearMap.mem_ker.mp C.property, map_zero, sub_zero]

theorem canonicalTestKernel_finite_projective : Module.Finite R I ∧ Module.Projective R I := by
  let _ : Module.Finite R Par := Module.Finite.of_basis linePreservingBasis
  let _ : Module.Projective R Par := Module.Projective.of_basis linePreservingBasis
  exact ⟨Module.Finite.of_surjective (testKernelProjection P) (fun C ↦ ⟨C.val, testKernelProjection_subtype P C⟩),
    Module.Projective.of_split (I).subtype (testKernelProjection P)
      (LinearMap.ext (testKernelProjection_subtype P))⟩

/-- The commutator linearization, with codomain its actual test kernel. -/
def adaptedMomentToTestKernel : Par × Par →ₗ[R] I := by
  refine ((lineMoment P.x P.y).codRestrict (Par).toSubmodule ?_).codRestrict I ?_
  · intro d
    have hz := LinearMap.mem_range_self (lineMoment P.x P.y) d
    rw [range_lineMoment_eq_canonicalLineTestKer P] at hz
    obtain ⟨C, _, hC⟩ := hz
    exact hC ▸ C.property
  · intro d
    have hz := LinearMap.mem_range_self (lineMoment P.x P.y) d
    rw [range_lineMoment_eq_canonicalLineTestKer P] at hz
    obtain ⟨C, hI, hC⟩ := hz
    have hm : lineMoment P.x P.y d ∈ Par := hC ▸ C.property
    have hEq : (⟨lineMoment P.x P.y d, hm⟩ : Par) = C := Subtype.ext hC.symm
    change (⟨lineMoment P.x P.y d, hm⟩ : Par) ∈ I
    rw [hEq]
    exact hI

theorem adaptedMomentToTestKernel_surjective : Function.Surjective (adaptedMomentToTestKernel P) := by
  intro C
  have hC : C.val.val ∈ LinearMap.range (lineMoment P.x P.y) := by
    rw [range_lineMoment_eq_canonicalLineTestKer P]
    exact ⟨C.val, C.property, rfl⟩
  obtain ⟨d, hd⟩ := hC
  exact ⟨d, Subtype.ext (Subtype.ext hd)⟩

theorem ker_adaptedMomentToTestKernel :
    LinearMap.ker (adaptedMomentToTestKernel P) = K := by
  ext d
  constructor
  · intro hd
    apply LinearMap.mem_ker.mpr
    exact congrArg (fun C : I ↦ C.val.val) (LinearMap.mem_ker.mp hd)
  · intro hd
    exact LinearMap.mem_ker.mpr (Subtype.ext (Subtype.ext (LinearMap.mem_ker.mp hd)))

private def splitLinearExact {A B D : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
    [Module R A] [Module R B] [Module R D]
    (i : A →ₗ[R] B) (p : B →ₗ[R] D) (s : D →ₗ[R] B)
    (hi : Function.Injective i) (he : Function.Exact i p) (hs : p.comp s = LinearMap.id) :
    B ≃ₗ[R] A × D :=
  (Function.Exact.splitSurjectiveEquiv he hi ⟨s, hs⟩).val

private theorem splitLinearExact_spec {A B D : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup D] [Module R A] [Module R B] [Module R D]
    (i : A →ₗ[R] B) (p : B →ₗ[R] D) (s : D →ₗ[R] B)
    (hi : Function.Injective i) (he : Function.Exact i p) (hs : p.comp s = LinearMap.id) :
    let f := splitLinearExact i p s hi he hs
    i = f.symm.toLinearMap.comp (LinearMap.inl R A D) ∧
      p = (LinearMap.snd R A D).comp f.toLinearMap :=
  (Function.Exact.splitSurjectiveEquiv he hi ⟨s, hs⟩).property

/-- The commutator kernel and its image split the space of two
line-preserving perturbations. -/
def adaptedMomentSplitEquiv : (Par × Par) ≃ₗ[R] K × I := by
  let μ := adaptedMomentToTestKernel P
  have hex : Function.Exact (K).subtype μ := by
    rw [LinearMap.exact_iff, Submodule.range_subtype, ker_adaptedMomentToTestKernel P]
  let _ : Module.Projective R I := (canonicalTestKernel_finite_projective P).2
  have hs := μ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (adaptedMomentToTestKernel_surjective P))
  exact splitLinearExact (R := R) (A := ↥K) (B := Par × Par) (D := ↥I)
    (K).subtype μ hs.choose (K).subtype_injective hex hs.choose_spec

/-- The residual trace cokernel and the commutator image split the
space of line-preserving endomorphisms. -/
def adaptedTestSplitEquiv : Par ≃ₗ[R] I × Test := by
  have hex : Function.Exact (I).subtype (canonicalLineMomentTest P) := by
    rw [LinearMap.exact_iff, Submodule.range_subtype]
  exact splitLinearExact (R := R) (A := ↥I) (B := Par) (D := Test) (I).subtype
    (canonicalLineMomentTest P) (canonicalLineMomentSection P) (I).subtype_injective
    hex (canonicalLineMomentTest_comp_section P)

private theorem adaptedMomentSplitEquiv_spec :
    let f := adaptedMomentSplitEquiv P
    (K).subtype = f.symm.toLinearMap.comp (LinearMap.inl R (K : Type _) (I : Type _)) ∧
      adaptedMomentToTestKernel P =
        (LinearMap.snd R (K : Type _) (I : Type _)).comp f.toLinearMap := by
  let μ := adaptedMomentToTestKernel P
  have hex : Function.Exact (K).subtype μ := by
    rw [LinearMap.exact_iff, Submodule.range_subtype, ker_adaptedMomentToTestKernel P]
  let _ : Module.Projective R I := (canonicalTestKernel_finite_projective P).2
  have hs := μ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (adaptedMomentToTestKernel_surjective P))
  have hSpec := splitLinearExact_spec (R := R) (A := ↥K) (B := Par × Par) (D := ↥I)
    (K).subtype μ hs.choose (K).subtype_injective hex hs.choose_spec
  exact hSpec

/-- The split commutator sequence includes its actual kernel. -/
theorem adaptedMomentSplitEquiv_apply_kernel (z : K) :
    adaptedMomentSplitEquiv P z.val = (z, 0) := by
  have hz := LinearMap.congr_fun (adaptedMomentSplitEquiv_spec P).1 z
  change z.val = (adaptedMomentSplitEquiv P).symm (z, 0) at hz
  rw [hz, LinearEquiv.apply_symm_apply]

/-- The second projection is the actual commutator map to its image. -/
theorem adaptedMomentSplitEquiv_snd (z : Par × Par) :
    (adaptedMomentSplitEquiv P z).2 = adaptedMomentToTestKernel P z :=
  (LinearMap.congr_fun (adaptedMomentSplitEquiv_spec P).2 z).symm

private theorem adaptedTestSplitEquiv_spec :
    let f := adaptedTestSplitEquiv P
    (I).subtype = f.symm.toLinearMap.comp (LinearMap.inl R (I : Type _) Test) ∧
      canonicalLineMomentTest P = (LinearMap.snd R (I : Type _) Test).comp f.toLinearMap := by
  have hex : Function.Exact (I).subtype (canonicalLineMomentTest P) := by
    rw [LinearMap.exact_iff, Submodule.range_subtype]
  have hSpec := splitLinearExact_spec (R := R) (A := ↥I) (B := Par) (D := Test)
    (I).subtype (canonicalLineMomentTest P) (canonicalLineMomentSection P)
    (I).subtype_injective hex (canonicalLineMomentTest_comp_section P)
  exact hSpec

/-- The split test sequence includes the actual kernel of the tests. -/
theorem adaptedTestSplitEquiv_apply_kernel (z : I) :
    adaptedTestSplitEquiv P z.val = (z, 0) := by
  have hz := LinearMap.congr_fun (adaptedTestSplitEquiv_spec P).1 z
  change z.val = (adaptedTestSplitEquiv P).symm (z, 0) at hz
  rw [hz, LinearEquiv.apply_symm_apply]

/-- The second projection consists of the intrinsic trace and scalar tests. -/
theorem adaptedTestSplitEquiv_snd (z : Par) :
    (adaptedTestSplitEquiv P z).2 = canonicalLineMomentTest P z :=
  (LinearMap.congr_fun (adaptedTestSplitEquiv_spec P).2 z).symm

/-- The gauge and normalized tangent slice split the framed tangent module. -/
def adaptedGaugeSplitEquiv : FramedDirections P ≃ₗ[R] Par × AdaptedDirectionSlice P := by
  let d : FramedDirections P →ₗ[R] Par := lineFramedGaugeRetraction P.x P.y P.vector e
  let g : Par →ₗ[R] FramedDirections P := lineFramedGaugeLinear P.x P.y P.commute P.vector
  have hRet : d.comp g = LinearMap.id :=
    lineFramedGaugeRetraction_comp P.x P.y P.commute P.vector e P.someWord P.lastWord
  have hr (x : Par) : d (g x) = x := LinearMap.congr_fun hRet x
  let q : FramedDirections P →ₗ[R] AdaptedDirectionSlice P :=
    (LinearMap.id + (-1 : R) • g.comp d).codRestrict (LinearMap.ker d) fun z ↦ by
      apply LinearMap.mem_ker.mpr
      change d (z + (-1 : R) • g (d z)) = 0
      rw [map_add, map_smul, hr, neg_one_smul, add_neg_cancel]
  apply LinearEquiv.ofBijective (d.prod q)
  constructor
  · intro a b h
    have hd : d a = d b := congrArg Prod.fst h
    have hq : a + (-1 : R) • g (d a) = b + (-1 : R) • g (d b) :=
      congrArg (fun z : Par × AdaptedDirectionSlice P ↦ z.2.val) h
    rw [hd] at hq
    exact add_right_cancel hq
  · rintro ⟨a, b⟩
    have hz : d b.val = 0 := LinearMap.mem_ker.mp b.prop
    refine ⟨g a + b.val, Prod.ext ?_ (Subtype.ext ?_)⟩
    · change d (g a + b.val) = a
      rw [map_add, hr, hz, add_zero]
    · change g a + b.val + (-1 : R) • g (d (g a + b.val)) = b.val
      rw [map_add d, hr, hz, add_zero, add_right_comm]
      have hzero : g a + (-1 : R) • g a = 0 := by
        calc
          _ = (1 : R) • g a + (-1 : R) • g a := by rw [one_smul]
          _ = ((1 : R) + -1) • g a := (add_smul _ _ _).symm
          _ = 0 := by rw [add_neg_cancel, zero_smul]
      rw [hzero, zero_add]

/-- The split framed sequence includes the actual infinitesimal gauge. -/
theorem adaptedGaugeSplitEquiv_apply_gauge (H : Par) :
    adaptedGaugeSplitEquiv P (lineFramedGaugeLinear P.x P.y P.commute P.vector H) = (H, 0) := by
  let g := lineFramedGaugeLinear P.x P.y P.commute P.vector
  let r := lineFramedGaugeRetraction P.x P.y P.vector e
  have hr : r (g H) = H := LinearMap.congr_fun
    (lineFramedGaugeRetraction_comp P.x P.y P.commute P.vector e P.someWord P.lastWord) H
  apply Prod.ext
  · exact hr
  · apply Subtype.ext
    change g H + (-1 : R) • g (r (g H)) = 0
    rw [hr]
    calc
      _ = (1 : R) • g H + (-1 : R) • g H := by rw [one_smul]
      _ = ((1 : R) + -1) • g H := (add_smul _ _ _).symm
      _ = 0 := by rw [add_neg_cancel, zero_smul]

end QtSelection.Geometry.NestedCommutator
