import QtSelection.Geometry.Canonical.PolynomialResolutionGrading
import QtSelection.Geometry.Canonical.GradedFractionExactness
import QtSelection.Upstream.NYLL.SchemeTheory.Cohomology.Cech.ProjSpaceCechGradedModuleHEquivPi

/-!
# Finite shifted bases for projective fractions
-/

noncomputable section

open CategoryTheory ProjSpaceCech
open AlgebraicCurves.Cohomology.Cech.Proofs.ProjSpaceCech_GradedModule_nonempty_HEquiv_pi.ProjSpaceCech.GradedModule

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

open QtSelection.Algebra

universe u


variable {R : Type u} [CommRing R] {n k lower : ℕ}

local notation "A" => MvPolynomial (Fin (n + 1)) R
local notation "gradeA" => polynomialHomogeneousGrade R (Fin (n + 1))

/-- The product of shifted polynomial modules with the prescribed degrees. -/
abbrev projectiveShiftedFreeModule (shift : Fin k → ℕ) : GradedModule R n :=
  GradedModule.pi (fun i ↦ GradedModule.FD R n (-(shift i : ℤ)))

/-- On nonnegative degrees the NYLL shifted grading is the polynomial grading
used by the finite homogeneous free resolution. -/
theorem mem_projectiveShiftedFreeModule_grade_natCast (shift : Fin k → ℕ) (d : ℕ)
    (x : Fin k → A) :
    x ∈ (projectiveShiftedFreeModule (R := R) (n := n) shift).grade (d : ℤ) ↔
      x ∈ shiftedFreeGrade gradeA shift d := by
  rw [mem_shiftedFreeGrade]
  change (∀ i ∈ (Set.univ : Set (Fin k)),
    x i ∈ GradedModule.freeGrade R n ((d : ℤ) + -(shift i : ℤ))) ↔ _
  simp only [Set.mem_univ, true_implies]
  apply forall_congr'
  intro i
  unfold GradedModule.freeGrade
  by_cases h : shift i ≤ d
  · have h' : (0 : ℤ) ≤ (d : ℤ) + -(shift i : ℤ) := by omega
    have hn : ((d : ℤ) + -(shift i : ℤ)).toNat = d - shift i := by omega
    rw [ite_eq_left h, ite_eq_left h', hn]
    rfl
  · have h' : ¬ (0 : ℤ) ≤ (d : ℤ) + -(shift i : ℤ) := by omega
    rw [ite_eq_right h, ite_eq_right h', Submodule.mem_bot, AddSubmonoid.mem_bot]

@[simp]
theorem mem_projectiveShiftedFreeModule_grade_negSucc (shift : Fin k → ℕ) (d : ℕ)
    (x : Fin k → A) :
    x ∈ (projectiveShiftedFreeModule (R := R) (n := n) shift).grade (.negSucc d) ↔ x = 0 := by
  change (∀ i ∈ (Set.univ : Set (Fin k)),
    x i ∈ GradedModule.freeGrade R n (Int.negSucc d + -(shift i : ℤ))) ↔ _
  constructor
  · intro h
    funext i
    have hneg : ¬ (0 : ℤ) ≤ (Int.negSucc d) + -(shift i : ℤ) := by omega
    have hx := h i (Set.mem_univ i)
    rw [GradedModule.freeGrade, ite_eq_right hneg, Submodule.mem_bot] at hx
    exact hx
  · rintro rfl i -
    exact zero_mem _

variable {M : FiniteGradedModule (polynomialHomogeneousGrade R (Fin (n + 1))) lower} (b : FiniteGradedModule.HomogeneousBasis M)

local notation "P" => polynomialModuleForProj (R := R) (n := n) (lower := lower) M
local notation "F" => projectiveShiftedFreeModule (R := R) (n := n) b.degree

/-- Reconstruction from homogeneous coordinates, as a map of the projective
fraction graded modules. -/
def projectiveHomogeneousBasisFromCoefficients : GradedModule.Hom F P where
  toLinearMap :=
    { toFun := b.basis.equivFun.symm
      map_add' := b.basis.equivFun.symm.map_add
      map_smul' := by
        intro c x
        let z : Fin b.rank → A := x
        change b.basis.equivFun.symm (c • z) = (MvPolynomial.C c : A) • b.basis.equivFun.symm z
        have h : (c • z : Fin b.rank → A) = (MvPolynomial.C c : A) • z :=
          funext fun i ↦ MvPolynomial.smul_eq_C_mul (z i) c
        rw [h, map_smul] }
  mem_grade d x hx := by
    cases d with
    | ofNat d =>
      exact basisEquivFunSymm_mem_of_homogeneous gradeA M.grade b.degree b.basis b.mem_grade
        ((mem_projectiveShiftedFreeModule_grade_natCast b.degree d x).mp hx)
    | negSucc d =>
      obtain rfl := (mem_projectiveShiftedFreeModule_grade_negSucc b.degree d x).mp hx
      exact (mem_polynomialModuleForProj_grade_negSucc M d _).mpr (map_zero _)
  xMul_comm j := by
    ext x
    exact b.basis.equivFun.symm.map_smul (MvPolynomial.X j : A) (x : Fin b.rank → A)

/-- Taking homogeneous coordinates, as a map of the projective fraction
modules. -/
def projectiveHomogeneousBasisToCoefficients : GradedModule.Hom P F where
  toLinearMap :=
    { toFun := b.basis.equivFun
      map_add' := b.basis.equivFun.map_add
      map_smul' := by
        intro c x
        let z : M.obj := x
        change b.basis.equivFun ((MvPolynomial.C c : A) • z) =
          (c • b.basis.equivFun z : Fin b.rank → A)
        rw [map_smul]
        funext i
        exact (MvPolynomial.smul_eq_C_mul (b.basis.equivFun z i) c).symm }
  mem_grade d x hx := by
    cases d with
    | ofNat d =>
      exact (mem_projectiveShiftedFreeModule_grade_natCast b.degree d _).mpr
        (basisEquivFun_mem_of_homogeneous gradeA M.grade b.degree b.basis b.mem_grade hx)
    | negSucc d =>
      obtain rfl := (mem_polynomialModuleForProj_grade_negSucc M d x).mp hx
      exact (mem_projectiveShiftedFreeModule_grade_negSucc b.degree d _).mpr (map_zero _)
  xMul_comm j := by
    ext x
    exact b.basis.equivFun.map_smul (MvPolynomial.X j : A) (x : M.obj)

/-- A finite homogeneous basis splits projective fraction sections into the
fraction sections of the corresponding individual twists. -/
def projectiveHomogeneousBasisFractionEquiv (I : Finset (Fin (n + 1))) :
    GradedModule.sec P I ≃ₗ[R] (∀ i : Fin b.rank, (GradedModule.FD R n (-(b.degree i : ℤ))).sec I) := by
  let f := projectiveHomogeneousBasisToCoefficients b
  let g := projectiveHomogeneousBasisFromCoefficients b
  refine (LinearEquiv.ofLinearMap (re₁₂ := RingHomInvPair.ids) (re₂₁ := RingHomInvPair.ids)
    (f.secMap I) (g.secMap I) ?_ ?_).trans
    (secPiEquiv _ I)
  · apply LinearMap.ext
    intro z
    obtain ⟨q⟩ := z
    change (f.secMap I) ((g.secMap I) (GradedModule.sec.mk F I q)) = GradedModule.sec.mk F I q
    rw [GradedModule.Hom.secMap_mk, GradedModule.Hom.secMap_mk]
    apply (GradedModule.sec_mk_eq _ I).mpr
    refine ⟨0, fun _ _ ↦ rfl, ?_⟩
    simp only [zero_add]
    congr 1
    exact b.basis.equivFun.apply_symm_apply q.num
  · apply LinearMap.ext
    intro z
    obtain ⟨q⟩ := z
    change (g.secMap I) ((f.secMap I) (GradedModule.sec.mk P I q)) = GradedModule.sec.mk P I q
    rw [GradedModule.Hom.secMap_mk, GradedModule.Hom.secMap_mk]
    apply (GradedModule.sec_mk_eq _ I).mpr
    refine ⟨0, fun _ _ ↦ rfl, ?_⟩
    simp only [zero_add]
    congr 1
    exact b.basis.equivFun.symm_apply_apply q.num

@[simp]
theorem projectiveHomogeneousBasisFractionEquiv_mk (I : Finset (Fin (n + 1))) (q : GradedModule.Frac P I)
    (i : Fin b.rank) :
    projectiveHomogeneousBasisFractionEquiv b I (GradedModule.sec.mk P I q) i =
      GradedModule.sec.mk _ I ⟨q.denExp, q.hden, b.basis.equivFun q.num i,
        (projectiveHomogeneousBasisToCoefficients b).mem_grade _ _ q.hnum i (Set.mem_univ i)⟩ := rfl

end QtSelection.Geometry.Canonical.ProjectiveSpace
