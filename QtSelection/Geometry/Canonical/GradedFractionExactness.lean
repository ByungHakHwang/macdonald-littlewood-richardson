module

public import Mathlib.Algebra.Exact.Basic
public import QtSelection.Upstream.NYLL.SchemeTheory.Cohomology.Cech.ProjSpaceCechGradedModule

/-!
# Exactness of homogeneous fraction sections

The sections of a graded module on a coordinate intersection are degree-zero
fractions. A section in the kernel of a section map has a numerator in the
kernel after multiplication by a monomial supported on that intersection.
-/

public section

noncomputable section

namespace ProjSpaceCech

universe u

variable {R : Type u} [CommRing R] {n : ℕ}
  {D₁ D₂ D₃ : GradedModule R n}

attribute [local instance] GradedModule.acg GradedModule.modR GradedModule.Frac.setoid
  GradedModule.sec.instZero GradedModule.sec.instAddCommGroup GradedModule.sec.instModule

/-- A fraction vanishes exactly when a monomial supported on its chart
annihilates the numerator. -/
theorem GradedModule.sec_mk_eq_zero_iff (D : GradedModule R n)
    (I : Finset (Fin (n + 1))) (x : D.Frac I) :
    GradedModule.sec.mk D I x = 0 ↔
      ∃ c : Fin (n + 1) → ℕ, (∀ j ∉ I, c j = 0) ∧ D.monMul c x.num = 0 := by
  change GradedModule.sec.mk D I x =
    GradedModule.sec.mk D I ⟨0, fun _ _ ↦ rfl, 0, Submodule.zero_mem _⟩ ↔ _
  rw [GradedModule.sec_mk_eq]
  simp only [GradedModule.Frac.Rel, add_zero, map_zero, exists_prop]

namespace GradedModule.Hom

/-- The restriction of a graded homomorphism to one homogeneous degree. -/
@[expose]
def gradeMap (f : D₁.Hom D₂) (d : ℤ) : D₁.grade d →ₗ[R] D₂.grade d :=
  (f.toLinearMap.comp (D₁.grade d).subtype).codRestrict (D₂.grade d)
    (fun x ↦ f.mem_grade d x x.2)

@[simp]
theorem coe_gradeMap_apply (f : D₁.Hom D₂) (d : ℤ) (x : D₁.grade d) :
    (f.gradeMap d x : D₂.M) = f.toLinearMap x := rfl

/-- The induced section map keeps the denominator and maps the numerator. -/
@[simp]
theorem secMap_mk (f : D₁.Hom D₂) (I : Finset (Fin (n + 1))) (x : D₁.Frac I) :
    f.secMap I (GradedModule.sec.mk D₁ I x) =
      GradedModule.sec.mk D₂ I ⟨x.denExp, x.hden, f.toLinearMap x.num,
        f.mem_grade _ x.num x.hnum⟩ := rfl

/-- Composition of graded homomorphisms. -/
@[expose]
def comp (g : D₂.Hom D₃) (f : D₁.Hom D₂) : D₁.Hom D₃ where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  mem_grade d x hx := g.mem_grade d _ (f.mem_grade d x hx)
  xMul_comm j := by
    rw [LinearMap.comp_assoc, f.xMul_comm j, ← LinearMap.comp_assoc,
      g.xMul_comm j, LinearMap.comp_assoc]

@[simp]
theorem secMap_comp (g : D₂.Hom D₃) (f : D₁.Hom D₂) (I : Finset (Fin (n + 1))) :
    (g.comp f).secMap I = (g.secMap I).comp (f.secMap I) := by
  ext x
  obtain ⟨x⟩ := x
  rfl

/-- A degreewise surjective graded map induces a surjection on fraction sections. -/
theorem secMap_surjective (f : D₁.Hom D₂) (I : Finset (Fin (n + 1)))
    (hf : ∀ d : ℤ, Function.Surjective (f.gradeMap d)) :
    Function.Surjective (f.secMap I) := by
  rintro ⟨x⟩
  obtain ⟨y, hy⟩ := hf _ ⟨x.num, x.hnum⟩
  refine ⟨GradedModule.sec.mk D₁ I ⟨x.denExp, x.hden, y, y.2⟩, ?_⟩
  have hnum : f.toLinearMap y = x.num :=
    congrArg (fun v : D₂.grade _ ↦ (v : D₂.M)) hy
  apply (GradedModule.sec_mk_eq D₂ I).mpr
  exact ⟨0, fun _ _ ↦ rfl, by dsimp; rw [hnum]⟩

/-- Exactness in each homogeneous degree implies exactness on the actual
quotients of chart fractions. -/
theorem secMap_exact (f : D₁.Hom D₂) (g : D₂.Hom D₃)
    (I : Finset (Fin (n + 1)))
    (h : ∀ d : ℤ, Function.Exact (f.gradeMap d) (g.gradeMap d)) :
    Function.Exact (f.secMap I) (g.secMap I) := by
  rintro ⟨x⟩
  constructor
  · intro hx
    change g.secMap I (GradedModule.sec.mk D₂ I x) = 0 at hx
    rw [secMap_mk, GradedModule.sec_mk_eq_zero_iff] at hx
    obtain ⟨c, hc, hzero⟩ := hx
    have hgrade : D₂.monMul c x.num ∈ D₂.grade (∑ j, (((x.denExp + c) j : ℕ) : ℤ)) := by
      simpa only [Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib] using
        D₂.monMul_mem_grade c _ x.num x.hnum
    have hgzero : g.gradeMap _ ⟨D₂.monMul c x.num, hgrade⟩ = 0 := by
      apply Subtype.ext
      rw [coe_gradeMap_apply, g.map_monMul]
      exact hzero
    obtain ⟨y, hy⟩ := (h _ _).mp hgzero
    have hnum : f.toLinearMap y = D₂.monMul c x.num :=
      congrArg (fun v : D₂.grade _ ↦ (v : D₂.M)) hy
    refine ⟨GradedModule.sec.mk D₁ I ⟨x.denExp + c, GradedModule.Frac.supp_add I x.hden hc,
      y, y.2⟩, ?_⟩
    apply (GradedModule.sec_mk_eq D₂ I).mpr
    refine ⟨0, fun _ _ ↦ rfl, ?_⟩
    dsimp only
    rw [zero_add, zero_add, hnum, GradedModule.monMul_add_apply]
  · rintro ⟨⟨y⟩, hy⟩
    change f.secMap I (GradedModule.sec.mk D₁ I y) = GradedModule.sec.mk D₂ I x at hy
    change g.secMap I (GradedModule.sec.mk D₂ I x) = 0
    rw [← hy]
    have hnum : g.toLinearMap (f.toLinearMap y.num) = 0 := by
      have hy := (h _).apply_apply_eq_zero (⟨y.num, y.hnum⟩ : D₁.grade _)
      exact congrArg (fun v : D₃.grade _ ↦ (v : D₃.M)) hy
    rw [secMap_mk, secMap_mk, GradedModule.sec_mk_eq_zero_iff]
    refine ⟨0, fun _ _ ↦ rfl, ?_⟩
    dsimp only
    rw [hnum, map_zero]

end GradedModule.Hom

end ProjSpaceCech
