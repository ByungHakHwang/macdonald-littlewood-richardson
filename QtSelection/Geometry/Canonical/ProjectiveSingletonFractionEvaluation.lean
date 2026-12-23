import QtSelection.Upstream.NYLL.SchemeTheory.Cohomology.Cech.ProjSpaceCechGradedModule

/-!
# Evaluation of homogeneous fractions on one projective chart
-/

noncomputable section

open ProjSpaceCech

namespace QtSelection.Geometry.Canonical

universe u v

set_option quotPrecheck false

attribute [local instance] GradedModule.acg GradedModule.modR GradedModule.Frac.setoid
  GradedModule.sec.instAddCommGroup GradedModule.sec.instModule

variable {R : Type u} [CommRing R] {n : ℕ}
  (D : GradedModule R n) (i : Fin (n + 1))
  {V : Type v} [AddCommGroup V] [Module R V]
  (E : ∀ d : ℤ, D.grade d →ₗ[R] V)

local notation "I" => ({i} : Finset (Fin (n + 1)))
private abbrev denDegree (a : Fin (n + 1) → ℕ) : ℤ := ∑ j, (a j : ℤ)

private theorem supportedSingleton_eq (a : Fin (n + 1) → ℕ)
    (ha : ∀ j ∉ I, a j = 0) : a = Pi.single i (a i) := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · rw [ha j (by simpa only [Finset.mem_singleton] using h), Pi.single_eq_of_ne h]

private theorem supportedSingleton_degree (a : Fin (n + 1) → ℕ)
    (ha : ∀ j ∉ I, a j = 0) : denDegree a = (a i : ℤ) := by
  refine Finset.sum_eq_single i (fun j _ hj ↦ ?_) (fun hi ↦ (hi (Finset.mem_univ i)).elim)
  simp only [ha j (by simpa only [Finset.mem_singleton] using hj), Nat.cast_zero]

private theorem denDegree_add (a b : Fin (n + 1) → ℕ) :
    denDegree (a + b) = denDegree a + denDegree b := by
  unfold denDegree
  simp only [Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib]

private theorem evaluateGrade_congr {d e : ℤ} (h : d = e) {x y : D.M}
    (hx : x ∈ D.grade d) (hy : y ∈ D.grade e) (hxy : x = y) :
    E d ⟨x, hx⟩ = E e ⟨y, hy⟩ := by
  subst e
  subst y
  rfl

private theorem xMul_pow_mem_grade (a : ℕ) (d : ℤ) {x : D.M} (hx : x ∈ D.grade d) :
    (D.xMul i ^ a) x ∈ D.grade (d + (a : ℤ)) := by
  induction a with
  | zero => simpa using hx
  | succ a ih =>
    rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, ← add_assoc]
    exact D.xMul_mem_grade _ _ _ ih

section Multiplication

variable (hE : ∀ (d : ℤ) (x : D.M) (hx : x ∈ D.grade d),
  E (d + 1) ⟨D.xMul i x, D.xMul_mem_grade i d x hx⟩ = E d ⟨x, hx⟩)

include hE in
private theorem evaluate_xMul_pow (a : ℕ) (d : ℤ) {x : D.M} (hx : x ∈ D.grade d) :
    E (d + (a : ℤ)) ⟨(D.xMul i ^ a) x, xMul_pow_mem_grade D i a d hx⟩ = E d ⟨x, hx⟩ := by
  induction a with
  | zero =>
    exact evaluateGrade_congr D E (by simp) _ _ (by simp)
  | succ a ih =>
    have h := hE (d + (a : ℤ)) ((D.xMul i ^ a) x) (xMul_pow_mem_grade D i a d hx)
    refine Eq.trans ?_ (h.trans ih)
    exact evaluateGrade_congr D E (by rw [Nat.cast_succ, add_assoc]) _ _ (by rw [pow_succ', Module.End.mul_apply])

include hE in
private theorem evaluate_monMul (a : Fin (n + 1) → ℕ) (ha : ∀ j ∉ I, a j = 0)
    {d e : ℤ} (he : e = d + denDegree a) {x : D.M} (hx : x ∈ D.grade d)
    (hy : D.monMul a x ∈ D.grade e) : E e ⟨D.monMul a x, hy⟩ = E d ⟨x, hx⟩ := by
  have ha' := supportedSingleton_eq i a ha
  refine Eq.trans ?_ (evaluate_xMul_pow D i E hE (a i) d hx)
  apply evaluateGrade_congr D E (by rw [he, supportedSingleton_degree i a ha])
  conv_lhs => rw [ha', GradedModule.monMul_single]

private def evaluateFraction (x : D.Frac I) : V :=
  E (denDegree x.denExp) ⟨x.num, x.hnum⟩

include hE in
private theorem evaluateFraction_rel {x y : D.Frac I} (hxy : GradedModule.Frac.Rel D I x y) :
    evaluateFraction D i E x = evaluateFraction D i E y := by
  obtain ⟨c, hc, hxy⟩ := hxy
  have hcx := GradedModule.monMul_mem_grade D (c + y.denExp) _ x.num x.hnum
  have hcy := GradedModule.monMul_mem_grade D (c + x.denExp) _ y.num y.hnum
  unfold evaluateFraction
  rw [← evaluate_monMul D i E hE _ (GradedModule.Frac.supp_add I hc y.hden) rfl x.hnum hcx,
    ← evaluate_monMul D i E hE _ (GradedModule.Frac.supp_add I hc x.hden) rfl y.hnum hcy]
  exact evaluateGrade_congr D E (by simp only [denDegree_add]; ring) _ _ hxy

/-- Degree-wise evaluations invariant under the pivot give an actual
linear evaluation on the homogeneous fractions of its coordinate chart. -/
def singletonFractionEvaluation : D.sec I →ₗ[R] V where
  toFun := Quotient.lift (evaluateFraction D i E) (fun _ _ h ↦ evaluateFraction_rel D i E hE h)
  map_add' := by
    rintro ⟨x⟩ ⟨y⟩
    have hx : D.monMul y.denExp x.num ∈ D.grade (denDegree (x.denExp + y.denExp)) := by
      rw [denDegree_add]
      exact D.monMul_mem_grade y.denExp _ x.num x.hnum
    have hy : D.monMul x.denExp y.num ∈ D.grade (denDegree (x.denExp + y.denExp)) := by
      rw [denDegree_add, add_comm]
      exact D.monMul_mem_grade x.denExp _ y.num y.hnum
    let u : D.grade (denDegree (x.denExp + y.denExp)) := ⟨D.monMul y.denExp x.num, hx⟩
    let v : D.grade (denDegree (x.denExp + y.denExp)) := ⟨D.monMul x.denExp y.num, hy⟩
    change E _ (u + v) = evaluateFraction D i E x + evaluateFraction D i E y
    rw [map_add]
    exact congrArg₂ (· + ·)
      (evaluate_monMul D i E hE _ y.hden (denDegree_add x.denExp y.denExp) x.hnum hx)
      (evaluate_monMul D i E hE _ x.hden ((denDegree_add x.denExp y.denExp).trans (add_comm _ _)) y.hnum hy)
  map_smul' := by
    rintro r ⟨x⟩
    change E _ (r • (⟨x.num, x.hnum⟩ : D.grade (denDegree x.denExp))) =
      r • E _ ⟨x.num, x.hnum⟩
    exact map_smul _ _ _

end Multiplication

end QtSelection.Geometry.Canonical
