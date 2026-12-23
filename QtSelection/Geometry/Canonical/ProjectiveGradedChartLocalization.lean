import QtSelection.Geometry.Canonical.ProjectiveGradedChartDegreeValues
import QtSelection.Geometry.Canonical.ProjectivePolynomialChartFractions
import QtSelection.Geometry.Canonical.ProjectiveSectionCoefficientScalars
import QtSelection.Geometry.Canonical.ProjectiveSingletonFractionEvaluation
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme

/-!
# Localization of graded projective chart evaluations

A degree evaluation that respects homogeneous ratios descends to a linear map
on the fractions of a standard chart. Spanning supplies surjectivity.
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open QtSelection.Algebra ProjSpaceCech

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u

set_option maxHeartbeats 190000

attribute [local instance] MvPolynomial.gradedAlgebra GradedModule.acg GradedModule.modR
  GradedModule.Frac.setoid GradedModule.sec.instAddCommGroup GradedModule.sec.instModule

private theorem linearMap_surjective_of_chart_span {R O Q V : Type u}
    [CommRing R] [CommRing O] [AddCommGroup Q] [AddCommGroup V]
    [Module R Q] [Module R V] [Module O V] (f : Q →ₗ[R] V) (s : Set V)
    (hspan : Submodule.span O s = ⊤) (hgen : s ⊆ Set.range f)
    (hsmul : ∀ (a : O) (q : Q), a • f q ∈ Set.range f) : Function.Surjective f := by
  intro y
  have hy : y ∈ Submodule.span O s := hspan.symm ▸ Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem y hy => exact hgen hy
  | zero => exact ⟨0, map_zero f⟩
  | add y z _ _ hy hz =>
    obtain ⟨p, rfl⟩ := hy
    obtain ⟨q, rfl⟩ := hz
    exact ⟨p + q, map_add f p q⟩
  | smul a y _ hy =>
    obtain ⟨q, rfl⟩ := hy
    exact hsmul a q

private theorem sectionBaseScalar_id_comp {R : Type u} [CommRing R] {X : Scheme.{u}}
    (g : X ⟶ Spec (.of R)) (W : X.Opens) (r : R) :
    (((𝟙 X ≫ g).constToPresheaf.app (op W)).hom r : Γ(X, W)) =
      (g.constToPresheaf.app (op W)).hom r :=
  congrArg (fun k : X ⟶ Spec (.of R) ↦ (k.constToPresheaf.app (op W)).hom r)
    (Category.id_comp g)

private def gradedChartEvalByNat {R : Type u} [CommRing R] {n : ℕ}
    (D : GradedModule R n) {V : Type u} [AddCommGroup V] [Module R V]
    (ev : ∀ d : ℕ, D.grade (d : ℤ) → V)
    (hadd : ∀ d x y, ev d (x + y) = ev d x + ev d y)
    (hsmul : ∀ d (r : R) x, ev d (r • x) = r • ev d x) :
    ∀ d : ℤ, D.grade d →ₗ[R] V
  | .ofNat d => {
      toFun := ev d
      map_add' := hadd d
      map_smul' := hsmul d }
  | .negSucc _ => 0

variable {R : Type u} [CommRing R] {m lower : ℕ}
  {F : Scheme.Modules (projectiveSpace R (m + 1))}

local notation "N" => (m + 1)
local notation "I" => Fin (m + 1 + 1)
local notation "S" => MvPolynomial I R
local notation "𝒜" => MvPolynomial.homogeneousSubmodule I R
local notation "P" => projectiveSpace R (m + 1)
local notation "U" => standardOpen R N
local notation "B" => (𝟙 (P) ≫ projectiveSpaceToSpec R N)

variable (M : FiniteGradedModule (polynomialHomogeneousGrade R (Fin (m + 1 + 1))) lower)

variable (f : M.obj →ₗ[MvPolynomial (Fin (m + 1 + 1)) R] ProjectiveGradedSections (R := R) (n := m + 1) F)
  (i : Fin (m + 1 + 1))

local notation "G" => polynomialModuleForProj (n := N) M
local notation "V" => sectionModuleOverBase B F (U i)

/-- A homogeneous scalar acts on the natural degree evaluation by its chart ratio. -/
def ProjectiveGradedChartScalarCompatibility : Prop :=
  ∀ {d e : ℕ} (x : M.obj), x ∈ M.grade d → ∀ (p : 𝒜 e) {a : ℕ}, e + d = a →
    projectiveGradedChartEvaluateNatDegree M f i a (p.val • x) =
      homogeneousRatioSection R N e p i • projectiveGradedChartEvaluateNatDegree M f i d x

variable (hProduct : ProjectiveGradedChartScalarCompatibility M f i)

include hProduct in
private theorem evaluateNatDegree_constant_smul (d : ℕ) (r : R) (x : M.obj) (hx : x ∈ M.grade d) :
    projectiveGradedChartEvaluateNatDegree M f i d ((MvPolynomial.C r : S) • x) =
      ((B).constToPresheaf.app (op (U i))).hom r • projectiveGradedChartEvaluateNatDegree M f i d x := by
  exact (hProduct x hx (projectiveHomogeneousConstant R N r) (Nat.zero_add d)).trans
    (congrArg (fun c : Γ(P, U i) ↦ c • projectiveGradedChartEvaluateNatDegree M f i d x)
      ((homogeneousRatioSection_constant R N r i).trans
        (sectionBaseScalar_id_comp (projectiveSpaceToSpec R N) (U i) r).symm))

private theorem evaluateNatGradePiece_add (d : ℕ) (x y : (G).grade (d : ℤ)) :
    (projectiveGradedChartEvaluateNatDegree M f i d (x + y).val : V) =
      (projectiveGradedChartEvaluateNatDegree M f i d x.val : V) +
        projectiveGradedChartEvaluateNatDegree M f i d y.val :=
  projectiveGradedChartEvaluateNatDegree_add M f i d x.val y.val

include hProduct in
private theorem evaluateNatGradePiece_smul (d : ℕ) (r : R) (x : (G).grade (d : ℤ)) :
    (projectiveGradedChartEvaluateNatDegree M f i d (r • x).val : V) =
      @SMul.smul R V (inferInstance : SMul R V) r
        (projectiveGradedChartEvaluateNatDegree M f i d x.val) :=
  evaluateNatDegree_constant_smul M f i hProduct d r x.val x.property

include hProduct in
private def evaluateGradePiece :=
  @gradedChartEvalByNat R _ N (G) V _ _
    (fun d x ↦ projectiveGradedChartEvaluateNatDegree M f i d x.val)
    (evaluateNatGradePiece_add M f i)
    (evaluateNatGradePiece_smul M f i hProduct)

private theorem evaluateGradePiece_coordinate (d : ℤ) (x : (G).M) (hx : x ∈ (G).grade d) :
    evaluateGradePiece M f i hProduct (d + 1) ⟨(G).xMul i x, (G).xMul_mem_grade i d x hx⟩ =
      evaluateGradePiece M f i hProduct d ⟨x, hx⟩ := by
  cases d with
  | negSucc d =>
    have hz : x = (0 : (G).M) := (mem_polynomialModuleForProj_grade_negSucc M d x).mp hx
    have hL : (⟨(G).xMul i x, (G).xMul_mem_grade i _ x hx⟩ : (G).grade (Int.negSucc d + 1)) = 0 :=
      Subtype.ext ((congrArg ((G).xMul i) hz).trans (map_zero ((G).xMul i)))
    have hR : (⟨x, hx⟩ : (G).grade (Int.negSucc d)) = 0 := Subtype.ext hz
    simp only [hL, hR, map_zero]
  | ofNat d =>
    let y : M.obj := x
    have hy : y ∈ M.grade d := hx
    let p : 𝒜 1 := ⟨MvPolynomial.X i, ProjSpace.X_mem_one R N i⟩
    change projectiveGradedChartEvaluateNatDegree M f i (d + 1) (p.val • y) =
      projectiveGradedChartEvaluateNatDegree M f i d y
    refine (hProduct y hy p (Nat.add_comm 1 d)).trans ?_
    change coordinateRatioSection R N i i • projectiveGradedChartEvaluateNatDegree M f i d y = _
    rw [coordinateRatioSection_self, one_smul]

/-- Evaluate the genuinely localized degree-zero fractions of the
polynomial module on the actual coordinate chart. -/
def projectiveGradedChartEvaluationOfScalar : (G).sec {i} →ₗ[R] V :=
  singletonFractionEvaluation (G) i (evaluateGradePiece M f i hProduct)
    (evaluateGradePiece_coordinate M f i hProduct)

theorem projectiveGradedChartEvaluationOfScalar_mk (q : (G).Frac {i}) :
    projectiveGradedChartEvaluationOfScalar M f i hProduct (GradedModule.sec.mk (G) {i} q) =
      evaluateGradePiece M f i hProduct _ ⟨q.num, q.hnum⟩ :=
  rfl

/-- Evaluate a chart fraction using the natural degree of its denominator. -/
theorem projectiveGradedChartEvaluationOfScalar_of_fraction_degree (q : (G).Frac {i}) (d : ℕ)
    (hd : (∑ j, (q.denExp j : ℤ)) = d) :
    projectiveGradedChartEvaluationOfScalar M f i hProduct (GradedModule.sec.mk (G) {i} q) =
      projectiveGradedChartEvaluateNatDegree M f i d q.num := by
  rw [projectiveGradedChartEvaluationOfScalar_mk]
  have hDegree (e : ℤ) (he : e = (d : ℤ)) (h : q.num ∈ (G).grade e) :
      evaluateGradePiece M f i hProduct e ⟨q.num, h⟩ = projectiveGradedChartEvaluateNatDegree M f i d q.num := by
    subst e
    rfl
  exact hDegree _ hd q.hnum

/-- The chart evaluation of a degree-`d` numerator with denominator
`Xᵢ^d` is its literal frame evaluation. -/
theorem projectiveGradedChartEvaluationOfScalar_homogeneous {d : ℕ} (x : M.obj) (hx : x ∈ M.grade d) :
    projectiveGradedChartEvaluationOfScalar M f i hProduct
        (GradedModule.sec.mk (G) {i} (polynomialModuleSingletonFraction M i x hx)) =
      projectiveGradedChartEvaluateNatDegree M f i d x :=
  projectiveGradedChartEvaluationOfScalar_of_fraction_degree M f i hProduct _ d
    (polynomialModuleSingletonFraction_denominator_degree M i x hx)

/-- Localized evaluation is surjective once the numerator evaluations
span the actual module of chart sections over the chart ring. -/
theorem projectiveGradedChartEvaluationOfScalar_surjective
    (hspan : Submodule.span Γ(P, U i)
      (Set.range fun p : Σ d : ℕ, M.grade d ↦ projectiveGradedChartEvaluateNatDegree M f i p.1 p.2.val) = ⊤) :
    Function.Surjective (projectiveGradedChartEvaluationOfScalar M f i hProduct) := by
  let : Module Γ(P, U i) V :=
    show Module Γ(P, U i) Γ(F, U i) from inferInstance
  apply linearMap_surjective_of_chart_span (projectiveGradedChartEvaluationOfScalar M f i hProduct) _ hspan
  · rintro _ ⟨⟨d, x, hx⟩, rfl⟩
    exact ⟨GradedModule.sec.mk (G) {i} (polynomialModuleSingletonFraction M i x hx),
      projectiveGradedChartEvaluationOfScalar_homogeneous M f i hProduct x hx⟩
  · rintro a ⟨q⟩
    let d := ∑ j, q.denExp j
    have hd : (∑ j, (q.denExp j : ℤ)) = (d : ℤ) := by rw [Nat.cast_sum]
    let y : M.obj := q.num
    have hx : y ∈ M.grade d := polynomialModuleFraction_num_mem_grade M q
    obtain ⟨e, p, rfl⟩ := exists_projectiveHomogeneousRatioSection (R := R) (n := N) i a
    have hy : p.val • y ∈ M.grade (e + d) := M.gradedSMul.smul_mem p.property hx
    refine ⟨GradedModule.sec.mk (G) {i} (polynomialModuleSingletonFraction M i _ hy), ?_⟩
    have hout := projectiveGradedChartEvaluationOfScalar_homogeneous M f i hProduct (p.val • y) hy
    have hin := projectiveGradedChartEvaluationOfScalar_of_fraction_degree M f i hProduct q d hd
    exact hout.trans ((hProduct y hx p rfl).trans
      (congrArg (fun z : V ↦ homogeneousRatioSection R N e p i • z) hin.symm))

end QtSelection.Geometry.Canonical.ProjectiveSpace
