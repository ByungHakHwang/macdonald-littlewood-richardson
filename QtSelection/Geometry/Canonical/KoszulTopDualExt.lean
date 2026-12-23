import QtSelection.Geometry.Character.KoszulResolution
import Mathlib.CategoryTheory.Abelian.Projective.Ext
import Mathlib.RingTheory.Depth.Rees

/-!
# The top dual of the Koszul resolution

Evaluation on the ordered volume generator sends the top dual boundaries
onto the ideal of the equations. For a weakly regular sequence this
identifies the top Ext group with the quotient by those equations.
-/

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits RingTheory.Sequence
open Module

namespace QtSelection.Geometry.Koszul

universe u

variable {R ι : Type u} [CommRing R] [LinearOrder ι] [Fintype ι]

private def univGradeIndex (q : ℕ) (h : Fintype.card ι = q) : {s : Finset ι // s.card = q} :=
  ⟨Finset.univ, Finset.card_univ.trans h⟩

omit [CommRing R] [LinearOrder ι] in
private theorem gradeIndex_eq_univ (q : ℕ) (h : Fintype.card ι = q)
    (s : {s : Finset ι // s.card = q}) :
    s = univGradeIndex q h := Subtype.ext (Finset.eq_univ_of_card s.val (s.property.trans h.symm))

/-- The coefficient of the sole basis element in top Koszul degree. -/
def gradeTopCoordinate (q : ℕ) (h : Fintype.card ι = q) : grade R ι q ≃ₗ[R] R :=
  let _ : Subsingleton {s : Finset ι // s.card = q} :=
    ⟨fun s t => (gradeIndex_eq_univ q h s).trans (gradeIndex_eq_univ q h t).symm⟩
  (gradeBasis R ι q).repr.trans (Finsupp.uniqueLinearEquiv (R := R) (M := R) (univGradeIndex q h))

omit [LinearOrder ι] in
@[simp] theorem gradeTopCoordinate_basis (q : ℕ) (h : Fintype.card ι = q) :
    gradeTopCoordinate (R := R) q h (gradeBasis R ι q (univGradeIndex q h)) = 1 := by
  simp [gradeTopCoordinate, Finsupp.uniqueLinearEquiv]

private def erasedUnivIndex (p : ℕ) (h : Fintype.card ι = p + 1) (i : ι) :
    {s : Finset ι // s.card = p} :=
  ⟨Finset.univ.erase i, by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, h]; simp⟩

omit [CommRing R] in
private theorem erasedUnivIndex_injective (p : ℕ) (h : Fintype.card ι = p + 1) :
    Function.Injective (erasedUnivIndex p h) := by
  intro i j hj
  by_contra hij
  have hi : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  rw [← show Finset.univ.erase i = Finset.univ.erase j from congrArg Subtype.val hj] at hi
  exact Finset.notMem_erase i _ hi

private theorem gradeBoundary_univ (a : ι → R) (p : ℕ) (h : Fintype.card ι = p + 1) :
    gradeBoundary a p (gradeBasis R ι (p + 1) ⟨Finset.univ, Finset.card_univ.trans h⟩) =
      ∑ i : ι, deleteCoefficient a Finset.univ i • gradeBasis R ι p (erasedUnivIndex p h i) := by
  apply Subtype.ext
  simp only [gradeBoundary_coe, gradeBasis_val, boundary_single, one_smul, basisBoundary,
    Submodule.coe_sum, Submodule.coe_smul, erasedUnivIndex, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Evaluate a top dual boundary at the ordered volume generator. -/
def dualTopBoundaryEvaluation (a : ι → R) (p : ℕ) (h : Fintype.card ι = p + 1) :
    Module.Dual R (grade R ι p) →ₗ[R] R :=
  LinearMap.applyₗ (gradeBoundary a p
    (gradeBasis R ι (p + 1) ⟨Finset.univ, Finset.card_univ.trans h⟩))

/-- The top dual coboundary coefficients generate exactly the ideal of equations. -/
theorem range_dualTopBoundaryEvaluation (a : ι → R) (p : ℕ) (h : Fintype.card ι = p + 1) :
    LinearMap.range (dualTopBoundaryEvaluation a p h) = (Ideal.span (Set.range a) : Submodule R R) := by
  classical
  apply le_antisymm
  · rintro x ⟨g, rfl⟩
    change g (gradeBoundary a p (gradeBasis R ι (p + 1) ⟨Finset.univ, Finset.card_univ.trans h⟩))
      ∈ Ideal.span (Set.range a)
    rw [gradeBoundary_univ a p h, map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul, smul_eq_mul, deleteCoefficient]
    exact ((Ideal.span (Set.range a)).mul_mem_right _ <|
      (Ideal.span (Set.range a)).mul_mem_left _ (Ideal.subset_span (Set.mem_range_self i)))
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    let ε : R := (-1) ^ lowerCard Finset.univ i
    let g := ε • (gradeBasis R ι p).coord (erasedUnivIndex p h i)
    refine ⟨g, ?_⟩
    change g (gradeBoundary a p (gradeBasis R ι (p + 1) ⟨Finset.univ, Finset.card_univ.trans h⟩))
      = a i
    rw [gradeBoundary_univ a p h, map_sum, Finset.sum_eq_single i]
    · simp only [g, map_smul, LinearMap.smul_apply, Basis.coord_apply, Basis.repr_self,
        Finsupp.single_eq_same, smul_eq_mul, mul_one, deleteCoefficient]
      have hε : ε * ε = 1 := by
        dsimp only [ε]
        rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
      change ε * a i * ε = a i
      rw [mul_right_comm, hε, one_mul]
    · intro j _ hji
      have hne : erasedUnivIndex p h j ≠ erasedUnivIndex p h i :=
        (erasedUnivIndex_injective p h).ne hji
      simp [g, Basis.coord_apply, Basis.repr_self, hne]
    · simp

section Ext

variable {n : ℕ} (a : Fin (n + 1) → R)
  (ha : IsWeaklyRegular R (List.ofFn a))

local notation "a₀" => finEquations a
local notation "A" => R ⧸ Ideal.span (Set.range a₀)
local notation "R₀" => ModuleCat.of R R
local notation "Q" => projectiveResolutionOfIsWeaklyRegular a ha

private theorem card_koszulFin_succ : Fintype.card (KoszulFin.{u} (n + 1)) = n + 1 := by simp

local notation "κ" => gradeTopCoordinate (R := R) (n + 1) card_koszulFin_succ
private abbrev topKoszulBasis (R : Type u) [CommRing R] (n : ℕ) :=
  gradeBasis R (KoszulFin.{u} (n + 1)) (n + 1)
local notation "b" => topKoszulBasis R n

/-- The top cocycle with the specified value on the ordered volume. -/
def topKoszulCocycle (r : R) : (Q).complex.X (n + 1) ⟶ R₀ :=
  ModuleCat.ofHom (r • (κ).toLinearMap)

theorem topKoszulCocycle_closed (r : R) :
    (Q).complex.d (n + 2) (n + 1) ≫ topKoszulCocycle a ha r = 0 :=
  (projectiveResolutionOfIsWeaklyRegular_isZero_of_lt a ha (n + 2) (by omega)).eq_of_src _ _

private theorem topKoszulCocycle_apply_basis (r : R) :
    topKoszulCocycle a ha r (b (univGradeIndex (n + 1) card_koszulFin_succ)) = r := by
  change r • (κ) (b (univGradeIndex (n + 1) card_koszulFin_succ)) = r
  rw [gradeTopCoordinate_basis, smul_eq_mul, mul_one]

private theorem topKoszulBoundary_eval_basis (g : (Q).complex.X n ⟶ R₀) :
    ((Q).complex.d (n + 1) n ≫ g) (b (univGradeIndex (n + 1) card_koszulFin_succ)) =
      dualTopBoundaryEvaluation a₀ n card_koszulFin_succ g.hom := by
  have hD : (Q).complex.d (n + 1) n = ModuleCat.ofHom (gradeBoundary a₀ n) :=
    complex_d_succ a₀ n
  rw [hD]
  rfl

/-- The top Ext class whose coordinate on the Koszul volume generator is `r`. -/
def topKoszulExtClass : R →ₗ[R] Ext (ModuleCat.of R A) R₀ (n + 1) where
  toFun r := (Q).extMk (topKoszulCocycle a ha r) (n + 2) rfl (topKoszulCocycle_closed a ha r)
  map_add' r s := by
    rw [ProjectiveResolution.add_extMk]
    congr 1
    apply ModuleCat.hom_ext
    exact add_smul _ _ _
  map_smul' r s := by
    rw [ProjectiveResolution.smul_extMk]
    congr 1
    apply ModuleCat.hom_ext
    exact mul_smul _ _ _

private theorem topKoszulCocycle_eq (g : (Q).complex.X (n + 1) ⟶ R₀) (r : R)
    (h : g (b (univGradeIndex (n + 1) card_koszulFin_succ)) = r) :
    topKoszulCocycle a ha r = g := by
  apply ModuleCat.hom_ext
  apply (b).ext
  intro s
  rw [gradeIndex_eq_univ (n + 1) card_koszulFin_succ s]
  change r • (κ) (b (univGradeIndex (n + 1) card_koszulFin_succ)) = _
  rw [gradeTopCoordinate_basis, smul_eq_mul, mul_one]
  exact h.symm

theorem topKoszulExtClass_surjective : Function.Surjective (topKoszulExtClass a ha) := by
  intro x
  obtain ⟨g, hg, rfl⟩ := (Q).extMk_surjective x (n + 2) rfl
  let r := g (b (univGradeIndex (n + 1) card_koszulFin_succ))
  refine ⟨r, ?_⟩
  change (Q).extMk (topKoszulCocycle a ha r) (n + 2) rfl
    (topKoszulCocycle_closed a ha r) = _
  congr 1
  exact topKoszulCocycle_eq a ha g r rfl

theorem ker_topKoszulExtClass :
    LinearMap.ker (topKoszulExtClass a ha) = (Ideal.span (Set.range a₀) : Submodule R R) := by
  refine Eq.trans ?_ (range_dualTopBoundaryEvaluation a₀ n card_koszulFin_succ)
  ext r
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  change ((Q).extMk (topKoszulCocycle a ha r) (n + 2) rfl
    (topKoszulCocycle_closed a ha r) = 0) ↔ _
  rw [(Q).extMk_eq_zero_iff (topKoszulCocycle a ha r) (n + 2) rfl
    (topKoszulCocycle_closed a ha r) n rfl]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g.hom, ?_⟩
    have he := congrArg (fun k : (Q).complex.X (n + 1) ⟶ R₀ =>
      k (b (univGradeIndex (n + 1) card_koszulFin_succ))) hg
    exact (topKoszulBoundary_eval_basis a ha g).symm.trans
      (he.trans (topKoszulCocycle_apply_basis a ha r))
  · rintro ⟨g, hg⟩
    let φ : (Q).complex.X n ⟶ R₀ := ModuleCat.ofHom g
    refine ⟨φ, ?_⟩
    exact (topKoszulCocycle_eq a ha ((Q).complex.d (n + 1) n ≫ φ) r
      ((topKoszulBoundary_eval_basis a ha φ).trans hg)).symm

/-- For a positive-length weakly regular sequence, the top Ext group is
its quotient, normalized by the Koszul volume generator. -/
def koszulTopExtEquiv :
    A ≃ₗ[R] Ext (ModuleCat.of R A) R₀ (n + 1) :=
  (Submodule.quotEquivOfEq _ _ (ker_topKoszulExtClass a ha).symm).trans
    ((topKoszulExtClass a ha).quotKerEquivOfSurjective (topKoszulExtClass_surjective a ha))

end Ext

section Vanishing

variable {n : ℕ} (a : Fin n → R)
local notation "I" => Ideal.span (Set.range (finEquations a))
local notation "Q₀" => ModuleCat.of R (R ⧸ I)
local notation "R₀" => ModuleCat.of R R

/-- The ideal spanned by the Koszul coordinates is the ideal of the equation list. -/
theorem koszulSpan_eq_ofList : I = Ideal.ofList (List.ofFn a) := by
  change Ideal.span (Set.range (finEquations a)) = Ideal.span {r | r ∈ List.ofFn a}
  congr 1
  ext r
  constructor
  · rintro ⟨i, rfl⟩
    exact List.mem_ofFn.mpr ⟨i.down, rfl⟩
  · intro hr
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hr
    exact ⟨ULift.up i, hi⟩

/-- The finite Koszul resolution gives vanishing above the number of equations. -/
theorem koszulExt_subsingleton_of_lt (ha : IsWeaklyRegular R (List.ofFn a))
    (j : ℕ) (hj : n < j) : Subsingleton (Ext Q₀ R₀ j) := by
  let Q := projectiveResolutionOfIsWeaklyRegular a ha
  suffices hzero : ∀ x : Ext Q₀ R₀ j, x = 0 from
    ⟨fun x y => (hzero x).trans (hzero y).symm⟩
  intro x
  obtain ⟨g, hg, rfl⟩ := Q.extMk_surjective x (j + 1) rfl
  have hg₀ := (projectiveResolutionOfIsWeaklyRegular_isZero_of_lt a ha j hj).eq_of_src g 0
  subst g
  exact Q.extMk_zero (j + 1) rfl

/-- The dual of the quotient by a regular sequence is concentrated in the
codimension of the sequence. -/
theorem koszulExt_subsingleton_of_ne [IsNoetherianRing R] (ha : IsRegular R (List.ofFn a))
    (j : ℕ) (hj : j ≠ n) : Subsingleton (Ext Q₀ R₀ j) := by
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · have hs : Module.support R (R ⧸ I) ⊆ PrimeSpectrum.zeroLocus I := by
      rw [Module.support_eq_zeroLocus, Ideal.annihilator_quotient]
    have hproper : I • (⊤ : Submodule R R) < ⊤ := by
      rw [koszulSpan_eq_ofList, lt_top_iff_ne_top]
      exact ha.top_ne_smul.symm
    have hmem (r : R) (hr : r ∈ List.ofFn a) : r ∈ I := by
      obtain ⟨i, hi⟩ := List.mem_ofFn.mp hr
      exact Ideal.subset_span ⟨ULift.up i, hi⟩
    exact ModuleCat.subsingleton_ext_of_exists_isRegular I Q₀ hs R₀ hproper _ hmem ha j
      (by simpa using hlt)
  · exact koszulExt_subsingleton_of_lt a ha.toIsWeaklyRegular j hgt

end Vanishing

end QtSelection.Geometry.Koszul
