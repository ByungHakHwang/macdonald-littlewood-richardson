module

public import QtSelection.LR.Hive.Dilation
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Topology.Instances.Rat

/-!
# Rational and real hive fibres

Only finitely many linear inequalities must be preserved when replacing
the labels of two real hives by rational labels. A rational-linear map
from the reals to the rationals can fix the rationals and preserve any
given finite list of positive real numbers. This follows by prescribing
nearby rational values on a rational basis of the reals.
-/

@[expose] public section

namespace QtSelection.LR.Hive

/-- A rational-linear map can fix the rationals and preserve positivity on a finite set. -/
theorem exists_rationalLinearMap_positive_on (s : Finset ℝ) (hpos : ∀ x ∈ s, 0 < x) :
    ∃ φ : ℝ →ₗ[ℚ] ℚ, φ 1 = 1 ∧ ∀ x ∈ s, 0 < φ x := by
  classical
  let I := Module.Basis.ofVectorSpaceIndex ℚ ℝ
  let basis : Module.Basis I ℚ ℝ := Module.Basis.ofVectorSpace ℚ ℝ
  let eval (x : ℝ) (values : I → ℝ) : ℝ := basis.constr ℚ values x
  have hcont (x : ℝ) : Continuous (eval x) := by
    simp only [eval, Module.Basis.constr_apply, Finsupp.sum]
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).const_smul ((basis.repr x) i)
  have heval (x : ℝ) : eval x basis = x := by
    have hid : basis.constr ℚ basis = (LinearMap.id : ℝ →ₗ[ℚ] ℝ) :=
      basis.constr_eq ℚ fun _ => rfl
    simp [eval, hid]
  let t := insert (1 : ℝ) s
  let U : Set (I → ℝ) := ⋂ x : ↥t, {values | 0 < eval x values}
  have hopen : IsOpen U := isOpen_iInter_of_finite fun x =>
    isOpen_lt continuous_const (hcont x.val)
  have hmem (values : I → ℝ) : values ∈ U ↔ ∀ x ∈ t, 0 < eval x values := by
    change (values ∈ ⋂ x : ↥t, {values | 0 < eval x values}) ↔ _
    constructor
    · intro h x hx
      exact Set.mem_iInter.mp h ⟨x, hx⟩
    · intro h
      exact Set.mem_iInter.mpr fun x => h x.val x.property
  have hnonempty : U.Nonempty := ⟨basis, (hmem basis).mpr (by
    intro x hx
    rw [heval]
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact zero_lt_one
    · exact hpos x hx)⟩
  have hdense : DenseRange (fun q : I → ℚ => fun i => (q i : ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨_, ⟨q, rfl⟩, hq⟩ := Dense.exists_mem_open hdense hopen hnonempty
  let ψ := basis.constr ℚ q
  have hψ (x : ℝ) : (ψ x : ℝ) = eval x (fun i => (q i : ℝ)) := by
    simp only [ψ, eval, Module.Basis.constr_apply, Finsupp.sum, Rat.cast_sum, Rat.smul_def,
      smul_eq_mul, Rat.cast_mul]
  have hψpos (x : ℝ) (hx : x ∈ t) : 0 < ψ x := by
    have hx' := (hmem _).mp hq x hx
    rw [← hψ] at hx'
    exact_mod_cast hx'
  have h1 := hψpos 1 (Finset.mem_insert_self _ _)
  refine ⟨(ψ 1)⁻¹ • ψ, ?_, ?_⟩
  · simp [smul_eq_mul, inv_mul_cancel₀ h1.ne']
  · intro x hx
    exact mul_pos (inv_pos.mpr h1) (hψpos x (Finset.mem_insert_of_mem hx))

variable {n : ℕ}

/-- Componentwise inclusion of integral boundary lists in the reals. -/
def realBoundary (b : HiveBoundary n ℤ) : HiveBoundary n ℝ :=
  (fun i => b.1 i, fun i => b.2.1 i, fun i => b.2.2 i)

private theorem apply_intCast {φ : ℝ →ₗ[ℚ] ℚ} (hφ : φ 1 = 1) (z : ℤ) :
    φ (z : ℝ) = (z : ℚ) := by
  have h := map_smul φ (z : ℚ) (1 : ℝ)
  simpa [Rat.smul_def, hφ] using h

private noncomputable def slackValues (h : Hive n ℝ) : Finset ℝ :=
  open Classical in
  Finset.univ.image fun p : Vertex n × Vertex n × Vertex n × Vertex n =>
    h.val p.1 + h.val p.2.1 - (h.val p.2.2.1 + h.val p.2.2.2)

private theorem mem_slackValues (h : Hive n ℝ) (a b c e : Vertex n) :
    h.val a + h.val b - (h.val c + h.val e) ∈ slackValues h := by
  classical
  exact Finset.mem_image.mpr ⟨(a, b, c, e), Finset.mem_univ _, rfl⟩

private def rationalize (h : Hive n ℝ) (φ : ℝ →ₗ[ℚ] ℚ)
    (hpositive : ∀ x ∈ slackValues h, 0 < x → 0 < φ x) : Hive n ℚ := by
  have hle (a b c e : Vertex n) (hle : h.val a + h.val b ≤ h.val c + h.val e) :
      φ (h.val a) + φ (h.val b) ≤ φ (h.val c) + φ (h.val e) := by
    have hnonnegative : 0 ≤ h.val c + h.val e - (h.val a + h.val b) := sub_nonneg.mpr hle
    have hφnonnegative : 0 ≤ φ (h.val c + h.val e - (h.val a + h.val b)) := by
      rcases hnonnegative.eq_or_lt with hzero | hpos
      · rw [← hzero, map_zero]
      · exact (hpositive _ (mem_slackValues h c e a b) hpos).le
    rw [map_sub, map_add, map_add, sub_nonneg] at hφnonnegative
    exact hφnonnegative
  refine ⟨φ ∘ h.val, ?_, ?_⟩
  · simp
  · refine ⟨fun j i hj hi => ?_, fun j i hj hi => ?_, fun j i hj hi => ?_⟩
    · exact hle _ _ _ _ (h.rhombusConcave.1 j i hj hi)
    · exact hle _ _ _ _ (h.rhombusConcave.2.1 j i hj hi)
    · exact hle _ _ _ _ (h.rhombusConcave.2.2 j i hj hi)

private theorem rationalize_boundary {b : HiveBoundary n ℤ} (h : Fibre (realBoundary b))
    (φ : ℝ →ₗ[ℚ] ℚ) (hφ : φ 1 = 1)
    (hpositive : ∀ x ∈ slackValues h.val, 0 < x → 0 < φ x) :
    boundary (rationalize h.val φ hpositive) = castBoundary b := by
  ext i
  · change φ _ - φ _ = (b.1 i : ℚ)
    rw [← map_sub]
    have heq : (boundary h.val).1 i = (b.1 i : ℝ) :=
      congrArg (fun b => b.1 i) h.property
    exact (congrArg φ heq).trans (apply_intCast hφ _)
  · change φ _ - φ _ = (b.2.1 i : ℚ)
    rw [← map_sub]
    have heq : (boundary h.val).2.1 i = (b.2.1 i : ℝ) :=
      congrArg (fun b => b.2.1 i) h.property
    exact (congrArg φ heq).trans (apply_intCast hφ _)
  · change φ _ - φ _ = (b.2.2 i : ℚ)
    rw [← map_sub]
    have heq : (boundary h.val).2.2 i = (b.2.2 i : ℝ) :=
      congrArg (fun b => b.2.2 i) h.property
    exact (congrArg φ heq).trans (apply_intCast hφ _)

/-- For an integral boundary, uniqueness of all positive integer stretches implies
uniqueness of the real hive. -/
theorem real_fibre_subsingleton_of_integral_stretches (b : HiveBoundary n ℤ)
    (uniqueStretch : ∀ d : ℕ, 0 < d → Subsingleton (Fibre (d • b))) :
    Subsingleton (Fibre (realBoundary b)) := by
  classical
  refine ⟨fun h g => ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  funext p
  by_contra hne
  let x := |h.val.val p - g.val.val p|
  have hx : 0 < x := abs_pos.mpr (sub_ne_zero.mpr hne)
  let s := insert x ((slackValues h.val ∪ slackValues g.val).filter (fun t => 0 < t))
  obtain ⟨φ, hφ, hpos⟩ := exists_rationalLinearMap_positive_on s (by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hx
    · exact (Finset.mem_filter.mp ht).2)
  have hhpos (t : ℝ) (ht : t ∈ slackValues h.val) (h : 0 < t) : 0 < φ t :=
    hpos t (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ ht, h⟩))
  have hgpos (t : ℝ) (ht : t ∈ slackValues g.val) (h : 0 < t) : 0 < φ t :=
    hpos t (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ ht, h⟩))
  have heq : rationalize h.val φ hhpos = rationalize g.val φ hgpos := by
    have hsub := rational_fibre_subsingleton_of_integral_stretches b uniqueStretch
    exact congrArg Subtype.val <| hsub.elim
      (⟨_, rationalize_boundary h φ hφ hhpos⟩ : Fibre (castBoundary b))
      (⟨_, rationalize_boundary g φ hφ hgpos⟩ : Fibre (castBoundary b))
  have hp : φ (h.val.val p) = φ (g.val.val p) := congrArg (fun h : Hive n ℚ => h.val p) heq
  have hxp := hpos x (Finset.mem_insert_self _ _)
  rcases le_total (0 : ℝ) (h.val.val p - g.val.val p) with hnonneg | hnonpos
  · simp [x, abs_of_nonneg hnonneg, map_sub, hp] at hxp
  · simp [x, abs_of_nonpos hnonpos, map_sub, hp] at hxp

/-- Regard an integer hive as a real hive with the same labels. -/
private def ofInteger (h : IntegerHive n) : Hive n ℝ := by
  have castLe (a b c e : ℤ) (hle : a + b ≤ c + e) : (a : ℝ) + b ≤ (c : ℝ) + e := by
    rw [← Int.cast_add, ← Int.cast_add]
    exact Int.cast_le.mpr hle
  refine ⟨fun p => (h.val p : ℝ), ?_, ?_⟩
  · simp
  · refine ⟨fun j i hj hi => ?_, fun j i hj hi => ?_, fun j i hj hi => ?_⟩
    · exact castLe _ _ _ _ (h.rhombusConcave.1 j i hj hi)
    · exact castLe _ _ _ _ (h.rhombusConcave.2.1 j i hj hi)
    · exact castLe _ _ _ _ (h.rhombusConcave.2.2 j i hj hi)

private theorem boundary_ofInteger (h : IntegerHive n) :
    boundary (ofInteger h) = realBoundary (boundary h) := by
  ext i
  · exact (Int.cast_sub (R := ℝ) _ _).symm
  · exact (Int.cast_sub (R := ℝ) _ _).symm
  · exact (Int.cast_sub (R := ℝ) _ _).symm

/-- One integer hive and uniqueness of all integer stretches imply a unique real hive. -/
theorem existsUnique_real_hive_of_integral_stretches (b : HiveBoundary n ℤ)
    (base : Nonempty (Fibre b))
    (uniqueStretch : ∀ d : ℕ, 0 < d → Subsingleton (Fibre (d • b))) :
    ∃! h : Hive n ℝ, boundary h = realBoundary b := by
  obtain ⟨base⟩ := base
  let h := ofInteger base.val
  have hh : boundary h = realBoundary b := by
    rw [show h = ofInteger base.val from rfl, boundary_ofInteger, base.property]
  refine ⟨h, hh, fun g hg => ?_⟩
  exact congrArg Subtype.val <|
    (real_fibre_subsingleton_of_integral_stretches b uniqueStretch).elim
      (⟨g, hg⟩ : Fibre (realBoundary b)) ⟨h, hh⟩

end QtSelection.LR.Hive
