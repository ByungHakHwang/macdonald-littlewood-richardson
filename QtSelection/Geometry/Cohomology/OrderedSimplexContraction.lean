module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Fin.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The augmented chain complex of an ordered simplex

Adjoining the least vertex contracts the augmented complex of increasing tuples. The formula
also covers the empty tuple, which represents the augmentation target.
-/

@[expose] public section

noncomputable section

namespace QtSelection.Geometry.Cohomology.OrderedSimplex

universe u

variable {ι : Type u} [LinearOrder ι]

/-- A strictly increasing tuple of `n` vertices, with the empty tuple in degree zero. -/
abbrev Index (ι : Type u) [LinearOrder ι] (n : ℕ) := {x : Fin n → ι // StrictMono x}

/-- Delete the specified vertex of a simplex. -/
def face {n : ℕ} (x : Index ι (n + 1)) (j : Fin (n + 1)) : Index ι n :=
  ⟨x.val ∘ j.succAbove, x.property.comp (Fin.strictMono_succAbove j)⟩

section LeastVertex

variable [OrderBot ι]

/-- Add the least vertex to a simplex that does not already contain it. -/
def consBottom {n : ℕ} (x : Index ι n) (h : ∀ j, x.val j ≠ ⊥) : Index ι (n + 1) :=
  ⟨Fin.cons ⊥ x.val, by
    intro i j hij
    refine Fin.cases ?_ (fun i ↦ ?_) i hij
    · refine Fin.cases (by simp) (fun j _ ↦ ?_) j
      exact bot_lt_iff_ne_bot.mpr (h j)
    · refine Fin.cases (by simp) (fun j hij ↦ ?_) j
      exact x.property (Fin.succ_lt_succ_iff.mp hij)⟩

@[simp]
theorem face_consBottom_zero {n : ℕ} (x : Index ι n) (h : ∀ j, x.val j ≠ ⊥) :
    face (consBottom x h) 0 = x := by
  apply Subtype.ext
  funext j
  simp [face, consBottom]

@[simp]
theorem face_consBottom_succ {n : ℕ} (x : Index ι (n + 1)) (h : ∀ j, x.val j ≠ ⊥)
    (i : Fin (n + 1)) :
    face (consBottom x h) i.succ = consBottom (face x i) (fun j ↦ h (i.succAbove j)) := by
  apply Subtype.ext
  funext j
  refine Fin.cases ?_ (fun j ↦ ?_) j
  · simp [face, consBottom]
  · simp [face, consBottom, Fin.removeNth]

private theorem face_zero_avoids_bot {n : ℕ} (x : Index ι (n + 1))
    (hx : x.val 0 = ⊥) (j : Fin n) : (face x 0).val j ≠ ⊥ :=
  ne_of_gt (show ⊥ < (face x 0).val j by
    simpa [face, hx] using x.property (Fin.succ_pos j))

private theorem consBottom_face_zero {n : ℕ} (x : Index ι (n + 1))
    (hx : x.val 0 = ⊥) : consBottom (face x 0) (face_zero_avoids_bot x hx) = x := by
  apply Subtype.ext
  funext j
  refine Fin.cases ?_ (fun j ↦ ?_) j
  · exact hx.symm
  · simp [consBottom, face]

private theorem face_succ_contains_bot {n : ℕ} (x : Index ι (n + 2))
    (hx : x.val 0 = ⊥) (j : Fin (n + 1)) : ¬ ∀ i, (face x j.succ).val i ≠ ⊥ :=
  fun h ↦ h 0 (by simpa [face] using hx)

private theorem contains_bot_first {n : ℕ} (x : Index ι (n + 1))
    (hx : ¬ ∀ i, x.val i ≠ ⊥) : x.val 0 = ⊥ := by
  push Not at hx
  obtain ⟨i, hi⟩ := hx
  exact le_antisymm (by simpa [hi] using x.property.monotone (Fin.zero_le i)) bot_le

end LeastVertex

variable {R : Type u} [Ring R]

/-- The free chain module on the strictly increasing tuples. -/
abbrev Chains (R : Type u) [Ring R] (ι : Type u) [LinearOrder ι] (n : ℕ) := Index ι n →₀ R

/-- The alternating boundary, including the augmentation to the empty simplex. -/
def boundary (n : ℕ) : Chains R ι (n + 1) →ₗ[R] Chains R ι n :=
  Finsupp.linearCombination R fun x ↦
    ∑ i : Fin (n + 1), ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.single (face x i) 1

@[simp]
theorem boundary_single (n : ℕ) (x : Index ι (n + 1)) (r : R) :
    boundary n (Finsupp.single x r) =
      ∑ i : Fin (n + 1), ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.single (face x i) r := by
  rw [boundary, Finsupp.linearCombination_single, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h := map_zsmul (DistribSMul.toAddMonoidHom (Chains R ι n) r)
    ((-1 : ℤ) ^ (i : ℕ)) (Finsupp.single (face x i) (1 : R))
  change r • (((-1 : ℤ) ^ (i : ℕ)) • Finsupp.single (face x i) (1 : R)) =
    ((-1 : ℤ) ^ (i : ℕ)) • (r • Finsupp.single (face x i) (1 : R)) at h
  rw [h, Finsupp.smul_single]
  simp

variable [OrderBot ι]

/-- The contraction induced by adjoining the least vertex to each eligible simplex. -/
def cone (n : ℕ) : Chains R ι n →ₗ[R] Chains R ι (n + 1) := by
  classical
  exact Finsupp.linearCombination R fun x ↦
    if h : ∀ i, x.val i ≠ ⊥ then Finsupp.single (consBottom x h) 1 else 0

@[simp]
theorem cone_single_of_avoids_bot (n : ℕ) (x : Index ι n) (r : R) (h : ∀ i, x.val i ≠ ⊥) :
    cone n (Finsupp.single x r) = Finsupp.single (consBottom x h) r := by
  rw [cone, Finsupp.linearCombination_single, dite_eq_left h, Finsupp.smul_single]
  simp

@[simp]
theorem cone_single_of_contains_bot (n : ℕ) (x : Index ι n) (r : R)
    (h : ¬ ∀ i, x.val i ≠ ⊥) : cone n (Finsupp.single x r) = 0 := by
  simp only [cone, Finsupp.linearCombination_single, dite_eq_right h, smul_zero]

/-- The ordered simplex with a least vertex satisfies the augmented contraction identity. -/
theorem boundary_cone (n : ℕ) :
    (boundary (n + 1) : Chains R ι (n + 2) →ₗ[R] _).comp (cone (n + 1)) +
      (cone n).comp (boundary n) = LinearMap.id := by
  apply Finsupp.lhom_ext
  intro x r
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply]
  by_cases hx : ∀ i, x.val i ≠ ⊥
  · rw [cone_single_of_avoids_bot _ _ _ hx, boundary_single, boundary_single, map_sum,
      Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_zsmul, face_consBottom_zero, Fin.val_succ]
    have hterm (i : Fin (n + 1)) :
        cone n (((-1 : ℤ) ^ (i : ℕ)) • Finsupp.single (face x i) r) =
          ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.single (face (consBottom x hx) i.succ) r := by
      rw [map_zsmul, cone_single_of_avoids_bot _ _ _ (fun j ↦ hx (i.succAbove j)),
        face_consBottom_succ]
    simp only [hterm, pow_succ, mul_neg, mul_one, neg_zsmul, Finset.sum_neg_distrib,
      neg_add_cancel_right]
  · have h₀ := contains_bot_first x hx
    rw [cone_single_of_contains_bot _ _ _ hx, map_zero, zero_add, boundary_single, Fin.sum_univ_succ,
      map_add]
    simp only [Fin.val_zero, pow_zero, one_zsmul,
      cone_single_of_avoids_bot _ _ _ (face_zero_avoids_bot x h₀), consBottom_face_zero x h₀]
    cases n with
    | zero => simp
    | succ n =>
      simp only [map_sum, map_zsmul, cone_single_of_contains_bot _ _ _ (face_succ_contains_bot x h₀ _),
        smul_zero, Finset.sum_const_zero, add_zero]

/-- The contraction at the empty simplex is a section of the augmentation. -/
theorem augmentation_cone :
    (boundary 0 : Chains R ι 1 →ₗ[R] _).comp (cone 0) = LinearMap.id := by
  apply Finsupp.lhom_ext
  intro x r
  have hx : ∀ i, x.val i ≠ ⊥ := fun i ↦ Fin.elim0 i
  simp [cone_single_of_avoids_bot _ _ _ hx]

/-- Every cycle at a nonempty simplex degree is a boundary. -/
theorem boundary_surj_ker (n : ℕ) (z : Chains R ι (n + 1)) (hz : boundary n z = 0) :
    ∃ w : Chains R ι (n + 2), boundary (n + 1) w = z := by
  refine ⟨cone (n + 1) z, ?_⟩
  have h := LinearMap.congr_fun (boundary_cone (R := R) (ι := ι) n) z
  simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
    hz, map_zero, add_zero] using h

/-- The augmented boundary to the empty simplex is surjective. -/
theorem augmentation_surjective : Function.Surjective (boundary (R := R) (ι := ι) 0) :=
  fun z ↦ ⟨cone 0 z, LinearMap.congr_fun (augmentation_cone (R := R) (ι := ι)) z⟩

end QtSelection.Geometry.Cohomology.OrderedSimplex

noncomputable section

namespace QtSelection.Geometry.Cohomology.FullSimplex

universe u

variable {ι R : Type u} [Ring R]

abbrev Chains (R ι : Type u) [Ring R] (n : ℕ) := (Fin n → ι) →₀ R

def face {n : ℕ} (x : Fin (n + 1) → ι) (i : Fin (n + 1)) : Fin n → ι := x ∘ i.succAbove

def boundary (n : ℕ) : Chains R ι (n + 1) →ₗ[R] Chains R ι n :=
  Finsupp.linearCombination R fun x ↦
    ∑ i : Fin (n + 1), ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.single (face x i) (1 : R)

@[simp]
theorem boundary_single (n : ℕ) (x : Fin (n + 1) → ι) (r : R) :
    boundary n (Finsupp.single x r) =
      ∑ i : Fin (n + 1), ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.single (face x i) r := by
  rw [boundary, Finsupp.linearCombination_single, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let b : Chains R ι n := Finsupp.single (face x i) (1 : R)
  have h := map_zsmul (DistribSMul.toAddMonoidHom (Chains R ι n) r)
    ((-1 : ℤ) ^ (i : ℕ)) b
  change r • (((-1 : ℤ) ^ (i : ℕ)) • b) = ((-1 : ℤ) ^ (i : ℕ)) • (r • b) at h
  rw [h]
  simp [b, Finsupp.smul_single]

def cone (b : ι) (n : ℕ) : Chains R ι n →ₗ[R] Chains R ι (n + 1) :=
  Finsupp.lmapDomain R R (fun x j ↦ Fin.cons (α := fun _ ↦ ι) b x j)

@[simp]
theorem cone_single (b : ι) (n : ℕ) (x : Fin n → ι) (r : R) :
    cone b n (Finsupp.single x r) = Finsupp.single (Fin.cons b x) r := Finsupp.mapDomain_single

@[simp] theorem face_cons_zero (b : ι) {n : ℕ} (x : Fin n → ι) :
    face (Fin.cons b x) 0 = x := by
  funext j
  simp [face]

@[simp] theorem face_cons_succ (b : ι) {n : ℕ} (x : Fin (n + 1) → ι) (i : Fin (n + 1)) :
    face (Fin.cons b x) i.succ = Fin.cons b (face x i) := by
  funext j
  cases j using Fin.cases with
  | zero => simp [face]
  | succ j => simp [face]

/-- Prepending any chosen vertex contracts the augmented complex on all tuples. -/
theorem boundary_cone (b : ι) (n : ℕ) :
    (boundary (n + 1) : Chains R ι (n + 2) →ₗ[R] _).comp (cone b (n + 1)) +
      (cone b n).comp (boundary n) = LinearMap.id := by
  apply Finsupp.lhom_ext
  intro x r
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, cone_single,
    boundary_single, Fin.sum_univ_succ (f := fun i : Fin (n + 2) ↦ _),
    Fin.val_zero, pow_zero, one_zsmul, face_cons_zero, Fin.val_succ, face_cons_succ,
    map_sum, map_zsmul, pow_succ, mul_neg, mul_one, neg_zsmul, Finset.sum_neg_distrib,
    neg_add_cancel_right]

/-- The empty tuple is the augmentation target and its cone is a section. -/
theorem augmentation_cone (b : ι) :
    (boundary 0 : Chains R ι 1 →ₗ[R] _).comp (cone b 0) = LinearMap.id := by
  apply Finsupp.lhom_ext
  intro x r
  simp

/-- Every cycle in a positive tuple length is a boundary. -/
theorem boundary_surj_ker (b : ι) (n : ℕ) (z : Chains R ι (n + 1))
    (hz : boundary n z = 0) : ∃ w : Chains R ι (n + 2), boundary (n + 1) w = z := by
  refine ⟨cone b (n + 1) z, ?_⟩
  have h := LinearMap.congr_fun (boundary_cone (R := R) b n) z
  simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, hz, map_zero, add_zero] using h

end QtSelection.Geometry.Cohomology.FullSimplex
