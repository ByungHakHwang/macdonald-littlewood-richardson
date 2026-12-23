import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# The centralizer of a nilpotent Jordan shift

Matrices commuting with the shift preserve a filtration indexed by position
within a Jordan block and the length of the block. On the associated graded,
the action on each multiplicity space is independent of the position.
-/

namespace QtSelection.Geometry.Punctual

open Matrix

variable {ι K : Type*} [Fintype ι] [DecidableEq ι]

/-- The basis of an endomorphism with the prescribed Jordan block lengths. -/
abbrev JordanCell (s : ι → ℕ) := Σ i : ι, Fin (s i)

omit [Fintype ι] [DecidableEq ι] in
private theorem cell_eq_iff {s : ι → ℕ} {a b : JordanCell s} :
    a = b ↔ a.1 = b.1 ∧ a.2.val = b.2.val := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rcases a with ⟨i, a⟩
    rcases b with ⟨j, b⟩
    rintro ⟨h, hab⟩
    dsimp at h hab
    subst j
    exact congrArg (Sigma.mk i) (Fin.ext hab)

variable [Semiring K] (s : ι → ℕ)

/-- The nilpotent Jordan matrix, shifting position upwards in each block. -/
def jordanShift : Matrix (JordanCell s) (JordanCell s) K := fun a b ↦
  if a.1 = b.1 ∧ a.2.val = b.2.val + 1 then 1 else 0

/-- A matrix entry extended by zero beyond the ends of the chains. -/
def jordanEntry (A : Matrix (JordanCell s) (JordanCell s) K)
    (i : ι) (e : ℕ) (j : ι) (d : ℕ) : K :=
  if he : e < s i then
    if hd : d < s j then A ⟨i, ⟨e, he⟩⟩ ⟨j, ⟨d, hd⟩⟩ else 0
  else 0

omit [Fintype ι] [DecidableEq ι] in
@[simp]
theorem jordanEntry_inRange (A : Matrix (JordanCell s) (JordanCell s) K)
    (a b : JordanCell s) : jordanEntry s A a.1 a.2.val b.1 b.2.val = A a b := by
  rcases a with ⟨i, a⟩
  rcases b with ⟨j, b⟩
  rcases a with ⟨e, he⟩
  rcases b with ⟨d, hd⟩
  simp only [jordanEntry, he, hd, dite_eq_left]

/-- Left multiplication shifts rows and makes the first row in each chain zero. -/
theorem jordanShift_mul_entry (A : Matrix (JordanCell s) (JordanCell s) K)
    (a b : JordanCell s) :
    (jordanShift (K := K) s * A) a b =
      if a.2.val = 0 then 0 else jordanEntry s A a.1 (a.2.val - 1) b.1 b.2.val := by
  by_cases ha : a.2.val = 0
  · rw [ite_eq_left ha, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro c _
    have hc : a.2.val ≠ c.2.val + 1 := by omega
    simp only [jordanShift, hc, and_false, ite_false, zero_mul]
  · let p : JordanCell s := ⟨a.1, ⟨a.2.val - 1, by have := a.2.isLt; omega⟩⟩
    have hp : a.2.val = p.2.val + 1 := by dsimp [p]; omega
    rw [ite_eq_right ha, Matrix.mul_apply, Finset.sum_eq_single p]
    · rw [show jordanShift (K := K) s a p = 1 from ite_eq_left ⟨rfl, hp⟩, one_mul,
          ← jordanEntry_inRange s A p b]
    · intro c _ hc
      have h : ¬ (a.1 = c.1 ∧ a.2.val = c.2.val + 1) := by
        rintro ⟨h, hc'⟩
        apply hc
        refine cell_eq_iff.mpr ⟨h.symm, ?_⟩
        omega
      simp only [jordanShift, h, ite_false, zero_mul]
    · simp

/-- Right multiplication shifts columns and makes the last column in each chain zero. -/
theorem mul_jordanShift_entry (A : Matrix (JordanCell s) (JordanCell s) K)
    (a b : JordanCell s) :
    (A * jordanShift (K := K) s) a b = jordanEntry s A a.1 a.2.val b.1 (b.2.val + 1) := by
  by_cases hb : b.2.val + 1 < s b.1
  · let p : JordanCell s := ⟨b.1, ⟨b.2.val + 1, hb⟩⟩
    rw [Matrix.mul_apply, Finset.sum_eq_single p]
    · rw [show jordanShift (K := K) s p b = 1 by simp [jordanShift, p], mul_one,
          ← jordanEntry_inRange s A a p]
    · intro c _ hc
      have h : ¬ (c.1 = b.1 ∧ c.2.val = b.2.val + 1) := by
        rintro ⟨h, hc'⟩
        exact hc (cell_eq_iff.mpr ⟨h, hc'⟩)
      simp only [jordanShift, h, ite_false, mul_zero]
    · simp
  · simp only [jordanEntry, a.2.isLt, dite_eq_left, hb, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro c _
    have h : ¬ (c.1 = b.1 ∧ c.2.val = b.2.val + 1) := by
      rintro ⟨h, hc⟩
      exact hb (hc.symm.trans_lt (c.2.isLt.trans_eq (congrArg s h)))
    simp only [jordanShift, h, ite_false, mul_zero]

variable {s}

private theorem jordanEntry_step (A : Matrix (JordanCell s) (JordanCell s) K)
    (hA : Commute (jordanShift s) A) {i j : ι} {e d : ℕ} (he : e < s i) (hd : d < s j) :
    jordanEntry s A i e j (d + 1) =
      if e = 0 then 0 else jordanEntry s A i (e - 1) j d := by
  let a : JordanCell s := ⟨i, ⟨e, he⟩⟩
  let b : JordanCell s := ⟨j, ⟨d, hd⟩⟩
  exact (mul_jordanShift_entry s A a b).symm.trans
    ((congrArg (fun B : Matrix (JordanCell s) (JordanCell s) K ↦ B a b) hA.eq.symm).trans
      (jordanShift_mul_entry s A a b))

/-- Every column of a block-commuting matrix is obtained by shifting the
first column of its source block. The formula includes the first out-of-range
column, so it also records the constraint at the end of the chain. -/
theorem jordanEntry_eq_firstColumn (A : Matrix (JordanCell s) (JordanCell s) K)
    (hA : Commute (jordanShift s) A) {i j : ι} {e d : ℕ} (he : e < s i) (hd : d ≤ s j) :
    jordanEntry s A i e j d = if d ≤ e then jordanEntry s A i (e - d) j 0 else 0 := by
  induction d generalizing e with
  | zero => simp
  | succ d ih =>
    rw [jordanEntry_step A hA he (show d < s j by omega)]
    by_cases hz : e = 0
    · simp [hz]
    · rw [ite_eq_right hz, ih (by omega) (by omega)]
      have hle : d ≤ e - 1 ↔ d + 1 ≤ e := by omega
      simp only [hle, show e - 1 - d = e - (d + 1) by omega]

/-- Nonzero entries in a commuting matrix can only increase the chain
position; at equal positions they can only go to a block of weakly smaller size. -/
theorem jordanEntry_support (A : Matrix (JordanCell s) (JordanCell s) K)
    (hA : Commute (jordanShift s) A) (a b : JordanCell s) (hab : A a b ≠ 0) :
    b.2.val ≤ a.2.val ∧ s a.1 + b.2.val ≤ s b.1 + a.2.val := by
  have hentry := jordanEntry_eq_firstColumn A hA a.2.isLt b.2.isLt.le
  rw [jordanEntry_inRange] at hentry
  have hpos : b.2.val ≤ a.2.val := by
    by_contra h
    rw [ite_eq_right h] at hentry
    exact hab hentry
  refine ⟨hpos, ?_⟩
  by_contra! hsize
  let f := a.2.val - b.2.val
  have hf : f + s b.1 < s a.1 := by dsimp [f]; omega
  have hlast := jordanEntry_eq_firstColumn A hA hf (Nat.le_refl (s b.1))
  have hzero : jordanEntry s A a.1 (f + s b.1) b.1 (s b.1) = 0 := by
    simp [jordanEntry, hf]
  rw [hzero, ite_eq_left (show s b.1 ≤ f + s b.1 by omega), Nat.add_sub_cancel] at hlast
  rw [ite_eq_left hpos] at hentry
  exact hab (hentry.trans hlast.symm)

/-- The filtration degree of a Jordan basis vector, ordered by reverse chain
position and then by chain length. -/
def jordanGrade (s : ι → ℕ) (a : JordanCell s) : (OrderDual ℕ) ×ₗ ℕ :=
  toLex (OrderDual.toDual a.2.val, s a.1)

/-- A matrix commuting with the Jordan shift is block triangular for the
position-and-length filtration. -/
theorem blockTriangular_of_commute_jordanShift (A : Matrix (JordanCell s) (JordanCell s) K)
    (hA : Commute (jordanShift s) A) : A.BlockTriangular (jordanGrade s) := by
  intro a b h
  by_contra hab
  obtain ⟨hpos, hsize⟩ := jordanEntry_support A hA a b hab
  rcases Prod.Lex.toLex_lt_toLex.mp h with hlt | ⟨heq, hlt⟩
  · exact (Nat.not_lt_of_ge hpos) hlt
  · change b.2.val = a.2.val at heq
    change s b.1 < s a.1 at hlt
    omega

section BlockTriangular

variable {m G R : Type*} [Fintype m] [DecidableEq m] [LinearOrder G] [CommRing R]
variable {g : m → G}

omit [DecidableEq m] in
/-- On block triangular matrices, each diagonal block commutes with multiplication. -/
theorem diagonalBlock_mul {A B : Matrix m m R} (hA : A.BlockTriangular g)
    (hB : B.BlockTriangular g) (k : G) :
    (A * B).toSquareBlock g k = A.toSquareBlock g k * B.toSquareBlock g k := by
  classical
  change (A * B).toBlock (fun i ↦ g i = k) (fun i ↦ g i = k) = _
  rw [Matrix.toBlock_mul_eq_add (fun i ↦ g i = k) (fun i ↦ g i = k) (fun i ↦ g i = k)]
  ext i j : 1
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.toBlock_apply, Matrix.toSquareBlock_def,
    Matrix.of_apply]
  rw [show (∑ x : {x // ¬g x = k}, A i x * B x j) = 0 by
    apply Finset.sum_eq_zero
    intro x _
    rcases lt_or_gt_of_ne x.property with hx | hx
    · rw [hA (hx.trans_eq i.property.symm), zero_mul]
    · rw [hB (j.property.trans_lt hx), mul_zero], add_zero]

/-- Diagonal-block extraction commutes with powers of a block triangular matrix. -/
theorem diagonalBlock_pow {A : Matrix m m R} (hA : A.BlockTriangular g) (k : G) (e : ℕ) :
    (A ^ e).toSquareBlock g k = (A.toSquareBlock g k) ^ e := by
  induction e with
  | zero => rw [pow_zero, pow_zero]; exact Matrix.toBlock_one_self _
  | succ e ih => rw [pow_succ, pow_succ, diagonalBlock_mul (hA.pow e) hA, ih]

end BlockTriangular

section Multiplicity

omit [Fintype ι] [DecidableEq ι] in
private theorem jordanGrade_eq_iff (s : ι → ℕ) (a : JordanCell s) (d k : ℕ) :
    jordanGrade s a = toLex (OrderDual.toDual d, k) ↔ a.2.val = d ∧ s a.1 = k := by
  rw [jordanGrade, toLex.injective.eq_iff, Prod.mk.injEq]
  rfl

/-- The multiplicity space for blocks of length `k`. -/
abbrev JordanMultiplicity (s : ι → ℕ) (k : ℕ) := {i : ι // s i = k}

/-- At a valid chain position, the filtration degree labels exactly the
Jordan blocks of the specified length. -/
def jordanGradeEquiv (s : ι → ℕ) (d k : ℕ) (h : d < k) :
    {a : JordanCell s // jordanGrade s a = toLex (OrderDual.toDual d, k)} ≃
      JordanMultiplicity s k where
  toFun a := ⟨a.val.1, (jordanGrade_eq_iff s a.val d k |>.mp a.property).2⟩
  invFun i := ⟨⟨i.val, ⟨d, i.property.symm ▸ h⟩⟩,
    (jordanGrade_eq_iff s _ d k).mpr ⟨rfl, i.property⟩⟩
  left_inv a := Subtype.ext (cell_eq_iff.mpr
    ⟨rfl, (jordanGrade_eq_iff s a.val d k |>.mp a.property).1.symm⟩)
  right_inv _ := Subtype.ext rfl

/-- The action on the heads of the chains of each specified length. -/
def jordanTopBlock (A : Matrix (JordanCell s) (JordanCell s) K) (k : ℕ) :
    Matrix (JordanMultiplicity s k) (JordanMultiplicity s k) K := fun i j ↦
  jordanEntry s A i.val 0 j.val 0

/-- All diagonal blocks belonging to the same length coincide after reindexing,
regardless of their positions in the Jordan chains. -/
theorem reindex_diagonalBlock_eq_jordanTopBlock (A : Matrix (JordanCell s) (JordanCell s) K)
    (hA : Commute (jordanShift s) A) (d k : ℕ) (h : d < k) :
    reindex (jordanGradeEquiv s d k h) (jordanGradeEquiv s d k h)
      (A.toSquareBlock (jordanGrade s) (toLex (OrderDual.toDual d, k))) = jordanTopBlock A k := by
  ext i j : 1
  let a : JordanCell s := ⟨i.val, ⟨d, i.property.symm ▸ h⟩⟩
  let b : JordanCell s := ⟨j.val, ⟨d, j.property.symm ▸ h⟩⟩
  change A a b = jordanEntry s A i.val 0 j.val 0
  rw [← jordanEntry_inRange s A a b]
  change jordanEntry s A i.val d j.val d = jordanEntry s A i.val 0 j.val 0
  rw [jordanEntry_eq_firstColumn A hA a.2.isLt b.2.isLt.le, ite_eq_left le_rfl, Nat.sub_self]

end Multiplicity

section Nilpotent

open Polynomial

variable {R m G : Type*} [CommRing R] [IsDomain R]
variable [Fintype m] [DecidableEq m] [LinearOrder G] {g : m → G}

/-- A matrix over a domain is nilpotent exactly when its characteristic
polynomial is the corresponding power of the variable. -/
theorem isNilpotent_matrix_iff_charpoly (A : Matrix m m R) :
    IsNilpotent A ↔ A.charpoly = X ^ Fintype.card m := by
  refine ⟨fun h ↦ sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h).eq_zero,
    fun h ↦ ⟨Fintype.card m, ?_⟩⟩
  simpa only [h, map_pow, aeval_X] using A.aeval_self_charpoly

/-- A block triangular matrix is nilpotent exactly when its diagonal
blocks are nilpotent. -/
theorem isNilpotent_iff_forall_diagonalBlocks {A : Matrix m m R} (hA : A.BlockTriangular g) :
    IsNilpotent A ↔ ∀ k : G, IsNilpotent (A.toSquareBlock g k) := by
  constructor
  · rintro ⟨e, he⟩ k
    refine ⟨e, ?_⟩
    rw [← diagonalBlock_pow hA k e, he]
    rfl
  · intro hk
    apply (isNilpotent_matrix_iff_charpoly A).mpr
    rw [hA.charpoly]
    let f (k : G) := Fintype.card {i : m // g i = k}
    calc
      _ = ∏ k ∈ Finset.univ.image g, (X : R[X]) ^ f k :=
        Finset.prod_congr rfl fun k _ ↦ (isNilpotent_matrix_iff_charpoly _).mp (hk k)
      _ = (X : R[X]) ^ ∑ k ∈ Finset.univ.image g, f k := Finset.prod_pow_eq_pow_sum ..
      _ = _ := by
        congr 1
        simpa only [f, Fintype.card_subtype, Finset.card_univ] using
          (Finset.card_eq_sum_card_image g (Finset.univ : Finset m)).symm

end Nilpotent

section JordanNilpotent

variable {R : Type*} [CommRing R] [IsDomain R]

/-- A matrix commuting with a nilpotent Jordan matrix is nilpotent exactly
when its induced endomorphism on each multiplicity space is nilpotent. -/
theorem isNilpotent_iff_jordanTopBlocks (A : Matrix (JordanCell s) (JordanCell s) R)
    (hA : Commute (jordanShift s) A) :
    IsNilpotent A ↔ ∀ k : ℕ, IsNilpotent (jordanTopBlock A k) := by
  have htri := blockTriangular_of_commute_jordanShift A hA
  rw [isNilpotent_iff_forall_diagonalBlocks htri]
  constructor
  · intro h k
    by_cases hk : 0 < k
    · have hnil := h (toLex (OrderDual.toDual 0, k))
      rw [isNilpotent_matrix_iff_charpoly] at hnil ⊢
      rw [← reindex_diagonalBlock_eq_jordanTopBlock A hA 0 k hk, Matrix.charpoly_reindex, hnil,
        Fintype.card_congr (jordanGradeEquiv s 0 k hk)]
    · have hk₀ : k = 0 := by omega
      subst k
      -- Zero-length summands contribute a zero matrix even if formally present.
      have hz : jordanTopBlock A 0 = 0 := by
        ext i j : 1
        change jordanEntry s A i.val 0 j.val 0 = 0
        simp [jordanEntry, i.property]
      rw [hz]
      exact ⟨1, by simp⟩
  · intro h q
    let d := OrderDual.ofDual (ofLex q).1
    let k := (ofLex q).2
    have hq : q = toLex (OrderDual.toDual d, k) := rfl
    rw [hq]
    by_cases hk : d < k
    · have hnil := h k
      rw [isNilpotent_matrix_iff_charpoly] at hnil ⊢
      rwa [← reindex_diagonalBlock_eq_jordanTopBlock A hA d k hk, Matrix.charpoly_reindex,
        ← Fintype.card_congr (jordanGradeEquiv s d k hk)] at hnil
    · let hEmpty : IsEmpty {a : JordanCell s // jordanGrade s a = toLex (OrderDual.toDual d, k)} :=
        ⟨fun a ↦ hk (by simpa [(jordanGrade_eq_iff s a.val d k |>.mp a.property).1,
          (jordanGrade_eq_iff s a.val d k |>.mp a.property).2] using a.val.2.isLt)⟩
      have hz : A.toSquareBlock (jordanGrade s) (toLex (OrderDual.toDual d, k)) = 0 :=
        Subsingleton.elim _ _
      rw [hz]
      exact ⟨1, by simp⟩

end JordanNilpotent

end QtSelection.Geometry.Punctual
