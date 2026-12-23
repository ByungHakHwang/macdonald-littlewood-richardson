import QtSelection.Geometry.MonomialChart.Representable
import Mathlib.LinearAlgebra.Matrix.BaseChange

/-!
# Recovering a Ferrers frame from cyclic operator data

The columns of a change-of-basis matrix are the values of the prescribed
basis words on the cyclic vector. Consequently a subfield containing all
entries of the framed triple also contains the frame, its inverse, and the
original Ferrers chart point.
-/

namespace QtSelection.Geometry.Punctual

open Matrix MonomialChart.Representable

section Reconstruction

variable {ι η R : Type*} [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η] [CommRing R]

private theorem pow_mul_of_intertwine (X : Matrix η η R) (A : Matrix ι ι R)
    (B : Matrix η ι R) (h : X * B = B * A) (d : ℕ) : X ^ d * B = B * A ^ d := by
  induction d with
  | zero => simp
  | succ d ih => calc
      X ^ (d + 1) * B = X ^ d * (X * B) := by rw [pow_succ, Matrix.mul_assoc]
      _ = (X ^ d * B) * A := by rw [h, Matrix.mul_assoc]
      _ = B * A ^ (d + 1) := by rw [ih, pow_succ, Matrix.mul_assoc]

/-- In a transported frame, the prescribed basis words applied to the cyclic
vector are exactly the columns of the matrix transporting the frame. -/
theorem frame_column_eq_cyclic_word {w : ι → ℕ × ℕ} (P : MatrixPoint R w)
    (X Y : Matrix η η R) (v : η → R) (B : Matrix η ι R)
    (hX : X * B = B * P.x) (hY : Y * B = B * P.y) (hv : v = B *ᵥ P.vector)
    (j : ι) : B.col j = (X ^ (w j).1 * Y ^ (w j).2) *ᵥ v := by
  have hWord : (X ^ (w j).1 * Y ^ (w j).2) * B = B * (P.x ^ (w j).1 * P.y ^ (w j).2) :=
    calc
      _ = X ^ (w j).1 * (Y ^ (w j).2 * B) := Matrix.mul_assoc ..
      _ = (X ^ (w j).1 * B) * P.y ^ (w j).2 := by
        rw [pow_mul_of_intertwine Y P.y B hY, Matrix.mul_assoc]
      _ = _ := by rw [pow_mul_of_intertwine X P.x B hX, Matrix.mul_assoc]
  rw [hv, Matrix.mulVec_mulVec, hWord, ← Matrix.mulVec_mulVec, P.word_eq, Matrix.mulVec_single_one]

end Reconstruction

section Subfield

variable {ι η L : Type*} [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η] [Field L]

private theorem subfield_mul_entries {m n o : Type*} [Fintype n]
    (S : Subfield L) {A : Matrix m n L} {B : Matrix n o L}
    (hA : ∀ i j, A i j ∈ S) (hB : ∀ i j, B i j ∈ S) (i : m) (j : o) : (A * B) i j ∈ S :=
  S.sum_mem fun k _ ↦ S.mul_mem (hA i k) (hB k j)

private theorem subfield_pow_entries {m : Type*} [Fintype m] [DecidableEq m]
    (S : Subfield L) {A : Matrix m m L} (hA : ∀ i j, A i j ∈ S) (d : ℕ) :
    ∀ i j, (A ^ d) i j ∈ S := by
  induction d with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    split
    · exact S.one_mem
    · exact S.zero_mem
  | succ d ih => rw [pow_succ]; exact subfield_mul_entries S ih hA

private theorem subfield_mulVec_entries {m n : Type*} [Fintype n]
    (S : Subfield L) {A : Matrix m n L} {v : n → L}
    (hA : ∀ i j, A i j ∈ S) (hv : ∀ i, v i ∈ S) (i : m) : (A *ᵥ v) i ∈ S :=
  S.sum_mem fun k _ ↦ S.mul_mem (hA i k) (hv k)

/-- A subfield containing the transported operators and cyclic vector contains
the change-of-basis matrix and its inverse, and the original chart coordinates. -/
theorem frame_and_chart_entries_mem_of_cyclic_entries_mem {w : ι → ℕ × ℕ}
    (P : MatrixPoint L w) (S : Subfield L) (e : η ≃ ι)
    (X Y : Matrix η η L) (v : η → L) (B : Matrix η ι L) (C : Matrix ι η L)
    (hBC : B * C = 1) (hCB : C * B = 1)
    (hX : X * B = B * P.x) (hY : Y * B = B * P.y) (hv : v = B *ᵥ P.vector)
    (hx : ∀ i j, X i j ∈ S) (hy : ∀ i j, Y i j ∈ S) (hvec : ∀ i, v i ∈ S) :
    (∀ i j, B i j ∈ S) ∧ (∀ i j, C i j ∈ S) ∧
      (∀ i j, P.x i j ∈ S) ∧ (∀ i j, P.y i j ∈ S) ∧ (∀ i, P.vector i ∈ S) := by
  have hb : ∀ i j, B i j ∈ S := by
    intro i j
    rw [show B i j = B.col j i from rfl, frame_column_eq_cyclic_word P X Y v B hX hY hv j]
    exact subfield_mulVec_entries S
      (subfield_mul_entries S (subfield_pow_entries S hx _) (subfield_pow_entries S hy _)) hvec i
  have hc : ∀ i j, C i j ∈ S := Matrix.mem_subfield_of_mul_eq_one_of_mem_subfield_right e S hBC hb
  have hx' : C * (X * B) = P.x := by rw [hX, ← Matrix.mul_assoc, hCB, Matrix.one_mul]
  have hy' : C * (Y * B) = P.y := by rw [hY, ← Matrix.mul_assoc, hCB, Matrix.one_mul]
  have hv' : C *ᵥ v = P.vector := by rw [hv, Matrix.mulVec_mulVec, hCB, Matrix.one_mulVec]
  refine ⟨hb, hc, ?_, ?_, ?_⟩
  · rw [← hx']; exact subfield_mul_entries S hc (subfield_mul_entries S hx hb)
  · rw [← hy']; exact subfield_mul_entries S hc (subfield_mul_entries S hy hb)
  · rw [← hv']; exact subfield_mulVec_entries S hc hvec

end Subfield

section GeneratedField

variable {ι K L : Type*} [Fintype ι] [DecidableEq ι] [CommRing K] [Field L] [Algebra K L]

/-- A subfield containing the coefficient image and the matrix point entries
contains the whole image of its Ferrers chart homomorphism. -/
theorem chartHom_mem_subfield_of_entries_mem {w : ι → ℕ × ℕ}
    (f : CoordinateRing K w →ₐ[K] L) (S : Subfield L)
    (hK : ∀ a : K, algebraMap K L a ∈ S)
    (hx : ∀ i j, (pointOfHom f).x i j ∈ S) (hy : ∀ i j, (pointOfHom f).y i j ∈ S)
    (hv : ∀ i, (pointOfHom f).vector i ∈ S) (b : CoordinateRing K w) : f b ∈ S := by
  rw [← homOfPoint_pointOfHom f]
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [homOfPoint_mk]
  change MvPolynomial.eval₂ (algebraMap K L) (assignment (pointOfHom f)) p ∈ S
  apply MvPolynomial.eval₂_mem (fun i _ ↦ hK (p.coeff i))
  intro i
  cases i with
  | x i j => exact hx i j
  | y i j => exact hy i j
  | vector i => exact hv i

end GeneratedField

/-- A subfield of the fraction field of a polynomial ring is the whole field
if it contains all the base coefficients and all the polynomial generators. -/
theorem subfield_eq_top_of_fractionRing_mvPolynomial {σ R L : Type*}
    [CommRing R] [IsDomain R] [Field L] [Algebra (MvPolynomial σ R) L]
    [IsFractionRing (MvPolynomial σ R) L]
    (S : Subfield L)
    (hR : ∀ r : R, algebraMap (MvPolynomial σ R) L (MvPolynomial.C r) ∈ S)
    (hX : ∀ i : σ, algebraMap (MvPolynomial σ R) L (MvPolynomial.X i) ∈ S) : S = ⊤ := by
  let f := algebraMap (MvPolynomial σ R) L
  have hf (p : MvPolynomial σ R) : f p ∈ S := by
    have hEval : f = MvPolynomial.eval₂Hom (f.comp MvPolynomial.C) (fun i ↦ f (MvPolynomial.X i)) := by
      apply MvPolynomial.ringHom_ext <;> simp
    rw [hEval]
    exact MvPolynomial.eval₂_mem (fun i _ ↦ hR (p.coeff i)) hX
  apply top_unique
  intro x _
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial σ R) x
  exact S.div_mem (hf a) (hf b)

end QtSelection.Geometry.Punctual
