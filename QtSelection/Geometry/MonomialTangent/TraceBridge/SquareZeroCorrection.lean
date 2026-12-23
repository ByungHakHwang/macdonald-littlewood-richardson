import QtSelection.Geometry.MonomialTangent.TraceBridge.CommutingObstruction
import QtSelection.Geometry.MonomialTangent.TraceBridge.MomentSplit

/-!
# Correcting commuting matrix lifts across square-zero extensions

A solution to the linearized commutator equation over the quotient
corrects the obstruction over the original ring. Lifting solutions for
matrix units and weighting by the entries of the obstruction keeps
every term of the correction in the square-zero kernel.
-/

namespace QtSelection.Geometry.TraceBridge

open scoped Matrix

variable {A B ι : Type*} [CommRing A] [CommRing B] [Fintype ι] [DecidableEq ι]

local notation "M" => Matrix ι ι A

private theorem surjective_matrix_map (f : A →+* B) (hf : Function.Surjective f) :
    Function.Surjective (f.mapMatrix : M → Matrix ι ι B) := by
  intro W
  choose V hV using fun i j ↦ hf (W i j)
  exact ⟨V, Matrix.ext hV⟩

omit [DecidableEq ι] in
private theorem map_weighted_matrix_sum_eq_zero (f : A →+* B)
    (C : M) (hC : C.map f = 0) (P : ι → ι → M) :
    (∑ i, ∑ j, C i j • P i j).map f = 0 := by
  ext a b
  have h (i j : ι) : f (C i j) = 0 := congrFun (congrFun hC i) j
  simp only [Matrix.map_apply, Matrix.zero_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, map_sum, map_mul, h, zero_mul, Finset.sum_const_zero]

/-- If the linearized commutator over the target fills the kernel of the
word trace tests, the two commuting reductions can be lifted to a
commuting pair over the square-zero extension. -/
theorem exists_commuting_lifts_of_range_eq
    (f : A →+* B) (hSurj : Function.Surjective f)
    (hSq : ∀ a b : A, f a = 0 → f b = 0 → a * b = 0)
    (hUnit : ∀ b : ℕ, IsUnit (b + 1 : A))
    (X Y : M) (hXY : Commute (X.map f) (Y.map f))
    (E : ι → ℕ × ℕ) (v : ι → A)
    (hBasis : ∀ i, ((X.map f) ^ (E i).1 * (Y.map f) ^ (E i).2) *ᵥ (f ∘ v) = Pi.single i 1)
    (hRange : LinearMap.range (commutatorLinearization (X.map f) (Y.map f)) =
      LinearMap.ker (wordTraceTest (X.map f) (Y.map f) E)) :
    ∃ X' Y' : M, X'.map f = X.map f ∧ Y'.map f = Y.map f ∧ Commute X' Y' := by
  let T : M →ₗ[A] M := LinearMap.id - (traceTestSection v).comp (wordTraceTest X Y E)
  let T' : Matrix ι ι B →ₗ[B] Matrix ι ι B :=
    LinearMap.id - (traceTestSection (f ∘ v)).comp (wordTraceTest (X.map f) (Y.map f) E)
  have hT (D : M) : (T D).map f = T' (D.map f) := by
    change f.mapMatrix (D - traceTestSection v (wordTraceTest X Y E D)) =
      D.map f - traceTestSection (f ∘ v) (wordTraceTest (X.map f) (Y.map f) E (D.map f))
    rw [map_sub]
    change D.map f - (traceTestSection v (wordTraceTest X Y E D)).map f = _
    rw [map_traceTestSection]
    have hTest : f ∘ wordTraceTest X Y E D = wordTraceTest (X.map f) (Y.map f) E (D.map f) :=
      funext fun i ↦ map_wordTraceTest f X Y D E i
    rw [hTest]
  let U (i j : ι) : M := Matrix.single i j 1
  have hIn (i j : ι) : T' ((U i j).map f) ∈
      LinearMap.range (commutatorLinearization (X.map f) (Y.map f)) := by
    rw [hRange]
    apply LinearMap.mem_ker.mpr
    simp only [T', LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub]
    rw [← LinearMap.comp_apply, wordTraceTest_comp_traceTestSection _ _ E _ hBasis,
      LinearMap.id_apply, sub_self]
  choose q hq using hIn
  let red := Prod.map (f.mapMatrix : M → Matrix ι ι B) (f.mapMatrix : M → Matrix ι ι B)
  have hRed : Function.Surjective red :=
    (surjective_matrix_map f hSurj).prodMap (surjective_matrix_map f hSurj)
  choose P hP using fun i j ↦ hRed (q i j)
  let C := X * Y - Y * X
  have hC : C.map f = 0 := by
    change f.mapMatrix (X * Y - Y * X) = 0
    simp only [map_sub, map_mul]
    exact sub_eq_zero.mpr hXY.eq
  have hCoeff (i j : ι) : f (C i j) = 0 := congrFun (congrFun hC i) j
  let p : M × M := ∑ i, ∑ j, C i j • P i j
  have hp₁ : p.1.map f = 0 := by
    change ((LinearMap.fst A M M) p).map f = 0
    simp only [p, map_sum, map_smul, LinearMap.fst_apply]
    exact map_weighted_matrix_sum_eq_zero f C hC _
  have hp₂ : p.2.map f = 0 := by
    change ((LinearMap.snd A M M) p).map f = 0
    simp only [p, map_sum, map_smul, LinearMap.snd_apply]
    exact map_weighted_matrix_sum_eq_zero f C hC _
  have hTerm (i j : ι) : C i j • commutatorLinearization X Y (P i j) =
      C i j • T (U i j) := by
    have hDiff : (commutatorLinearization X Y (P i j) - T (U i j)).map f = 0 := by
      change f.mapMatrix (commutatorLinearization X Y (P i j) - T (U i j)) = 0
      rw [map_sub]
      change (commutatorLinearization X Y (P i j)).map f - (T (U i j)).map f = 0
      rw [map_commutatorLinearization, hT]
      change commutatorLinearization (X.map f) (Y.map f) (red (P i j)) -
        T' ((U i j).map f) = 0
      rw [hP, hq, sub_self]
    rw [← sub_eq_zero, ← smul_sub]
    ext a b
    exact hSq _ _ (hCoeff i j) (congrFun (congrFun hDiff a) b)
  have hTrace : wordTraceTest X Y E C = 0 := by
    funext i
    exact trace_word_mul_commutator_eq_zero f hSq hXY (E i).1 (E i).2 (hUnit (E i).2)
  have hp : commutatorLinearization X Y p = C := calc
    commutatorLinearization X Y p =
        ∑ i, ∑ j, C i j • commutatorLinearization X Y (P i j) := by
      simp only [p, map_sum, map_smul]
    _ = ∑ i, ∑ j, C i j • T (U i j) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hTerm i j
    _ = T C := by
      simp_rw [← map_smul, ← map_sum]
      congr 1
      simpa only [U, Matrix.smul_single, smul_eq_mul, mul_one] using
        (Matrix.matrix_eq_sum_single C).symm
    _ = C := by simp [T, hTrace]
  refine ⟨X - p.1, Y - p.2, ?_, ?_, ?_⟩
  · change f.mapMatrix (X - p.1) = _
    rw [map_sub, show f.mapMatrix p.1 = 0 from hp₁, sub_zero]
    rfl
  · change f.mapMatrix (Y - p.2) = _
    rw [map_sub, show f.mapMatrix p.2 = 0 from hp₂, sub_zero]
    rfl
  · apply sub_eq_zero.mp
    calc
      (X - p.1) * (Y - p.2) - (Y - p.2) * (X - p.1) =
          C - commutatorLinearization X Y p + (p.1 * p.2 - p.2 * p.1) := by
        simp only [C, commutatorLinearization_apply]
        noncomm_ring
      _ = 0 := by
        rw [hp, sub_self, matrix_mul_eq_zero_of_squareZero f hSq hp₁ hp₂,
          matrix_mul_eq_zero_of_squareZero f hSq hp₂ hp₁, sub_self, add_zero]

end QtSelection.Geometry.TraceBridge
