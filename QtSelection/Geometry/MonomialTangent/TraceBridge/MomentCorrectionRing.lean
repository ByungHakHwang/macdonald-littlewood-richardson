import QtSelection.Algebra.MatrixResidualImage
import QtSelection.Geometry.MonomialTangent.TraceBridge.MomentCorrection
import QtSelection.Geometry.MonomialTangent.TraceBridge.MomentSplit

/-!
# Solving cyclic commutator equations over a commutative ring

The image of the linearized commutator equals the simultaneous kernel of
the word trace tests. The rank-one section makes this kernel a finite
direct summand, so the field calculation at each maximal residue ring
gives the result over the original coefficient ring.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.Geometry.TraceBridge

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

local notation "M" => Matrix ι ι R

omit [Fintype ι] [DecidableEq ι] in
private theorem matrixMap_surjective {S : Type*} [CommRing S] {f : R →+* S}
    (hf : Function.Surjective f) :
    Function.Surjective (fun C : M ↦ C.map f) := by
  intro C
  choose c hc using (fun i j : ι ↦ hf (C i j))
  exact ⟨Matrix.of c, Matrix.ext fun i j ↦ hc i j⟩

/-- For a commuting pair with a cyclic word basis, the matrix correction
equations are solved exactly by the word trace tests. -/
theorem range_commutatorLinearization_eq_ker_wordTraceTest (X Y : M) (hXY : Commute X Y)
    (E : ι → ℕ × ℕ) (v : ι → R)
    (hBasis : ∀ i, (X ^ (E i).1 * Y ^ (E i).2) *ᵥ v = Pi.single i 1) :
    LinearMap.range (commutatorLinearization X Y) = LinearMap.ker (wordTraceTest X Y E) := by
  apply range_eq_ker_of_split_matrixTest_of_residualLift _ _ (traceTestSection v)
    (wordTraceTest_comp_traceTestSection X Y E v hBasis)
    (range_commutatorLinearization_le_ker_wordTraceTest X Y hXY E)
  intro m hm C hC
  let : m.IsMaximal := hm
  let : Field (R ⧸ m) := Ideal.Quotient.field m
  let q := Ideal.Quotient.mk m
  have hqCommute : Commute (X.map q) (Y.map q) := hXY.map q.mapMatrix
  have hqBasis (i : ι) :
      ((X.map q) ^ (E i).1 * (Y.map q) ^ (E i).2) *ᵥ (q ∘ v) = Pi.single i 1 := by
    funext j
    have hword : (X ^ (E i).1 * Y ^ (E i).2).map q =
        (X.map q) ^ (E i).1 * (Y.map q) ^ (E i).2 := by
      change q.mapMatrix (X ^ (E i).1 * Y ^ (E i).2) = _
      rw [map_mul, map_pow, map_pow]
      rfl
    rw [← hword, ← q.map_mulVec, hBasis i]
    simp [Pi.single_apply, apply_ite]
  have hqTrace (i : ι) : (((X.map q) ^ (E i).1 * (Y.map q) ^ (E i).2) * C.map q).trace = 0 := by
    have hi : wordTraceTest X Y E C i = 0 := congrFun (LinearMap.mem_ker.mp hC) i
    rw [← wordTraceTest_apply, ← map_wordTraceTest q, hi, map_zero]
  obtain ⟨p, hp⟩ := SymplecticReduction.exists_momentCorrection_of_wordTraceZero
    (X.map q) (Y.map q) (C.map q) hqCommute (q ∘ v) E hqBasis hqTrace
  obtain ⟨a, ha⟩ := matrixMap_surjective (f := q) Ideal.Quotient.mk_surjective p.1
  obtain ⟨b, hb⟩ := matrixMap_surjective (f := q) Ideal.Quotient.mk_surjective p.2
  refine ⟨(a, b), ?_⟩
  change (commutatorLinearization X Y (a, b)).map q = C.map q
  rw [map_commutatorLinearization, commutatorLinearization_eq_momentLinearization]
  simpa only [Prod.fst, Prod.snd, ha, hb, Prod.mk.eta] using hp

end QtSelection.Geometry.TraceBridge
