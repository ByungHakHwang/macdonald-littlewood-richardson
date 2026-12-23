import QtSelection.Geometry.Replication.Map
import Mathlib.RingTheory.Flat.Basic

/-!
# The finite free horizontal power map

The horizontal exponent of a monomial is expressed uniquely as a quotient
times N plus its residue. This gives a basis of powers of the horizontal
variable on the target plane, with scalars acting by the horizontal power map.
-/

noncomputable section

namespace QtSelection.Geometry.Replication

open MvPolynomial MonomialTangent

variable (k : Type*) [CommRing k]

/-- A copy of the target polynomial ring with a distinct source scalar action. -/
def HorizontalTarget (k : Type*) [CommRing k] := Plane k

instance : CommRing (HorizontalTarget k) :=
  inferInstanceAs (CommRing (Plane k))

namespace HorizontalTarget

variable {k}

def up (p : Plane k) : HorizontalTarget k := p

def down (p : HorizontalTarget k) : Plane k := p

@[ext] theorem ext {p q : HorizontalTarget k} (h : p.down = q.down) : p = q := h

variable (k) in
/-- Removing the target type synonym leaves the polynomial ring unchanged. -/
def ringEquiv : HorizontalTarget k ≃+* Plane k where
  toFun := down
  invFun := up
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

end HorizontalTarget

/-- The exponent obtained from a source exponent and a horizontal residue. -/
def residueExponent {N : ℕ} (r : Fin N) (e : Exponent) : Exponent :=
  cellExponent (e 1, N * e 0 + (r : ℕ))

theorem residueExponent_eq_iff {N : ℕ} {r s : Fin N} {e f : Exponent} :
    residueExponent r e = residueExponent s f ↔ r = s ∧ e = f := by
  constructor
  · intro h
    have hx := congrArg (fun d : Exponent => d 0) h
    have hy := congrArg (fun d : Exponent => d 1) h
    simp only [residueExponent, cellExponent_zero] at hx
    simp only [residueExponent, cellExponent_one] at hy
    have hmod (n : ℕ) (i : Fin N) : (N * n + (i : ℕ)) % N = i := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
    have hr : r = s := by
      apply Fin.ext
      have hrem := congrArg (fun n : ℕ => n % N) hx
      rw [hmod, hmod] at hrem
      exact hrem
    refine ⟨hr, ?_⟩
    subst s
    have h0 : e 0 = f 0 :=
      Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt r.isLt) (Nat.add_right_cancel hx)
    ext i
    fin_cases i
    · exact h0
    · exact hy
  · rintro ⟨rfl, rfl⟩
    rfl

theorem residueExponent_surjective {N : ℕ} (hN : 0 < N) (e : Exponent) :
    ∃ (r : Fin N) (f : Exponent), residueExponent r f = e := by
  refine ⟨⟨e 0 % N, Nat.mod_lt _ hN⟩, cellExponent (e 1, e 0 / N), ?_⟩
  rw [residueExponent, cellExponent_one, cellExponent_zero,
    Nat.add_comm, Nat.mod_add_div, cellExponent_roundTrip]

theorem horizontalMap_mul_X_pow_monomial {N : ℕ} (r : Fin N) (e : Exponent) (b : k) :
    horizontalMap k N (monomial e b) * (X (0 : Fin 2) : Plane k) ^ (r : ℕ) =
      monomial (residueExponent r e) b := by
  have he : cellExponent (e 1, N * e 0) + Finsupp.single (0 : Fin 2) (r : ℕ) =
      residueExponent r e := by
    ext i
    fin_cases i <;> simp [residueExponent, Finsupp.add_apply]
  rw [horizontalMap_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one, he]

private theorem horizontalMap_mul_X_pow_mapDomain {N : ℕ} (r : Fin N) (p : Plane k) :
    horizontalMap k N p * (X (0 : Fin 2) : Plane k) ^ (r : ℕ) =
      AddMonoidAlgebra.mapDomain (residueExponent r) p := by
  induction p using MvPolynomial.induction_on' with
  | monomial e b =>
    rw [horizontalMap_mul_X_pow_monomial]
    exact AddMonoidAlgebra.mapDomain_single.symm
  | add p q hp hq =>
    rw [map_add, add_mul, hp, hq, AddMonoidAlgebra.mapDomain_add]

theorem coeff_horizontalMap_mul_X_pow {N : ℕ} (r s : Fin N) (e : Exponent) (p : Plane k) :
    (horizontalMap k N p * (X (0 : Fin 2) : Plane k) ^ (s : ℕ)).coeff (residueExponent r e) =
      if s = r then p.coeff e else 0 := by
  rw [horizontalMap_mul_X_pow_mapDomain]
  change Finsupp.mapDomain (residueExponent s) (AddMonoidAlgebra.coeff p) (residueExponent r e) = _
  by_cases h : s = r
  · subst s
    rw [ite_eq_left rfl, Finsupp.mapDomain_apply_of_injective
      (fun _ _ h => (residueExponent_eq_iff.mp h).2)]
  · rw [ite_eq_right h]
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨f, hf⟩
    exact h (residueExponent_eq_iff.mp hf).1

/-- The source acts on the target by the horizontal power map. -/
@[instance_reducible] def horizontalScalarAlgebra (N : ℕ) : Algebra (Plane k) (HorizontalTarget k) :=
  ((HorizontalTarget.ringEquiv k : HorizontalTarget k ≃+* Plane k).symm.toRingHom.comp
    (horizontalMap k N).toRingHom).toAlgebra

theorem horizontalScalarAlgebra_algebraMap_down (N : ℕ) (p : Plane k) :
    letI := horizontalScalarAlgebra k N
    (algebraMap (Plane k) (HorizontalTarget k) p).down = horizontalMap k N p :=
  rfl

theorem horizontalScalarAlgebra_smul_down (N : ℕ) (p : Plane k) (b : HorizontalTarget k) :
    letI := horizontalScalarAlgebra k N
    (p • b).down = horizontalMap k N p * b.down := by
  let _ := horizontalScalarAlgebra k N
  change (p • b).down = _
  rw [Algebra.smul_def]
  rfl

/-- The combination of the horizontal residue vectors with coefficients in the source plane. -/
def horizontalCombination (N : ℕ) :
    letI := horizontalScalarAlgebra k N
    (Fin N → Plane k) →ₗ[Plane k] HorizontalTarget k :=
  letI := horizontalScalarAlgebra k N
  Fintype.linearCombination (Plane k)
    (fun r : Fin N => HorizontalTarget.up ((X (0 : Fin 2) : Plane k) ^ (r : ℕ)))

theorem horizontalCombination_down (N : ℕ) (f : Fin N → Plane k) :
    (horizontalCombination k N f).down =
      ∑ r : Fin N, horizontalMap k N (f r) * X (0 : Fin 2) ^ (r : ℕ) := by
  let _ := horizontalScalarAlgebra k N
  rw [horizontalCombination, Fintype.linearCombination_apply]
  change (HorizontalTarget.ringEquiv k : HorizontalTarget k ≃+* Plane k)
    (∑ r : Fin N, f r • HorizontalTarget.up ((X (0 : Fin 2) : Plane k) ^ (r : ℕ))) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro r _
  exact horizontalScalarAlgebra_smul_down k N (f r) _

theorem horizontalCombination_coeff {N : ℕ} (f : Fin N → Plane k) (r : Fin N)
    (e : Exponent) :
    (horizontalCombination k N f).down.coeff (residueExponent r e) = (f r).coeff e := by
  rw [horizontalCombination_down]
  simp [coeff_horizontalMap_mul_X_pow]

theorem horizontalCombination_injective (N : ℕ) :
    Function.Injective (horizontalCombination k N) := by
  intro f g hfg
  funext r
  ext e
  have h := congrArg (fun p : HorizontalTarget k => p.down.coeff (residueExponent r e)) hfg
  simpa only [horizontalCombination_coeff] using h

theorem horizontalCombination_surjective {N : ℕ} (hN : 0 < N) :
    Function.Surjective (horizontalCombination k N) := by
  let _ := horizontalScalarAlgebra k N
  have hmon (e : Exponent) (b : k) :
      HorizontalTarget.up (monomial e b) ∈ LinearMap.range (horizontalCombination k N) := by
    obtain ⟨r, f, rfl⟩ := residueExponent_surjective hN e
    refine ⟨Pi.single r (monomial f b), ?_⟩
    apply HorizontalTarget.ext
    rw [horizontalCombination_down]
    simp only [Pi.single_apply, apply_ite (horizontalMap k N), map_zero, ite_mul, zero_mul]
    simpa only [Finset.sum_ite_eq', Finset.mem_univ, ite_eq_left, true_and,
      HorizontalTarget.up, HorizontalTarget.down] using
      horizontalMap_mul_X_pow_monomial k r f b
  intro p
  change p ∈ LinearMap.range (horizontalCombination k N)
  let q := p.down
  change (HorizontalTarget.ringEquiv k).symm q ∈ _
  rw [q.as_sum, map_sum]
  apply Submodule.sum_mem
  intro e _
  exact hmon e (q.coeff e)

/-- The source-plane module equivalence supplied by horizontal residues. -/
def horizontalEquiv {N : ℕ} (hN : 0 < N) :
    letI := horizontalScalarAlgebra k N
    (Fin N → Plane k) ≃ₗ[Plane k] HorizontalTarget k :=
  letI := horizontalScalarAlgebra k N
  LinearEquiv.ofBijective (horizontalCombination k N)
    ⟨horizontalCombination_injective k N, horizontalCombination_surjective k hN⟩

/-- The horizontal power map has free basis indexed by its residues. -/
def horizontalBasis {N : ℕ} (hN : 0 < N) :
    letI := horizontalScalarAlgebra k N
    Module.Basis (Fin N) (Plane k) (HorizontalTarget k) :=
  letI := horizontalScalarAlgebra k N
  Module.Basis.ofEquivFun (horizontalEquiv k hN).symm

end QtSelection.Geometry.Replication
