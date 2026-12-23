import QtSelection.Geometry.Column.SplittingAlgebra

/-!
# The successive-root basis for the splitting algebra
-/

noncomputable section

open scoped Polynomial
open Polynomial

namespace QtSelection.Geometry.Column

universe u

variable {R : Type u} [CommRing R] {n : ℕ}

/-- After adjoining the first root, divide by its monic linear factor. -/
def remainingRootsPolynomial (p : R[X]) : (AdjoinRoot p)[X] :=
  p.map (algebraMap R (AdjoinRoot p)) /ₘ (X - C (AdjoinRoot.root p))

theorem map_eq_firstRoot_mul_remaining (p : R[X]) :
    p.map (algebraMap R (AdjoinRoot p)) =
      (X - C (AdjoinRoot.root p)) * remainingRootsPolynomial p :=
  (mul_divByMonic_eq_iff_isRoot.mpr (AdjoinRoot.isRoot_root p)).symm

theorem remainingRootsPolynomial_monic {p : R[X]} (hp : p.Monic) :
    (remainingRootsPolynomial p).Monic := by
  apply (monic_X_sub_C (AdjoinRoot.root p)).of_mul_monic_left
  rw [← map_eq_firstRoot_mul_remaining]
  exact hp.map _

/-- The algebra of the remaining ordered roots after the first one has been adjoined. -/
abbrev RemainingSplittingAlgebra (n : ℕ) (p : R[X]) :=
  SplittingAlgebra n (remainingRootsPolynomial p)

/-- The ordered splitting algebra is obtained by adjoining a first root and
then splitting the monic quotient by its linear factor. -/
def splittingAlgebraSuccEquiv (n : ℕ) (p : R[X]) :
    SplittingAlgebra (n + 1) p ≃ₐ[R] RemainingSplittingAlgebra n p := by
  let D := AdjoinRoot p
  let T := RemainingSplittingAlgebra n p
  let Q := SplittingAlgebra (n + 1) p
  let g := remainingRootsPolynomial p
  let r := AdjoinRoot.root p
  let x := splittingCoordinate (n := n + 1) p
  let y := splittingCoordinate (n := n) g
  let z : Fin (n + 1) → T := Fin.cons (α := fun _ ↦ T) (algebraMap D T r) y
  have hz : p.map (algebraMap R T) = splittingProduct z := by
    have he := congrArg (Polynomial.map (algebraMap D T)) (map_eq_firstRoot_mul_remaining p)
    change ((p.map (algebraMap R D)).map (algebraMap D T)) =
      ((X - C r) * g).map (algebraMap D T) at he
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, Polynomial.map_mul, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C, map_eq_splittingProduct_coordinate] at he
    simpa only [splittingProduct_succ, z, Fin.cons_zero, Fin.cons_succ, y] using he
  let forward : Q →ₐ[R] T := splittingLift p z hz
  have hx : p.map (algebraMap R Q) = (X - C (x 0)) * splittingProduct (fun i : Fin n ↦ x i.succ) := by
    rw [map_eq_splittingProduct_coordinate, ← splittingProduct_succ x]
  have hroot : p.eval₂ (Algebra.ofId R Q) (x 0) = 0 := by
    change p.eval₂ (algebraMap R Q) (x 0) = 0
    rw [← eval_map, hx, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]
  let first : D →ₐ[R] Q := AdjoinRoot.liftAlgHom p (Algebra.ofId R Q) (x 0) hroot
  letI : Algebra D Q := first.toRingHom.toAlgebra
  letI : IsScalarTower R D Q := IsScalarTower.of_algebraMap_eq' (RingHom.ext first.commutes).symm
  have hfirst : algebraMap D Q r = x 0 := AdjoinRoot.liftAlgHom_root p _ _ _
  have htail : g.map (algebraMap D Q) = splittingProduct (fun i : Fin n ↦ x i.succ) := by
    have he := congrArg (Polynomial.map (algebraMap D Q)) (map_eq_firstRoot_mul_remaining p)
    change (p.map (algebraMap R D)).map (algebraMap D Q) =
      ((X - C r) * g).map (algebraMap D Q) at he
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, Polynomial.map_mul, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C, hfirst, hx] at he
    have hCancel := congrArg (· /ₘ (X - C (x 0))) he.symm
    simpa only [mul_divByMonic_cancel_left _ (monic_X_sub_C _)] using hCancel
  let backward : T →ₐ[D] Q := splittingLift g (fun i : Fin n ↦ x i.succ) htail
  have halg : forward.comp first = IsScalarTower.toAlgHom R D T := by
    apply AdjoinRoot.algHom_ext
    change forward (algebraMap D Q r) = algebraMap D T r
    rw [hfirst]
    exact splittingLift_coordinate p z hz 0
  let forwardD : Q →ₐ[D] T :=
    { __ := forward.toRingHom
      commutes' := fun a ↦ DFunLike.congr_fun halg a }
  refine AlgEquiv.ofAlgHom forward (backward.restrictScalars R) ?_ ?_
  · have hId : forwardD.comp backward = AlgHom.id D T := by
      apply splittingAlgHom_ext
      intro i
      change forward (backward (splittingCoordinate g i)) = splittingCoordinate g i
      rw [show backward (splittingCoordinate g i) = x i.succ from
        splittingLift_coordinate g _ htail i]
      exact splittingLift_coordinate p z hz i.succ
    exact AlgHom.ext fun a ↦ DFunLike.congr_fun hId a
  · apply splittingAlgHom_ext
    intro i
    change backward (forward (x i)) = x i
    rw [show forward (x i) = z i from splittingLift_coordinate p z hz i]
    refine Fin.cases ?_ ?_ i
    · change backward (algebraMap D T r) = x 0
      rw [backward.commutes, hfirst]
    · intro j
      exact splittingLift_coordinate g _ htail j

/-- A degree-zero monic polynomial has the empty splitting algebra. -/
def splittingAlgebraZeroEquiv : SplittingAlgebra 0 (1 : R[X]) ≃ₐ[R] R :=
  AlgEquiv.ofAlgHom (splittingLift 1 Fin.elim0 (by simp [splittingProduct])) (Algebra.ofId R _)
    (Subsingleton.elim _ _) (splittingAlgHom_ext fun i ↦ Fin.elim0 i)

private theorem remainingRootsPolynomial_natDegree {p : R[X]} (hp : p.Monic)
    [Nontrivial (AdjoinRoot p)] :
    (remainingRootsPolynomial p).natDegree = p.natDegree - 1 := by
  rw [remainingRootsPolynomial, natDegree_divByMonic _ (monic_X_sub_C _),
    hp.natDegree_map, natDegree_X_sub_C]

/-- The universal ordered splitting algebra of a monic degree `n` polynomial
is free over its coefficient ring with a basis of size `n!`. -/
theorem splittingAlgebra_hasBasis (n : ℕ) (R : Type u) [CommRing R] [Nontrivial R]
    (p : R[X]) (hp : p.Monic) (hd : p.natDegree = n) :
    Nonempty (Module.Basis (Fin n.factorial) R (SplittingAlgebra n p)) := by
  induction n generalizing R with
  | zero =>
    have he : p = 1 := hp.natDegree_eq_zero.mp hd
    subst p
    exact ⟨(Module.Basis.singleton (Fin 1) R).map
      (splittingAlgebraZeroEquiv (R := R)).symm.toLinearEquiv⟩
  | succ n ih =>
    let D := AdjoinRoot p
    let g := remainingRootsPolynomial p
    have hpos : 0 < p.degree := natDegree_pos_iff_degree_pos.mp (hd.symm ▸ Nat.succ_pos n)
    let : Nontrivial D := (AdjoinRoot.nontrivial_iff_of_monic hp).mpr hpos
    have hg : g.natDegree = n := by
      change (remainingRootsPolynomial p).natDegree = n
      rw [remainingRootsPolynomial_natDegree hp, hd, Nat.succ_sub_one]
    obtain ⟨b⟩ := ih D g (remainingRootsPolynomial_monic hp) hg
    let c : Module.Basis (Fin (n + 1)) R D := (AdjoinRoot.powerBasis' hp).basis.reindex (finCongr hd)
    let e : (Fin (n + 1) × Fin n.factorial) ≃ Fin (n + 1).factorial :=
      (Fintype.equivFin _).trans (finCongr (by simp [Nat.factorial_succ]))
    exact ⟨((c.smulTower b).reindex e).map (splittingAlgebraSuccEquiv n p).symm.toLinearEquiv⟩

end QtSelection.Geometry.Column
