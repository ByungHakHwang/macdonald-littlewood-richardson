import QtSelection.Geometry.Column.SplittingRootBasis
import QtSelection.Geometry.Column.SplittingMonicPairing
import QtSelection.Geometry.Column.SplittingPairingTower

/-!
# The perfect product functional on an ordered splitting algebra
-/

noncomputable section

open scoped Polynomial
open Polynomial

namespace QtSelection.Geometry.Column

universe u

/-- The bounded root monomials form a basis. Its top coordinate is the
composition of the top-coefficient functionals of the monic root extensions. -/
theorem splittingAlgebra_hasPerfectMonomialBasis (n : ℕ) (R : Type u) [CommRing R] [Nontrivial R]
    (p : R[X]) (hp : p.Monic) (hd : p.natDegree = n) :
    ∃ b : Module.Basis (SplittingBasisIndex n) R (SplittingAlgebra n p),
      (∀ j, b j = ∏ i : Fin n, (splittingCoordinate p i) ^ splittingBasisExponent j i) ∧
      Function.Bijective (splittingProductPairing (b.coord (splittingBasisTopIndex n))) := by
  induction n generalizing R with
  | zero =>
    have he : p = 1 := hp.natDegree_eq_zero.mp hd
    subst p
    let e := splittingAlgebraZeroEquiv (R := R)
    let b : Module.Basis (SplittingBasisIndex 0) R (SplittingAlgebra 0 (1 : R[X])) :=
      (Module.Basis.singleton Unit R).map e.symm.toLinearEquiv
    refine ⟨b, ?_, ?_⟩
    · intro j
      change Unit at j
      have hj : b j = e.symm ((Module.Basis.singleton Unit R) j) := rfl
      rw [hj, Module.Basis.singleton_apply, map_one]
      simp
    · have hb : b.coord (splittingBasisTopIndex 0) =
          (LinearMap.id : R →ₗ[R] R).comp e.toLinearEquiv.toLinearMap := by
        apply LinearMap.ext
        intro x
        change (Module.Basis.singleton Unit R).repr (e x) () = e x
        exact Module.Basis.singleton_repr Unit R _ _
      rw [hb]
      exact splittingProductPairing_bijective_comp_algEquiv e _ (splittingProductPairing_id_bijective R)
  | succ n ih =>
    let D := AdjoinRoot p
    let g := remainingRootsPolynomial p
    let T := RemainingSplittingAlgebra n p
    let Q := SplittingAlgebra (n + 1) p
    let e := splittingAlgebraSuccEquiv n p
    have hpos : 0 < p.natDegree := hd.symm ▸ Nat.succ_pos n
    let : Nontrivial D := (AdjoinRoot.nontrivial_iff_of_monic hp).mpr
      (natDegree_pos_iff_degree_pos.mp hpos)
    have hg : g.natDegree = n := remainingRootsPolynomial_natDegree_succ hp hd
    obtain ⟨b, hbWords, hbPerfect⟩ := ih D g (remainingRootsPolynomial_monic hp) hg
    let c : Module.Basis (Fin (n + 1)) R D :=
      (AdjoinRoot.powerBasis' hp).basis.reindex (finCongr hd)
    let v : Module.Basis (SplittingBasisIndex (n + 1)) R Q :=
      (c.smulTower b).map e.symm.toLinearEquiv
    have hc (i : Fin (n + 1)) : c i = (AdjoinRoot.root p) ^ i.val := by
      change ((AdjoinRoot.powerBasis' hp).basis.reindex (finCongr hd)) i = _
      rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
      rfl
    refine ⟨v, ?_, ?_⟩
    · intro k
      let i : Fin (n + 1) := k.1
      let j : SplittingBasisIndex n := k.2
      apply e.injective
      change e (e.symm ((c.smulTower b) (i, j))) = e (∏ r : Fin (n + 1),
        splittingCoordinate p r ^ splittingBasisExponent k r)
      rw [AlgEquiv.apply_symm_apply, Module.Basis.smulTower_apply, hc, hbWords]
      change (AdjoinRoot.root p ^ i.val : D) •
        (∏ r : Fin n, splittingCoordinate g r ^ splittingBasisExponent j r : T) = _
      calc
        _ = algebraMap D T (AdjoinRoot.root p ^ i.val) *
            ∏ r : Fin n, splittingCoordinate g r ^ splittingBasisExponent j r :=
          Algebra.smul_def _ _
        _ = _ := by
          rw [map_pow, Fin.prod_univ_succ, map_mul, map_pow, map_prod]
          simp only [i, j, e, map_pow, splittingBasisExponent, Fin.cons_zero, Fin.cons_succ,
            splittingAlgebraSuccEquiv_coordinate_zero, splittingAlgebraSuccEquiv_coordinate_succ]
          rfl
    · let τ := c.coord (Fin.last n)
      let σ := b.coord (splittingBasisTopIndex n)
      have hv : v.coord (splittingBasisTopIndex (n + 1)) =
          (τ.comp (σ.restrictScalars R)).comp e.toLinearEquiv.toLinearMap := by
        apply LinearMap.ext
        intro x
        change (c.smulTower b).repr (e x) (Fin.last n, splittingBasisTopIndex n) =
          c.repr (b.repr (e x) (splittingBasisTopIndex n)) (Fin.last n)
        exact Module.Basis.smulTower_repr_mk _ _ _ _ _
      rw [hv]
      apply splittingProductPairing_bijective_comp_algEquiv e
      apply splittingProductPairing_bijective_comp τ σ
      · change Function.Bijective (splittingProductPairing (c.coord (Fin.last n)))
        rw [← adjoinRootTopCoefficient_eq_reindex_coord hp hpos hd]
        exact adjoinRootTopCoefficient_pairing_bijective hp hpos
      · exact hbPerfect

end QtSelection.Geometry.Column
