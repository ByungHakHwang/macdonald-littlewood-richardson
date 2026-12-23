import QtSelection.Geometry.AffineFamily.Containment
import QtSelection.Geometry.AffineFamily.ContainmentIdeal
import QtSelection.Geometry.Punctual.SignMatchingVanishing

/-!
# Affine scheme equality tested on all coefficient quotients
-/

namespace QtSelection.Geometry.SignIdeal

open AffineFamily

variable {R A σ : Type*} [CommRing R] [CommRing A] [Algebra R A]
variable {n m : ℕ} (F : AffineFamily σ R n) (G : AffineFamily σ R m)
variable (H : AffineFamily σ R (n + m))

/-- The ideal of the disjoint-union graph is the sum of the two family
containment ideals. This is an equality of closed conditions on every
coefficient quotient. -/
theorem disjointUnionIdeal_le_iff (h : IsCoprime F.ideal G.ideal) (I : Ideal R) :
    F.containmentIdeal H ⊔ G.containmentIdeal H ≤ I ↔
      H.baseChange (Ideal.Quotient.mk I) =
        (F.disjointUnion G h).baseChange (Ideal.Quotient.mk I) := by
  let q := Ideal.Quotient.mk I
  rw [sup_le_iff, containmentIdeal_le_iff_containsModulo, containmentIdeal_le_iff_containsModulo,
    baseChange_disjointUnion]
  constructor
  · rintro ⟨hF, hG⟩
    exact eq_disjointUnion_of_ideal_le (F.baseChange q) (G.baseChange q) (H.baseChange q)
      (baseChange_coprime q h) hF hG
  · intro hUnion
    have hEq := congrArg AffineFamily.ideal hUnion
    rw [disjointUnion_ideal] at hEq
    exact ⟨hEq.le.trans inf_le_left, hEq.le.trans inf_le_right⟩

/-- For finite projective ordered input algebras, detecting the disjoint
union over each coefficient quotient identifies the projected sign ideal. -/
theorem projectedIdeal_eq_disjointUnionIdeal_of_finiteProjective
    [Module.Finite R A] [Module.Projective R A]
    {σ : Type*} {n m : ℕ} (F : AffineFamily σ R n) (G : AffineFamily σ R m)
    (H : AffineFamily σ R (n + m)) (h : IsCoprime F.ideal G.ideal)
    {p : A →ₗ[R] R} (hp : IsPerfect p) (K : Ideal A)
    (hMatch : ∀ I : Ideal R, K.map (Ideal.Quotient.mk (I.map (algebraMap R A))) = ⊥ ↔
      H.baseChange (Ideal.Quotient.mk I) = (F.disjointUnion G h).baseChange (Ideal.Quotient.mk I)) :
    projectedIdeal p K = F.containmentIdeal H ⊔ G.containmentIdeal H := by
  have hLe (I : Ideal R) : projectedIdeal p K ≤ I ↔
      F.containmentIdeal H ⊔ G.containmentIdeal H ≤ I := by
    calc
      _ ↔ K.map (Ideal.Quotient.mk (I.map (algebraMap R A))) = ⊥ := by
        rw [← map_projectedIdeal_quotient_eq_bot_iff_of_finiteProjective hp, Ideal.map_eq_bot_iff_le_ker,
          Ideal.mk_ker]
      _ ↔ _ := (hMatch I).trans (disjointUnionIdeal_le_iff F G H h I).symm
  exact le_antisymm ((hLe _).mpr le_rfl) ((hLe _).mp le_rfl)

end QtSelection.Geometry.SignIdeal
