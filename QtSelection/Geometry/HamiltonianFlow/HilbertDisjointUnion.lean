import QtSelection.Geometry.HamiltonianFlow.DisjointUnionEtale

/-!
# Disjoint union including length zero

The locus of disjoint pairs and its union morphism extend to all lengths.
When either length is zero, the disjoint locus is the whole product and
the union is the projection to the nonempty factor.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

variable (S : Type u) [CommRing S]

/-- The relative product of two plane Hilbert schemes, allowing length zero. -/
abbrev hilbertInputPair (n m : ℕ) : Scheme.{u} :=
  pullback (hilbertToBase S n) (hilbertToBase S m)

/-- The open of disjoint pairs of plane subschemes of the specified lengths. -/
def hilbertDisjointPairOpen : (n m : ℕ) → (hilbertInputPair S n m).Opens
  | _, 0 => ⊤
  | 0, _ + 1 => ⊤
  | n + 1, m + 1 => disjointPairOpen S (Nat.succ_pos n) (Nat.succ_pos m)

/-- Disjoint union, including the empty family as a unit. -/
def hilbertDisjointUnion : (n m : ℕ) → (hilbertDisjointPairOpen S n m : Scheme) ⟶
    hilbertScheme S (n + m)
  | n, 0 => (hilbertDisjointPairOpen S n 0).ι ≫ pullback.fst _ _
  | 0, m + 1 => (hilbertDisjointPairOpen S 0 (m + 1)).ι ≫ pullback.snd _ _ ≫
      eqToHom (congrArg (hilbertScheme S) (Nat.zero_add (m + 1)).symm)
  | n + 1, m + 1 =>
      globalUnionToFerrers S (Nat.succ_pos n) (Nat.succ_pos m) (Nat.add_pos_left (Nat.succ_pos n) _)

/-- Reindexing a length commutes with the Hilbert structure map. -/
theorem hilbertToBase_cast {n m : ℕ} (h : n = m) :
    eqToHom (congrArg (hilbertScheme S) h) ≫ hilbertToBase S m = hilbertToBase S n := by
  subst m
  simp

/-- The disjoint-union map is over the common coefficient base. -/
@[reassoc]
theorem hilbertDisjointUnion_over_base (n m : ℕ) :
    hilbertDisjointUnion S n m ≫ hilbertToBase S (n + m) =
      (hilbertDisjointPairOpen S n m).ι ≫ pullback.fst _ _ ≫ hilbertToBase S n := by
  cases m with
  | zero => exact Category.assoc _ _ _
  | succ m =>
    cases n with
    | zero =>
      simp only [hilbertDisjointUnion, Category.assoc]
      rw [hilbertToBase_cast S (Nat.zero_add (m + 1)).symm, ← pullback.condition]
    | succ n => exact globalUnionToFerrers_over_base S _ _ _

/-- The all-length disjoint-union morphism is étale. -/
theorem etale_hilbertDisjointUnion [IsNoetherianRing S] (n m : ℕ) :
    Etale (hilbertDisjointUnion S n m) := by
  cases m with
  | zero =>
    change Etale ((hilbertDisjointPairOpen S n 0).ι ≫
      pullback.fst (hilbertToBase S n) (𝟙 _))
    infer_instance
  | succ m =>
    cases n with
    | zero =>
      change Etale ((hilbertDisjointPairOpen S 0 (m + 1)).ι ≫
        pullback.snd (𝟙 _) (hilbertToBase S (m + 1)) ≫
        eqToHom (congrArg (hilbertScheme S) (Nat.zero_add (m + 1)).symm))
      infer_instance
    | succ n => exact etale_globalUnionToFerrers S _ _ _

end QtSelection.Geometry.MonomialChart.Atlas
