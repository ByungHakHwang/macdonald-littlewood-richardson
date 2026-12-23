import QtSelection.Geometry.IdealTangent.AffineFamily
import QtSelection.Geometry.MonomialChart.Atlas.Ferrers

/-!
# Common standard charts of nested plane families

Using one monomial order, the standard monomials of the smaller quotient
are also standard for the larger quotient. The two associated Ferrers
diagrams are therefore contained in one another.
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart

open QuadraticChart (Plane PlaneVar)

variable {K : Type*} [Field K]

/-- Containment of ideals reverses containment of their standard diagrams. -/
theorem ferrersDiagram_anti {I J : Ideal (Plane (R := K))}
    [Module.Finite K (Plane (R := K) ⧸ I)] [Module.Finite K (Plane (R := K) ⧸ J)]
    (h : J ≤ I) : ferrersDiagram I ≤ ferrersDiagram J := by
  rw [← YoungDiagram.cells_subset_iff]
  intro c hc
  apply (mem_ferrersDiagram_iff J c).mpr
  have hI : IsStandard planeOrder I (exponentCoordinates.symm c) :=
    (mem_ferrersDiagram_iff I c).mp hc
  intro p hp hne
  exact hI p (h hp) hne

namespace Atlas

universe u
variable {k : Type u} [Field k] {n m : ℕ}

/-- The chart index given by the fixed standard monomial order. -/
def standardFerrersIndex (F : AffineFamily PlaneVar k n) : FerrersIndex.{u} n :=
  ⟨⟨ferrersDiagram F.ideal, (ferrersDiagram_card F.ideal).trans F.finrank_quotient⟩⟩

/-- The standard monomials give the indexed Ferrers basis of the family. -/
theorem standardFerrersIndex_hasMonomialBasis (F : AffineFamily PlaneVar k n) :
    HasMonomialBasis (ferrersWords (standardFerrersIndex F)) F.ideal :=
  hasMonomialBasis_ferrersWords (standardFerrersIndex F)
    ⟨ferrersBasis F.ideal, ferrersBasis_apply F.ideal⟩

/-- Standard chart indices of nested families have nested cell sets. -/
theorem standardFerrersIndex_nested (F : AffineFamily PlaneVar k n)
    (G : AffineFamily PlaneVar k m) (h : G.ideal ≤ F.ideal) :
    (standardFerrersIndex F).down.val.cells ⊆ (standardFerrersIndex G).down.val.cells :=
  YoungDiagram.cells_subset_iff.mpr (ferrersDiagram_anti h)

/-- At consecutive lengths, the larger standard diagram has exactly one
additional cell. -/
theorem standardFerrersIndex_nested_sdiff_singleton (F : AffineFamily PlaneVar k n)
    (G : AffineFamily PlaneVar k (n + 1)) (h : G.ideal ≤ F.ideal) :
    ∃ c : ℕ × ℕ, (standardFerrersIndex G).down.val.cells \ (standardFerrersIndex F).down.val.cells = {c} := by
  apply Finset.card_eq_one.mp
  have hF : (standardFerrersIndex F).down.val.cells.card = n :=
    (standardFerrersIndex F).down.property
  have hG : (standardFerrersIndex G).down.val.cells.card = n + 1 :=
    (standardFerrersIndex G).down.property
  rw [Finset.card_sdiff_of_subset (standardFerrersIndex_nested F G h), hF, hG]
  omega

/-- The word enumeration never repeats a diagram cell. -/
theorem ferrersWords_injective (D : FerrersIndex.{u} n) :
    Function.Injective (ferrersWords D) := by
  unfold ferrersWords
  intro i j h
  exact Equiv.injective _ (Subtype.ext (Prod.swap_injective h))

private theorem word_range_of_enumeration {ι : Type u} {D : YoungDiagram}
    (e : ι ≃ ↥D.cells) (a : ℕ × ℕ) :
    (∃ i, (e i).val.swap = a) ↔ a.swap ∈ D.cells := by
  constructor
  · rintro ⟨i, rfl⟩
    rw [Prod.swap_swap]
    exact (e i).property
  · intro ha
    let c : ↥D.cells := ⟨a.swap, ha⟩
    refine ⟨e.symm c, ?_⟩
    rw [e.apply_symm_apply]
    exact Prod.swap_swap a

/-- The word enumeration lists exactly the transposed cell coordinates. -/
theorem mem_range_ferrersWords_iff (D : FerrersIndex.{u} n) (a : ℕ × ℕ) :
    a ∈ Set.range (ferrersWords D) ↔ a.swap ∈ D.down.val.cells := by
  unfold ferrersWords
  exact word_range_of_enumeration _ a

theorem range_ferrersWords_mono {D : FerrersIndex.{u} n} {E : FerrersIndex.{u} m}
    (h : D.down.val.cells ⊆ E.down.val.cells) :
    Set.range (ferrersWords D) ⊆ Set.range (ferrersWords E) :=
  fun a ha ↦ (mem_range_ferrersWords_iff E a).mpr (h ((mem_range_ferrersWords_iff D a).mp ha))

/-- Index a compatible larger chart by the smaller chart indices plus one
extra index. The word attached to every old index is preserved. -/
theorem exists_ferrersWords_optionEquiv (D : FerrersIndex.{u} n)
    (E : FerrersIndex.{u} (n + 1)) (h : D.down.val.cells ⊆ E.down.val.cells) :
    ∃ e : Option (ULift.{u} (Fin n)) ≃ ULift.{u} (Fin (n + 1)),
      (∀ i, ferrersWords E (e (some i)) = ferrersWords D i) ∧
        ferrersWords E (e none) ∉ Set.range (ferrersWords D) := by
  classical
  have hExists (i : ULift.{u} (Fin n)) : ∃ j, ferrersWords E j = ferrersWords D i :=
    range_ferrersWords_mono h ⟨i, rfl⟩
  choose f hf using hExists
  have hfInj : Function.Injective f := by
    intro i j hij
    apply ferrersWords_injective D
    rw [← hf i, ← hf j, hij]
  have hfNotSurj : ¬ Function.Surjective f := by
    intro hs
    have hcard := Fintype.card_le_of_surjective f hs
    simp at hcard
  obtain ⟨c, hc⟩ := not_forall.mp hfNotSurj
  let g : Option (ULift.{u} (Fin n)) → ULift.{u} (Fin (n + 1))
    | none => c
    | some i => f i
  have hgInj : Function.Injective g := by
    rintro (_ | i) (_ | j) hij
    · rfl
    · exact (hc ⟨j, hij.symm⟩).elim
    · exact (hc ⟨i, hij⟩).elim
    · exact congrArg some (hfInj hij)
  have hcard : Fintype.card (Option (ULift.{u} (Fin n))) = Fintype.card (ULift.{u} (Fin (n + 1))) := by
    simp
  let e := Equiv.ofBijective g ⟨hgInj, hgInj.surjective_of_finite (Fintype.equivOfCardEq hcard)⟩
  refine ⟨e, hf, ?_⟩
  rintro ⟨j, hj⟩
  apply hc
  refine ⟨j, ferrersWords_injective E ?_⟩
  exact (hf j).trans hj

end Atlas
end QtSelection.Geometry.MonomialChart
