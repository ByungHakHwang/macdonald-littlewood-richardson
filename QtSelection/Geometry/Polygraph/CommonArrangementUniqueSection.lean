import QtSelection.Geometry.Polygraph.ArrangementPointScheme
import QtSelection.Geometry.Polygraph.SpecialArrangementUniqueSectionOpen

/-!
# Common coordinate cuts on the unique-assignment open

On one assignment component, the two horizontal arrangements have the
same monomial basis. Their scheme-theoretic intersection is the common
coordinate-cut arrangement.
-/

noncomputable section


namespace QtSelection.Geometry.Polygraph

variable (R : Type*) [CommRing R] (ι κ : Type*) [DecidableEq ι]

local notation "V" => VerticalRing R ι
local notation "A" => CoordinateRing R ι κ
local notation "A₀" => CoordinateRing R ι Empty

local instance uniqueGroundAssignment : Unique (Empty → ι) :=
  ⟨⟨fun e ↦ e.elim⟩, fun _ ↦ funext fun e ↦ e.elim⟩

private def copySection (f : κ → ι) : A →ₐ[R] A₀ :=
  (originalCoordinates R ι Empty).comp (restrict R ι κ f)

private def liftSection : A₀ →ₐ[R] A :=
  (originalCoordinates R ι κ).comp (restrict R ι Empty default)

omit [DecidableEq ι] in
private theorem restrict_liftSection (f : κ → ι) (u : A₀) :
    restrict R ι κ f (liftSection R ι κ u) = restrict R ι Empty default u :=
  DFunLike.congr_fun (restrict_originalCoordinates R ι κ f) _

omit [DecidableEq ι] in
private theorem restrict_copySection (f : κ → ι) (a : A) :
    restrict R ι Empty default (copySection R ι κ f a) = restrict R ι κ f a :=
  DFunLike.congr_fun (restrict_originalCoordinates R ι Empty default) _

private theorem copySection_mem_sup (f : κ → ι)
    {m₁ m₂ : ℕ} {o₁ o₂ : Finset ι} {a₁ a₂ : Finset κ} {a : A}
    (ha : a ∈ commonArrangementIdeal m₁ m₂ o₁ o₂ a₁ a₂ R) :
    copySection R ι κ f a ∈ arrangementIdeal R ι Empty m₁ (o₁ \ a₁.image f) ∅ ⊔
      arrangementIdeal R ι Empty m₂ (o₂ \ a₂.image f) ∅ := by
  let v := copySection R ι κ f a
  let C := uniqueSectionCoordinateAxesEquiv R ι Empty
  let b := uniqueSectionHorizontalBasis R ι Empty
  let P := arrangementIdeal R ι Empty m₁ (o₁ \ a₁.image f) ∅
  let Q := arrangementIdeal R ι Empty m₂ (o₂ \ a₂.image f) ∅
  change v ∈ (P ⊔ Q : Ideal A₀).restrictScalars V
  rw [Submodule.restrictScalars_sup, arrangementIdeal_empty_added_common_basis,
    arrangementIdeal_empty_added_common_basis, ← Submodule.span_union, ← Set.image_union,
    Module.Basis.mem_span_image]
  intro e he
  have hne : (C v).coeff e ≠ 0 := Finsupp.mem_support_iff.mp he
  change ((o₁ \ a₁.image f) \ e.support).card < m₁ ∨
    ((o₂ \ a₂.image f) \ e.support).card < m₂
  by_contra! h
  let T₁ := (o₁ \ a₁.image f) \ e.support
  let T₂ := (o₂ \ a₂.image f) \ e.support
  have hadm (o : Finset ι) (added : Finset κ) :
      (o \ added.image f) \ e.support ⊆ o ∧ Disjoint ((o \ added.image f) \ e.support) (added.image f) := by
    exact ⟨Finset.sdiff_subset.trans Finset.sdiff_subset,
      Finset.disjoint_left.mpr fun i hi hj ↦ (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).2 hj⟩
  let s₁ : ArrangementSection ι κ m₁ o₁ a₁ := ⟨(f, T₁), (hadm o₁ a₁).1, (hadm o₁ a₁).2, h.1⟩
  let s₂ : ArrangementSection ι κ m₂ o₂ a₂ := ⟨(f, T₂), (hadm o₂ a₂).1, (hadm o₂ a₂).2, h.2⟩
  let s : CommonArrangementSection m₁ m₂ o₁ o₂ a₁ a₂ := ⟨(s₁, s₂), rfl⟩
  have hz : eraseHorizontal R ι (T₁ ∪ T₂) (restrict R ι κ f a) = 0 := Ideal.mem_iInf.mp ha s
  have heval := congrArg (orderedCoordinateAxesEquiv R ι) hz
  rw [map_zero, orderedCoordinateAxesEquiv_eraseHorizontal, ← restrict_copySection R ι κ f a] at heval
  change eraseHorizontalPolynomial R ι (T₁ ∪ T₂) (C v) = 0 at heval
  have he0 := congrArg (fun p : MvPolynomial ι V ↦ p.coeff e) heval
  have hdisj : Disjoint (T₁ ∪ T₂) e.support := by
    apply Finset.disjoint_left.mpr
    intro i hi his
    rcases Finset.mem_union.mp hi with h₁ | h₂
    · exact (Finset.mem_sdiff.mp h₁).2 his
    · exact (Finset.mem_sdiff.mp h₂).2 his
  simp only [eraseHorizontalPolynomial_coeff, ite_eq_left hdisj, AddMonoidAlgebra.coeff_zero] at he0
  exact hne he0

private theorem mul_liftSection_mem_arrangement {f : κ → ι} {z : A}
    (hz : ∀ g : κ → ι, g ≠ f → restrict R ι κ g z = 0)
    {m : ℕ} {original : Finset ι} {added : Finset κ} {u : A₀}
    (hu : u ∈ arrangementIdeal R ι Empty m (original \ added.image f) ∅) :
    z * liftSection R ι κ u ∈ arrangementIdeal R ι κ m original added := by
  apply (mem_arrangementIdeal_iff R ι κ m original added _).mpr
  intro s
  change eraseHorizontal R ι s.val.2 (restrict R ι κ s.val.1 (z * liftSection R ι κ u)) = 0
  rw [map_mul, map_mul, restrict_liftSection]
  by_cases h : s.val.1 = f
  · have hsubset : s.val.2 ⊆ original \ added.image f := fun j hj ↦
      Finset.mem_sdiff.mpr ⟨s.property.1 hj, fun h' ↦
        (Finset.disjoint_left.mp s.property.2.1) hj (h.symm ▸ h')⟩
    let t : ArrangementSection ι Empty m (original \ added.image f) ∅ :=
      ⟨(default, s.val.2), hsubset, by simp, s.property.2.2⟩
    have hzero := (mem_arrangementIdeal_iff R ι Empty m (original \ added.image f) ∅ _).mp hu t
    change eraseHorizontal R ι s.val.2 (restrict R ι Empty default u) = 0 at hzero
    rw [hzero, mul_zero]
  · rw [hz s.val.1 h, map_zero, zero_mul]

/-- Multiplication by a supported function lifts the common cut to the sum of the arrangement ideals. -/
theorem mul_mem_arrangementIdeal_sup_of_supported {f : κ → ι} {z : A}
    (hz : ∀ g : κ → ι, g ≠ f → restrict R ι κ g z = 0)
    {m₁ m₂ : ℕ} {o₁ o₂ : Finset ι} {a₁ a₂ : Finset κ} {a : A}
    (ha : a ∈ commonArrangementIdeal m₁ m₂ o₁ o₂ a₁ a₂ R) :
    z * a ∈ arrangementIdeal R ι κ m₁ o₁ a₁ ⊔ arrangementIdeal R ι κ m₂ o₂ a₂ := by
  have h := copySection_mem_sup R ι κ f ha
  obtain ⟨u₁, hu₁, u₂, hu₂, hu⟩ := Submodule.mem_sup.mp h
  have heq : z * a = z * liftSection R ι κ (copySection R ι κ f a) := by
    apply toSections_injective R ι κ
    funext g
    change restrict R ι κ g (z * a) = restrict R ι κ g (z * liftSection R ι κ (copySection R ι κ f a))
    rw [map_mul, map_mul, restrict_liftSection, restrict_copySection]
    by_cases hg : g = f
    · rw [hg]
    · rw [hz g hg, zero_mul, zero_mul]
  rw [heq, ← hu, map_add, mul_add]
  exact Submodule.mem_sup.mpr
    ⟨_, mul_liftSection_mem_arrangement R ι κ hz hu₁, _, mul_liftSection_mem_arrangement R ι κ hz hu₂, rfl⟩

end QtSelection.Geometry.Polygraph
