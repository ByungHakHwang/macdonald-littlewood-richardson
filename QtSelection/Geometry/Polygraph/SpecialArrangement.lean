import QtSelection.Geometry.Polygraph.Arrangements
import QtSelection.Geometry.Polygraph.PartialElimination
import Mathlib.RingTheory.AdjoinRoot

/-!
# Special polygraph arrangements and partial elimination

We present the special arrangement of Haiman's Definition 4.9.1 over the
polygraph with the distinguished additional label deleted. The remaining
coordinate of that label is represented by the one polynomial variable.
The partial elimination ideal inclusion is Haiman's Lemma 4.9.3.
-/

noncomputable section


namespace QtSelection.Geometry.Polygraph

variable (R : Type*) [CommRing R] (ι κ : Type*) [DecidableEq ι]

local notation "B" => OrderedRing R ι
local notation "A" => CoordinateRing R ι κ

/-- Erasing a smaller set of horizontal coordinates before a larger one has
no effect on the resulting restriction. -/
theorem eraseHorizontal_comp_of_subset {S T : Finset ι} (hST : S ⊆ T) :
    (eraseHorizontal R ι T).comp (eraseHorizontal R ι S) = eraseHorizontal R ι T := by
  apply MvPolynomial.algHom_ext
  rintro ⟨i, b⟩
  cases b with
  | false =>
    simp only [AlgHom.comp_apply, eraseHorizontal_horizontal]
    by_cases hS : i ∈ S
    · simp [hS, hST hS]
    · simp [hS]
  | true => simp

/-- A component of the special arrangement consists of a ground assignment
and a new label taking a value outside the image of the specified old labels. -/
def SpecialArrangementSection (original : Finset ι) (added : Finset κ) :=
  {p : (κ → ι) × ι // p.2 ∈ original ∧ p.2 ∉ added.image p.1}

/-- Coefficients restrict to an old assignment section with one horizontal
coordinate set to zero. The new vertical coordinate restricts to `y_j`. -/
def specialArrangementEval (f : κ → ι) (j : ι) : Polynomial A →+* B :=
  Polynomial.eval₂RingHom ((eraseHorizontal R ι {j}).comp (restrict R ι κ f)).toRingHom
    (MvPolynomial.X (j, true))

/-- The defining ideal of the reduced union in the relative affine line. -/
def specialArrangementIdeal (original : Finset ι) (added : Finset κ) : Ideal (Polynomial A) :=
  ⨅ s : SpecialArrangementSection ι κ original added,
    RingHom.ker (specialArrangementEval R ι κ s.val.1 s.val.2)

instance specialArrangementIdeal_isTwoSided (original : Finset ι) (added : Finset κ) :
    (specialArrangementIdeal R ι κ original added).IsTwoSided :=
  ⟨fun b ha ↦ mul_comm b _ ▸ (specialArrangementIdeal R ι κ original added).mul_mem_left b ha⟩

/-- The monogenic coordinate ring of the actual special arrangement. -/
abbrev SpecialArrangementRing (original : Finset ι) (added : Finset κ) :=
  Polynomial A ⧸ specialArrangementIdeal R ι κ original added

theorem mem_specialArrangementIdeal_iff (original : Finset ι) (added : Finset κ)
    (p : Polynomial A) : p ∈ specialArrangementIdeal R ι κ original added ↔
      ∀ s : SpecialArrangementSection ι κ original added,
        specialArrangementEval R ι κ s.val.1 s.val.2 p = 0 :=
  Ideal.mem_iInf

/-- The new vertical coordinate must be one of the permitted original vertical coordinates. -/
def specialArrangementMonicRelation (original : Finset ι) : Polynomial A :=
  ∏ j ∈ original, (Polynomial.X - Polynomial.C
    (originalCoordinates R ι κ (MvPolynomial.X (j, true))))

omit [DecidableEq ι] in
theorem specialArrangementMonicRelation_monic (original : Finset ι) :
    (specialArrangementMonicRelation R ι κ original).Monic :=
  Polynomial.monic_prod_X_sub_C _ _

theorem specialArrangementMonicRelation_mem (original : Finset ι) (added : Finset κ) :
    specialArrangementMonicRelation R ι κ original ∈
      specialArrangementIdeal R ι κ original added := by
  apply (mem_specialArrangementIdeal_iff R ι κ original added _).mpr
  intro s
  rw [specialArrangementMonicRelation, map_prod]
  apply Finset.prod_eq_zero s.property.1
  rw [map_sub]
  have h := DFunLike.congr_fun (restrict_originalCoordinates R ι κ s.val.1)
    (MvPolynomial.X (s.val.2, true))
  change restrict R ι κ s.val.1 (originalCoordinates R ι κ (MvPolynomial.X (s.val.2, true))) =
    MvPolynomial.X (s.val.2, true) at h
  simp [specialArrangementEval, h]

instance specialArrangementRing_finite (original : Finset ι) (added : Finset κ) :
    Module.Finite A (SpecialArrangementRing R ι κ original added) := by
  let g := specialArrangementMonicRelation R ι κ original
  let : Module.Finite A (Polynomial A ⧸ Ideal.span {g}) :=
    (specialArrangementMonicRelation_monic R ι κ original).finite_quotient
  let J : Ideal (Polynomial A) := Ideal.span {g}
  have h : J ≤ specialArrangementIdeal R ι κ original added := by
    change Ideal.span {g} ≤ specialArrangementIdeal R ι κ original added
    rw [Ideal.span_singleton_le_iff_mem]
    exact specialArrangementMonicRelation_mem R ι κ original added
  let : J.IsTwoSided := ⟨fun b ha ↦ mul_comm b _ ▸ J.mul_mem_left b ha⟩
  exact Module.Finite.of_surjective (Ideal.Quotient.factorₐ A h).toLinearMap
    (Ideal.Quotient.factor_surjective h)

private theorem eraseHorizontal_specialArrangementEval {m : ℕ} {original : Finset ι}
    {added : Finset κ} (s : ArrangementSection ι κ m original added) {j : ι}
    (hj : j ∈ s.val.2) (p : Polynomial A) :
    eraseHorizontal R ι s.val.2 (specialArrangementEval R ι κ s.val.1 j p) =
      (p.map (arrangementSectionEval R ι κ s).toRingHom).eval (MvPolynomial.X (j, true)) := by
  rw [Polynomial.eval_map]
  change (eraseHorizontal R ι s.val.2).toRingHom (p.eval₂
    ((eraseHorizontal R ι {j}).comp (restrict R ι κ s.val.1)).toRingHom
    (MvPolynomial.X (j, true))) = _
  rw [Polynomial.hom_eval₂]
  change p.eval₂ (((eraseHorizontal R ι s.val.2).comp
    ((eraseHorizontal R ι {j}).comp (restrict R ι κ s.val.1))).toRingHom)
    (eraseHorizontal R ι s.val.2 (MvPolynomial.X (j, true))) = _
  rw [eraseHorizontal_vertical, ← AlgHom.comp_assoc,
    eraseHorizontal_comp_of_subset R ι (Finset.singleton_subset_iff.mpr hj)]
  rfl

/-- A bounded relation on the special arrangement vanishes coefficientwise
on every component with sufficiently many eligible original labels. -/
theorem coeff_mem_arrangementIdeal_of_mem_specialArrangementIdeal [IsDomain R]
    {m : ℕ} {original : Finset ι} {added : Finset κ} {p : Polynomial A}
    (hp : p ∈ specialArrangementIdeal R ι κ original added) (hd : p.natDegree < m) (d : ℕ) :
    p.coeff d ∈ arrangementIdeal R ι κ m original added := by
  classical
  apply (mem_arrangementIdeal_iff R ι κ m original added _).mpr
  intro s
  let q := p.map (arrangementSectionEval R ι κ s).toRingHom
  have hq : q = 0 := by
    by_contra hn
    let y : ι → B := fun j ↦ MvPolynomial.X (j, true)
    have hy : Function.Injective y := fun _ _ he ↦
      congrArg Prod.fst (MvPolynomial.X_injective he)
    have hroots : (s.val.2.image y).val ⊆ q.roots := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hx)
      apply (Polynomial.mem_roots hn).mpr
      let t : SpecialArrangementSection ι κ original added :=
        ⟨(s.val.1, j), s.property.1 hj, fun hr ↦ (Finset.disjoint_left.mp s.property.2.1) hj hr⟩
      have h := (mem_specialArrangementIdeal_iff R ι κ original added _).mp hp t
      change q.eval (MvPolynomial.X (j, true)) = 0
      rw [← eraseHorizontal_specialArrangementEval R ι κ s hj p]
      change eraseHorizontal R ι s.val.2 (specialArrangementEval R ι κ t.val.1 t.val.2 p) = 0
      rw [h, map_zero]
    have hcard := Polynomial.card_le_degree_of_subset_roots hroots
    rw [Finset.card_image_of_injective _ hy] at hcard
    exact (not_lt_of_ge (s.property.2.2.trans (hcard.trans Polynomial.natDegree_map_le))) hd
  have h := congrArg (fun f : Polynomial B ↦ f.coeff d) hq
  change (arrangementSectionEval R ι κ s).toRingHom (p.coeff d) = 0
  simpa only [q, Polynomial.coeff_map, Polynomial.coeff_zero] using h

/-- Haiman's Lemma 4.9.3 for arbitrary finite sets of eligible original and excluded added labels. -/
theorem specialArrangement_partialEliminationIdeal_le [IsDomain R]
    (m : ℕ) (original : Finset ι) (added : Finset κ) :
    partialEliminationIdeal (specialArrangementIdeal R ι κ original added) m ≤
      arrangementIdeal R ι κ m original added := by
  cases m with
  | zero => simp
  | succ d =>
    intro a ha
    obtain ⟨p, hp, hd, rfl⟩ := mem_partialEliminationIdeal_succ.mp ha
    exact coeff_mem_arrangementIdeal_of_mem_specialArrangementIdeal R ι κ hp
      (Nat.lt_succ_of_le hd) d

end QtSelection.Geometry.Polygraph
