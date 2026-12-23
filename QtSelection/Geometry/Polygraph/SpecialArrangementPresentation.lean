import QtSelection.Geometry.Polygraph.SpecialArrangement
import QtSelection.Geometry.Polygraph.HorizontalCoordinateRadical

/-!
# The special arrangement as a cut of the enlarged polygraph

The finite monogenic presentation agrees with the union of assignment
sections in the enlarged polygraph cut by the new horizontal coordinate.
-/

noncomputable section


namespace QtSelection.Geometry.Polygraph

variable (R : Type*) [CommRing R] (ι κ : Type*) [DecidableEq ι]

local notation "B" => OrderedRing R ι
local notation "A" => CoordinateRing R ι κ
local notation "P" => AmbientRing R ι κ
local notation "P'" => AmbientRing R ι (Unit ⊕ κ)
local notation "newLabel" => Sum.inr (Sum.inl ())

/-- The assignments of the enlarged polygraph permitted in the special arrangement. -/
def specialArrangementFamily (original : Finset ι) (added : Finset κ) :
    Set ((Unit ⊕ κ) → ι) :=
  {f | f (.inl ()) ∈ original ∧ f (.inl ()) ∉ added.image (f ∘ Sum.inr)}

private def sectionAssignment {original : Finset ι} {added : Finset κ}
    (s : SpecialArrangementSection ι κ original added) : (Unit ⊕ κ) → ι :=
  Sum.elim (fun _ ↦ s.val.2) s.val.1

private theorem sectionAssignment_mem {original : Finset ι} {added : Finset κ}
    (s : SpecialArrangementSection ι κ original added) :
    sectionAssignment ι κ s ∈ specialArrangementFamily ι κ original added := s.property

/-- Include the ground coordinates among the enlarged polygraph coordinates. -/
def specialArrangementGroundVariable : ((ι × Bool) ⊕ (κ × Bool)) → ((ι × Bool) ⊕ ((Unit ⊕ κ) × Bool)) :=
  Sum.map id fun (i, b) ↦ (Sum.inr i, b)

private def ambientToSpecialPolynomial : P' →ₐ[R] Polynomial A :=
  MvPolynomial.aeval (R := R) (S₁ := Polynomial A) (σ := (ι × Bool) ⊕ ((Unit ⊕ κ) × Bool)) fun
    | .inl i => Polynomial.C (Ideal.Quotient.mk (relations R ι κ) (MvPolynomial.X (.inl i)))
    | .inr (.inl _, false) => 0
    | .inr (.inl _, true) => Polynomial.X
    | .inr (.inr i, b) => Polynomial.C
        (Ideal.Quotient.mk (relations R ι κ) (MvPolynomial.X (.inr (i, b))))

omit [DecidableEq ι] in
private theorem ambientToSpecialPolynomial_comp_rename :
    (ambientToSpecialPolynomial R ι κ).comp (MvPolynomial.rename (specialArrangementGroundVariable ι κ)) =
      (Polynomial.CAlgHom : A →ₐ[R] Polynomial A).comp (Ideal.Quotient.mkₐ R (relations R ι κ)) := by
  apply MvPolynomial.algHom_ext
  rintro (i | ⟨i, b⟩) <;>
    simp [ambientToSpecialPolynomial, specialArrangementGroundVariable]

omit [DecidableEq ι] in

private theorem ambientToSpecialPolynomial_surjective :
    Function.Surjective (ambientToSpecialPolynomial R ι κ) := by
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨u, rfl⟩ := hp
    obtain ⟨v, rfl⟩ := hq
    exact ⟨u + v, map_add _ _ _⟩
  | monomial n a =>
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨MvPolynomial.rename (specialArrangementGroundVariable ι κ) a * MvPolynomial.X (.inr (.inl (), true)) ^ n, ?_⟩
    rw [map_mul, map_pow, ← Polynomial.C_mul_X_pow_eq_monomial]
    have h := DFunLike.congr_fun (ambientToSpecialPolynomial_comp_rename R ι κ) a
    change ambientToSpecialPolynomial R ι κ (MvPolynomial.rename (specialArrangementGroundVariable ι κ) a) =
      Polynomial.C (Ideal.Quotient.mk (relations R ι κ) a) at h
    rw [h]
    simp [ambientToSpecialPolynomial]

private def specialArrangementEvalAlgHom (f : κ → ι) (j : ι) : Polynomial A →ₐ[R] B :=
  Polynomial.eval₂AlgHom ((eraseHorizontal R ι {j}).comp (restrict R ι κ f))
    (MvPolynomial.X (j, true)) (fun _ ↦ Commute.all _ _)

private theorem specialArrangementEvalAlgHom_comp_ambient (g : (Unit ⊕ κ) → ι) :
    (specialArrangementEvalAlgHom R ι κ (g ∘ Sum.inr) (g (.inl ()))).comp
      (ambientToSpecialPolynomial R ι κ) =
      horizontalSectionErase R ι (Unit ⊕ κ) g newLabel := by
  apply MvPolynomial.algHom_ext
  rintro (v | ⟨i, b⟩)
  · simp [ambientToSpecialPolynomial, specialArrangementEvalAlgHom, horizontalSectionErase,
      sectionHorizontalLabel]
  · rcases i with (⟨⟩ | i)
    · cases b <;> simp [ambientToSpecialPolynomial, specialArrangementEvalAlgHom,
        horizontalSectionErase, sectionHorizontalLabel]
    · simp [ambientToSpecialPolynomial, specialArrangementEvalAlgHom,
        horizontalSectionErase, sectionHorizontalLabel]

private def ambientToSpecialArrangement (original : Finset ι) (added : Finset κ) :
    P' →ₐ[R] SpecialArrangementRing R ι κ original added :=
  (Ideal.Quotient.mkₐ R (specialArrangementIdeal R ι κ original added)).comp
    (ambientToSpecialPolynomial R ι κ)

private theorem ambientToSpecialArrangement_surjective (original : Finset ι) (added : Finset κ) :
    Function.Surjective (ambientToSpecialArrangement R ι κ original added) :=
  Ideal.Quotient.mk_surjective.comp (ambientToSpecialPolynomial_surjective R ι κ)

private theorem ambientToSpecialArrangement_ker (original : Finset ι) (added : Finset κ) :
    horizontalCoordinateIdeal R ι (Unit ⊕ κ) (specialArrangementFamily ι κ original added) newLabel =
      RingHom.ker (ambientToSpecialArrangement R ι κ original added) := by
  rw [horizontalCoordinateIdeal_eq_iInf_sectionErase]
  apply Ideal.ext
  intro p
  change p ∈ _ ↔ Ideal.Quotient.mk (specialArrangementIdeal R ι κ original added)
    (ambientToSpecialPolynomial R ι κ p) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_specialArrangementIdeal_iff]
  constructor
  · intro hp s
    let g := sectionAssignment ι κ s
    have h := Ideal.mem_iInf.mp hp ⟨g, sectionAssignment_mem ι κ s⟩
    have hcomp := DFunLike.congr_fun (specialArrangementEvalAlgHom_comp_ambient R ι κ g) p
    change specialArrangementEval R ι κ s.val.1 s.val.2
      (ambientToSpecialPolynomial R ι κ p) = horizontalSectionErase R ι (Unit ⊕ κ) g newLabel p at hcomp
    exact hcomp.trans h
  · intro hp
    apply Ideal.mem_iInf.mpr
    intro g
    let s : SpecialArrangementSection ι κ original added :=
      ⟨(g.val ∘ Sum.inr, g.val (.inl ())), g.property⟩
    have hcomp := DFunLike.congr_fun (specialArrangementEvalAlgHom_comp_ambient R ι κ g.val) p
    change specialArrangementEval R ι κ s.val.1 s.val.2
      (ambientToSpecialPolynomial R ι κ p) =
        horizontalSectionErase R ι (Unit ⊕ κ) g.val newLabel p at hcomp
    exact hcomp.symm.trans (hp s)

/-- Cutting the permitted union by the new horizontal coordinate gives the
finite monogenic special arrangement of Haiman's Definition 4.9.1. -/
def specialArrangementPresentationEquiv (original : Finset ι) (added : Finset κ) :
    (P' ⧸ horizontalCoordinateIdeal R ι (Unit ⊕ κ)
      (specialArrangementFamily ι κ original added) newLabel) ≃ₐ[R]
      SpecialArrangementRing R ι κ original added :=
  (Ideal.quotientEquivAlgOfEq R (ambientToSpecialArrangement_ker R ι κ original added)).trans
    (Ideal.quotientKerAlgEquivOfSurjective (ambientToSpecialArrangement_surjective R ι κ original added))

private theorem specialArrangementPresentationEquiv_mk (original : Finset ι) (added : Finset κ)
    (p : P') :
    specialArrangementPresentationEquiv R ι κ original added (Ideal.Quotient.mk _ p) =
      ambientToSpecialArrangement R ι κ original added p := by
  rw [specialArrangementPresentationEquiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk]
  exact Ideal.quotientKerAlgEquivOfSurjective_mk
    (ambientToSpecialArrangement_surjective R ι κ original added) p

@[simp]
theorem specialArrangementPresentationEquiv_mk_ground (original : Finset ι) (added : Finset κ)
    (p : P) :
    specialArrangementPresentationEquiv R ι κ original added (Ideal.Quotient.mk _
      (MvPolynomial.rename (specialArrangementGroundVariable ι κ) p)) =
      Ideal.Quotient.mk (specialArrangementIdeal R ι κ original added)
        (Polynomial.C (Ideal.Quotient.mk (relations R ι κ) p)) := by
  have h := DFunLike.congr_fun (ambientToSpecialPolynomial_comp_rename R ι κ) p
  change ambientToSpecialPolynomial R ι κ
      (MvPolynomial.rename (specialArrangementGroundVariable ι κ) p) =
    Polynomial.C (Ideal.Quotient.mk (relations R ι κ) p) at h
  rw [specialArrangementPresentationEquiv_mk]
  change Ideal.Quotient.mk _ (ambientToSpecialPolynomial R ι κ _) = _
  rw [h]

@[simp]
theorem specialArrangementPresentationEquiv_mk_horizontal
    (original : Finset ι) (added : Finset κ) :
    specialArrangementPresentationEquiv R ι κ original added
      (Ideal.Quotient.mk _ (MvPolynomial.X (.inr (.inl (), false)))) = 0 := by
  rw [specialArrangementPresentationEquiv_mk]
  simp [ambientToSpecialArrangement, ambientToSpecialPolynomial]

@[simp]
theorem specialArrangementPresentationEquiv_mk_vertical
    (original : Finset ι) (added : Finset κ) :
    specialArrangementPresentationEquiv R ι κ original added
      (Ideal.Quotient.mk _ (MvPolynomial.X (.inr (.inl (), true)))) =
      Ideal.Quotient.mk (specialArrangementIdeal R ι κ original added) Polynomial.X := by
  rw [specialArrangementPresentationEquiv_mk]
  simp [ambientToSpecialArrangement, ambientToSpecialPolynomial]

end QtSelection.Geometry.Polygraph
