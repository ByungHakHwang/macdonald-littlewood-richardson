import QtSelection.Geometry.Polygraph.ArrangementPointScheme
import QtSelection.Geometry.Polygraph.CoordinateAxes

/-!
# Torsion-free arrangement quotients over the vertical coordinates
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

variable (K : Type*) [CommRing K] (ι κ : Type*) [DecidableEq ι]

local notation "A" => CoordinateRing K ι κ
local notation "V" => VerticalRing K ι
local notation "H" => MvPolynomial ι V

/-- Evaluate on a component and regard the result as a horizontal polynomial
over the original vertical coefficient ring. -/
def arrangementComponentVerticalEval (f : κ → ι) (T : Finset ι) : A →ₐ[V] H where
  __ := ((orderedCoordinateAxesEquiv K ι).toAlgHom.comp
    ((eraseHorizontal K ι T).comp (restrict K ι κ f))).toRingHom
  commutes' a := by
    change orderedCoordinateAxesEquiv K ι
      (eraseHorizontal K ι T (restrict K ι κ f
        (originalCoordinates K ι κ (rename (fun i : ι ↦ (i, true)) a)))) = C a
    rw [show restrict K ι κ f
          (originalCoordinates K ι κ (rename (fun i : ι ↦ (i, true)) a)) =
        rename (fun i : ι ↦ (i, true)) a from
      DFunLike.congr_fun (restrict_originalCoordinates K ι κ f) _]
    rw [orderedCoordinateAxesEquiv_eraseHorizontal, orderedCoordinateAxesEquiv_rename_vertical]
    exact (eraseHorizontalPolynomial K ι T).commutes a

@[simp] theorem arrangementComponentVerticalEval_apply (f : κ → ι) (T : Finset ι) (a : A) :
    arrangementComponentVerticalEval K ι κ f T a =
      orderedCoordinateAxesEquiv K ι (eraseHorizontal K ι T (restrict K ι κ f a)) := rfl

variable {δ : Type*} (components : δ → ((κ → ι) × Finset ι))

/-- The vanishing ideal of any family of the coordinate components. -/
def coordinateSectionFamilyIdeal : Ideal A :=
  ⨅ d : δ, RingHom.ker
    ((eraseHorizontal K ι (components d).2).comp (restrict K ι κ (components d).1)).toRingHom

/-- Simultaneous evaluation on the selected coordinate components. -/
def coordinateSectionFamilyEval : A →ₐ[V] (δ → H) :=
  AlgHom.pi fun d ↦ arrangementComponentVerticalEval K ι κ (components d).1 (components d).2

theorem ker_coordinateSectionFamilyEval :
    RingHom.ker (coordinateSectionFamilyEval K ι κ components).toRingHom =
      coordinateSectionFamilyIdeal K ι κ components := by
  ext a
  rw [RingHom.mem_ker, coordinateSectionFamilyIdeal, Ideal.mem_iInf]
  constructor
  · intro h d
    have hd := congrFun h d
    change orderedCoordinateAxesEquiv K ι
        (eraseHorizontal K ι (components d).2 (restrict K ι κ (components d).1 a)) = 0 at hd
    exact (orderedCoordinateAxesEquiv K ι).injective (hd.trans (map_zero _).symm)
  · intro h
    funext d
    have hd := h d
    change eraseHorizontal K ι (components d).2 (restrict K ι κ (components d).1 a) = 0 at hd
    change orderedCoordinateAxesEquiv K ι
      (eraseHorizontal K ι (components d).2 (restrict K ι κ (components d).1 a)) = 0
    rw [hd, map_zero]

/-- The ring of the union embeds into the product of the selected polynomial rings. -/
def coordinateSectionFamilyQuotientEval :
    (A ⧸ coordinateSectionFamilyIdeal K ι κ components) →ₐ[V] (δ → H) :=
  Ideal.Quotient.liftₐ _ (coordinateSectionFamilyEval K ι κ components) (fun a ha ↦ by
    rw [← ker_coordinateSectionFamilyEval] at ha
    exact ha)

theorem coordinateSectionFamilyQuotientEval_injective :
    Function.Injective (coordinateSectionFamilyQuotientEval K ι κ components) := by
  apply (RingHom.injective_iff_ker_eq_bot (coordinateSectionFamilyQuotientEval K ι κ components).toRingHom).mpr
  apply le_antisymm _ bot_le
  intro z hz
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  apply Ideal.mem_bot.mpr
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [← ker_coordinateSectionFamilyEval]
  exact hz

section Modules

variable {M : Type*} [AddCommGroup M] [Module (VerticalRing K ι) M]
  (g : M →ₗ[VerticalRing K ι] CoordinateRing K ι κ)

private theorem ker_coordinateSectionFamilyEval_comp :
    LinearMap.ker ((coordinateSectionFamilyEval K ι κ components).toLinearMap.comp g) =
      ((coordinateSectionFamilyIdeal K ι κ components).restrictScalars V).comap g := by
  ext x
  change coordinateSectionFamilyEval K ι κ components (g x) = 0 ↔
    g x ∈ coordinateSectionFamilyIdeal K ι κ components
  rw [← ker_coordinateSectionFamilyEval, RingHom.mem_ker]
  rfl

/-- The module quotient by the inverse image of the section ideal has a
linear embedding given by the same evaluations. -/
def coordinateSectionFamilyModuleQuotientEval :
    (M ⧸ (((coordinateSectionFamilyIdeal K ι κ components).restrictScalars V).comap g)) →ₗ[V]
      (δ → H) :=
  (((coordinateSectionFamilyIdeal K ι κ components).restrictScalars V).comap g).liftQ
    ((coordinateSectionFamilyEval K ι κ components).toLinearMap.comp g)
    (ker_coordinateSectionFamilyEval_comp K ι κ components g).ge

theorem coordinateSectionFamilyModuleQuotientEval_injective :
    Function.Injective (coordinateSectionFamilyModuleQuotientEval K ι κ components g) :=
  LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' _
    ((coordinateSectionFamilyEval K ι κ components).toLinearMap.comp g)
    (ker_coordinateSectionFamilyEval_comp K ι κ components g).symm)

end Modules

/-- Taking intersections of the component ideals concatenates their indexing families. -/
theorem coordinateSectionFamilyIdeal_iInf {η : Type*} {γ : η → Type*}
    (f : ∀ i, γ i → ((κ → ι) × Finset ι)) :
    (⨅ i, coordinateSectionFamilyIdeal K ι κ (f i)) =
      coordinateSectionFamilyIdeal K ι κ (fun s : Sigma γ ↦ f s.1 s.2) := by
  ext a
  simp only [coordinateSectionFamilyIdeal, Ideal.mem_iInf]
  exact ⟨fun h s ↦ h s.1 s.2, fun h i j ↦ h ⟨i, j⟩⟩

section TorsionFree

omit [DecidableEq ι] in
private theorem horizontalPolynomial_isTorsionFree : Module.IsTorsionFree V H :=
  (MvPolynomial.basisMonomials ι V).isTorsionFree

/-- The actual coordinate ring of a union of these components is torsion-free
over the original vertical coefficients. -/
theorem coordinateSectionFamilyQuotient_isTorsionFree :
    Module.IsTorsionFree V (A ⧸ coordinateSectionFamilyIdeal K ι κ components) := by
  let : Module.IsTorsionFree V H := horizontalPolynomial_isTorsionFree K ι
  exact (coordinateSectionFamilyQuotientEval_injective K ι κ components).moduleIsTorsionFree
    (coordinateSectionFamilyQuotientEval K ι κ components) (map_smul _)

/-- Torsion-freeness also holds for the module quotient after pulling the
vanishing ideal back along a linear map. -/
theorem coordinateSectionFamilyModuleQuotient_isTorsionFree
    {M : Type*} [AddCommGroup M] [Module V M] (g : M →ₗ[V] A) :
    Module.IsTorsionFree V
      (M ⧸ (((coordinateSectionFamilyIdeal K ι κ components).restrictScalars V).comap g)) := by
  let : Module.IsTorsionFree V H := horizontalPolynomial_isTorsionFree K ι
  exact (coordinateSectionFamilyModuleQuotientEval_injective K ι κ components g).moduleIsTorsionFree
    (coordinateSectionFamilyModuleQuotientEval K ι κ components g) (map_smul _)

/-- A quotient by any selected intersection of component vanishing ideals
is torsion-free. Pullback allows the ambient module to be a submodule of the
coordinate ring. -/
theorem sectionIdealIntersection_moduleQuotient_isTorsionFree
    {η : Type*} {γ : η → Type*} (I : η → Ideal A)
    (f : ∀ i, γ i → ((κ → ι) × Finset ι)) (hI : ∀ i, I i = coordinateSectionFamilyIdeal K ι κ (f i))
    {M : Type*} [AddCommGroup M] [Module V M] (g : M →ₗ[V] A) :
    Module.IsTorsionFree V (M ⧸ ⨅ i, ((I i).restrictScalars V).comap g) := by
  have hEq : (⨅ i, ((I i).restrictScalars V).comap g) =
      ((coordinateSectionFamilyIdeal K ι κ (fun s : Sigma γ ↦ f s.1 s.2)).restrictScalars V).comap g := by
    ext z
    simp only [Submodule.mem_iInf, Submodule.mem_comap, Submodule.restrictScalars_mem]
    rw [← coordinateSectionFamilyIdeal_iInf K ι κ f, Ideal.mem_iInf]
    simp only [hI]
  rw [hEq]
  exact coordinateSectionFamilyModuleQuotient_isTorsionFree K ι κ
    (fun s : Sigma γ ↦ f s.1 s.2) g

theorem arrangementIdeal_quotient_isTorsionFree (m : ℕ) (original : Finset ι) (added : Finset κ) :
    Module.IsTorsionFree V (A ⧸ arrangementIdeal K ι κ m original added) :=
  coordinateSectionFamilyQuotient_isTorsionFree K ι κ
    (fun s : ArrangementSection ι κ m original added ↦ s.val)

/-- Selected intersections of arrangement ideals give the torsion-free
module quotients used by the common-basis lifting argument. -/
theorem iInf_arrangementIdeal_moduleQuotient_isTorsionFree
    {η : Type*} (m : η → ℕ) (original : η → Finset ι) (added : η → Finset κ) :
    Module.IsTorsionFree V (A ⧸ ⨅ i, (arrangementIdeal K ι κ (m i) (original i) (added i)).restrictScalars V) := by
  have h := sectionIdealIntersection_moduleQuotient_isTorsionFree K ι κ
      (fun i ↦ arrangementIdeal K ι κ (m i) (original i) (added i))
      (fun i (s : ArrangementSection ι κ (m i) (original i) (added i)) ↦ s.val)
      (fun _ ↦ rfl) (LinearMap.id (R := V) (M := A))
  rw [← Submodule.comap_iInf, Submodule.comap_id] at h
  exact h

/-- The same module condition holds for intersections of common arrangements. -/
theorem iInf_commonArrangementIdeal_moduleQuotient_isTorsionFree
    {η : Type*} (m₁ m₂ : η → ℕ) (original₁ original₂ : η → Finset ι)
    (added₁ added₂ : η → Finset κ) :
    Module.IsTorsionFree V (A ⧸ ⨅ i,
      (commonArrangementIdeal (m₁ i) (m₂ i) (original₁ i) (original₂ i) (added₁ i) (added₂ i) K).restrictScalars V) := by
  have h := sectionIdealIntersection_moduleQuotient_isTorsionFree K ι κ
      (fun i ↦ commonArrangementIdeal (m₁ i) (m₂ i) (original₁ i) (original₂ i) (added₁ i) (added₂ i) K)
      (fun i (s : CommonArrangementSection (m₁ i) (m₂ i) (original₁ i) (original₂ i) (added₁ i) (added₂ i)) ↦
        (s.val.1.val.1, s.val.1.val.2 ∪ s.val.2.val.2))
      (fun _ ↦ rfl) (LinearMap.id (R := V) (M := A))
  rw [← Submodule.comap_iInf, Submodule.comap_id] at h
  exact h

end TorsionFree

end QtSelection.Geometry.Polygraph
