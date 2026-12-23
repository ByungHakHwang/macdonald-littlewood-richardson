module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Nilpotent.Defs

/-!
# The coordinate ring of a bivariate polygraph

Each assignment makes an additional ordered point equal to one of the
original ordered points. The intersection of the assignment ideals gives
the ring of the union of these sections.
-/

@[expose] public noncomputable section

namespace QtSelection.Geometry.Polygraph

open MvPolynomial

variable (R : Type*) [CommRing R] (ι κ : Type*)

/-- Coordinates of the original list of plane points. -/
abbrev OrderedRing := MvPolynomial (ι × Bool) R

/-- Coordinates of the original and additional lists of plane points. -/
abbrev AmbientRing := MvPolynomial ((ι × Bool) ⊕ (κ × Bool)) R

/-- Restriction to the section described by an assignment. -/
def sectionEval (f : κ → ι) : AmbientRing R ι κ →ₐ[R] OrderedRing R ι :=
  rename fun v ↦ match v with
    | .inl i => i
    | .inr j => (f j.1, j.2)

@[simp]
theorem sectionEval_original (f : κ → ι) (v : ι × Bool) :
    sectionEval R ι κ f (X (.inl v)) = X v := by
  simp [sectionEval]

@[simp]
theorem sectionEval_additional (f : κ → ι) (j : κ) (b : Bool) :
    sectionEval R ι κ f (X (.inr (j, b))) = X (f j, b) := by
  simp [sectionEval]

/-- The ideal of the union of all the assignment sections. -/
def relations : Ideal (AmbientRing R ι κ) := ⨅ f : κ → ι, RingHom.ker (sectionEval R ι κ f).toRingHom

/-- The bivariate polygraph coordinate ring. -/
abbrev CoordinateRing := AmbientRing R ι κ ⧸ relations R ι κ

/-- The original coordinates in the polygraph. -/
def originalCoordinates : OrderedRing R ι →ₐ[R] CoordinateRing R ι κ :=
  (Ideal.Quotient.mkₐ R (relations R ι κ)).comp (rename Sum.inl)

/-- Restriction of a polygraph function to a section. -/
def restrict (f : κ → ι) : CoordinateRing R ι κ →ₐ[R] OrderedRing R ι :=
  Ideal.Quotient.liftₐ (relations R ι κ) (sectionEval R ι κ f) fun _ h ↦
    (Ideal.mem_iInf.mp h) f

@[simp]
theorem restrict_mk (f : κ → ι) (p : AmbientRing R ι κ) :
    restrict R ι κ f (Ideal.Quotient.mk _ p) = sectionEval R ι κ f p := rfl

@[simp]
theorem restrict_originalCoordinates (f : κ → ι) :
    (restrict R ι κ f).comp (originalCoordinates R ι κ) = AlgHom.id R (OrderedRing R ι) := by
  apply MvPolynomial.algHom_ext
  intro v
  change restrict R ι κ f (Ideal.Quotient.mk _ (rename Sum.inl (X v))) = X v
  rw [rename_X, restrict_mk, sectionEval_original]

/-- Polygraph functions can be read as functions on its assignment sections. -/
def toSections : CoordinateRing R ι κ →ₐ[R] ((κ → ι) → OrderedRing R ι) :=
  AlgHom.pi (restrict R ι κ)

/-- The section restrictions jointly determine a polygraph function. -/
theorem toSections_injective : Function.Injective (toSections R ι κ) := by
  apply (RingHom.injective_iff_ker_eq_bot (toSections R ι κ).toRingHom).mpr
  apply le_antisymm ?_ bot_le
  intro q hq
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply Ideal.mem_iInf.mpr
  intro f
  change sectionEval R ι κ f p = 0
  have hz : toSections R ι κ (Ideal.Quotient.mk _ p) = 0 := hq
  exact congrFun hz f

/-- Over a reduced coefficient ring, the bivariate polygraph is reduced. -/
instance coordinateRing_isReduced [IsReduced R] : IsReduced (CoordinateRing R ι κ) :=
  isReduced_of_injective (toSections R ι κ) (toSections_injective R ι κ)

/-- A polygraph with exactly one assignment is that section. This covers
both a single original point and an empty list of additional points. -/
def uniqueSectionEquiv [Unique (κ → ι)] : CoordinateRing R ι κ ≃ₐ[R] OrderedRing R ι :=
  AlgEquiv.ofBijective (restrict R ι κ default) ⟨fun a b hab ↦ by
    apply toSections_injective R ι κ
    funext f
    change restrict R ι κ f a = restrict R ι κ f b
    rwa [Unique.eq_default f],
    fun y ↦ ⟨originalCoordinates R ι κ y,
      DFunLike.congr_fun (restrict_originalCoordinates R ι κ default) y⟩⟩

theorem fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 :=
  Fin.exists_fin_two.mp ⟨i, rfl⟩

end QtSelection.Geometry.Polygraph
