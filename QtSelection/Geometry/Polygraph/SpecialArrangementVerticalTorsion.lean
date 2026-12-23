import QtSelection.Geometry.Polygraph.CoordinateAxes
import QtSelection.Geometry.Polygraph.SpecialArrangement

/-!
# Torsion-freeness over the original vertical coordinates

Each special-arrangement coordinate ring injects into the product of its
ordered-section rings. Vertical coefficients restrict to independent
coordinates in each factor, giving the torsion-freeness used in Haiman's Lemma 4.9.6.
-/

noncomputable section

open scoped TensorProduct nonZeroDivisors


namespace QtSelection.Geometry.Polygraph

variable (R : Type*) [CommRing R] (ι κ : Type*) [DecidableEq ι]

local notation "V" => VerticalRing R ι
local notation "B" => OrderedRing R ι

variable (original : Finset ι) (added : Finset κ)

local notation "J" => specialArrangementIdeal R ι κ original added
local notation "S" => SpecialArrangementRing R ι κ original added
local notation "Sections" => SpecialArrangementSection ι κ original added

/-- Restriction of a special-arrangement function to its ordered component. -/
def specialArrangementRestrict (s : Sections) : S →+* B :=
  Ideal.Quotient.lift J (specialArrangementEval R ι κ s.val.1 s.val.2)
    fun p hp ↦ (mem_specialArrangementIdeal_iff R ι κ original added p).mp hp s

/-- The component restrictions jointly determine a special-arrangement function. -/
theorem specialArrangement_eq_zero_of_restrict_eq_zero (z : S)
    (h : ∀ s : Sections, specialArrangementRestrict R ι κ original added s z = 0) : z = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact (mem_specialArrangementIdeal_iff R ι κ original added p).mpr h

@[simp]
theorem specialArrangementRestrict_algebraMap_vertical (s : Sections) (v : V) :
    specialArrangementRestrict R ι κ original added s (algebraMap V S v) =
      MvPolynomial.rename (fun i : ι ↦ (i, true)) v := by
  change (Polynomial.C (verticalCoordinates R ι κ v)).eval₂
    ((eraseHorizontal R ι {s.val.2}).comp (restrict R ι κ s.val.1)).toRingHom
    (MvPolynomial.X (s.val.2, true)) = _
  rw [Polynomial.eval₂_C]
  let e := MvPolynomial.rename (R := R) (fun i : ι ↦ (i, true))
  change eraseHorizontal R ι {s.val.2}
    (restrict R ι κ s.val.1 (originalCoordinates R ι κ (e v))) = e v
  have h : restrict R ι κ s.val.1 (originalCoordinates R ι κ (e v)) = e v :=
    DFunLike.congr_fun (restrict_originalCoordinates R ι κ s.val.1) _
  have he : (eraseHorizontal R ι {s.val.2}).comp e = e := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [e]
  rw [h]
  exact DFunLike.congr_fun he v

/-- The special-arrangement ring is torsion-free over its vertical coefficients. -/
instance specialArrangementRing_vertical_isTorsionFree [IsDomain R] : Module.IsTorsionFree V S := by
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro v z h
  by_cases hv : v = 0
  · exact Or.inl hv
  · apply Or.inr
    apply specialArrangement_eq_zero_of_restrict_eq_zero R ι κ original added z
    intro s
    have hr := congrArg (specialArrangementRestrict R ι κ original added s) h
    rw [Algebra.smul_def, map_mul, map_zero, specialArrangementRestrict_algebraMap_vertical] at hr
    refine (mul_eq_zero.mp hr).resolve_left ?_
    exact (MvPolynomial.rename_injective (R := R) (f := fun i : ι ↦ (i, true))
      (fun _ _ e ↦ congrArg Prod.fst e)).ne (by simpa using hv)

/-- The native special-arrangement ring embeds in its generic vertical fibre. -/
theorem specialArrangement_genericInclude_injective [IsDomain R] :
    Function.Injective (Algebra.TensorProduct.includeRight : S →ₐ[V] FractionRing V ⊗[V] S) := by
  let f := TensorProduct.mk V (FractionRing V) S 1
  change Function.Injective f
  apply (IsLocalizedModule.injective_iff_isRegular (nonZeroDivisors V) f).mpr
  intro r a b hab
  change (r : V) • a = (r : V) • b at hab
  have h : (r : V) • (a - b) = 0 := by
    rw [smul_sub, sub_eq_zero.mpr hab]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left (mem_nonZeroDivisors_iff_ne_zero.mp r.property))

end QtSelection.Geometry.Polygraph
