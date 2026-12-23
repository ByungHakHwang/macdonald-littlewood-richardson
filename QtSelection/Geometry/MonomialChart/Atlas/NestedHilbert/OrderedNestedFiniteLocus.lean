import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedPresentations
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# The finite locus of the proper ordered nested projection
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f]

/-- The largest target open where a proper map has finite fibres. -/
def properFiniteFiberOpen : Y.Opens :=
  ⟨(f '' (f.quasiFiniteLocus : Set X)ᶜ)ᶜ,
    (f.isClosedMap _ f.quasiFiniteLocus.isOpen.isClosed_compl).isOpen_compl⟩

theorem mem_properFiniteFiberOpen_of_finite (y : Y) (hy : (f ⁻¹' {y}).Finite) :
    y ∈ properFiniteFiberOpen f := by
  change y ∉ f '' (f.quasiFiniteLocus : Set X)ᶜ
  rintro ⟨x, hx, rfl⟩
  have hF : Finite (f.fiber (f x)) := (f.fiberHomeo (f x)).finite_iff.mpr hy
  exact hx (Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr (isOpen_discrete _))

instance properFiniteFiberOpen_restrict_isFinite : IsFinite (f ∣_ properFiniteFiberOpen f) := by
  suffices LocallyQuasiFinite (f ∣_ properFiniteFiberOpen f) from .of_isProper_of_locallyQuasiFinite _
  rw [← Scheme.Hom.quasiFiniteLocus_eq_top_iff]
  ext x
  have hx : f.QuasiFiniteAt ((f ⁻¹ᵁ properFiniteFiberOpen f).ι x) := by
    by_contra H
    exact x.2 ⟨_, H, rfl⟩
  rw [← Scheme.Hom.quasiFiniteAt_comp_iff_of_isOpenImmersion, ← morphismRestrict_ι,
    Scheme.Hom.quasiFiniteAt_comp_iff] at hx
  simpa

/-- A field-valued fibre whose underlying set is finite lies over the
finite-fibre open of a proper map. -/
theorem mem_properFiniteFiberOpen_of_finite_fieldFiber {L : Type u} [Field L]
    (x : Spec (CommRingCat.of L) ⟶ Y) [hFinite : Finite (pullback x f : Scheme.{u})]
    (q : Spec (CommRingCat.of L)) : x q ∈ properFiniteFiberOpen f := by
  obtain ⟨⟨y, a⟩, rfl⟩ := (Y.SpecToEquivOfField L).symm.surjective x
  let p := Y.fromSpecResidueField y
  let x := Spec.map a ≫ p
  have hy : x q = y := by simp [x, p]
  change x q ∈ properFiniteFiberOpen f
  rw [hy]
  apply mem_properFiniteFiberOpen_of_finite
  have e := pullbackRightPullbackFstIso p f (Spec.map a)
  let hSurj : Surjective (pullback.snd (Spec.map a) (pullback.fst p f)) := by
    let h : Surjective (Spec.map a) := ⟨fun z ↦ ⟨q, Subsingleton.elim _ _⟩⟩
    infer_instance
  let hActual : Finite (pullback (Spec.map a ≫ p) f : Scheme.{u}) := hFinite
  let hDomain : Finite (pullback (Spec.map a) (pullback.fst p f) : Scheme.{u}) :=
    Finite.of_injective e.hom e.hom.homeomorph.injective
  let hFin : Finite (pullback p f : Scheme.{u}) := by
    apply Finite.of_surjective (pullback.snd (Spec.map a) (pullback.fst p f))
    exact Scheme.Hom.surjective _
  let s := pullbackSymmetry p f
  have hf : Finite (f.fiber y) := Finite.of_injective s.inv s.inv.homeomorph.injective
  exact (f.fiberHomeo y).finite_iff.mp hf

end QtSelection.Geometry

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

variable (K : Type u) [Field K] [Algebra ℚ K]

/-- In length three the complement of the finite-fibre open is the
possible exceptional locus of the actual ordered nested map. -/
abbrev orderedNestedLengthThreeFiniteOpen :=
  properFiniteFiberOpen (orderedNestedFirstToLarge K 1)

end QtSelection.Geometry.MonomialChart.Atlas
