import Mathlib.Algebra.DualNumber
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

/-!
# First-order points on affine open charts

The first projection from dual numbers gives a surjective map on prime
spectra. A first-order point therefore lies in the same open charts as its
special fibre.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory TrivSqZeroExt

namespace QtSelection.Geometry

universe u

/-- A surjective coefficient map with nil kernel induces a surjective map
of underlying prime spectra. -/
theorem specMap_surjective_of_nil_kernel {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f)
    (hnil : ∀ z ∈ RingHom.ker f, IsNilpotent z) :
    Function.Surjective (Spec.map (CommRingCat.ofHom f)) := by
  change Function.Surjective (PrimeSpectrum.comap f)
  intro p
  change p ∈ Set.range (PrimeSpectrum.comap f)
  rw [range_comap_of_surjective _ _ hf, PrimeSpectrum.mem_zeroLocus]
  intro z hz
  exact nilradical_le_prime p.asIdeal (mem_nilradical.mpr (hnil z hz))

/-- Passing from the dual numbers to the special fibre does not change the
underlying set of points. -/
theorem specMap_fstHom_surjective (K : Type u) [CommRing K] :
    Function.Surjective (Spec.map (CommRingCat.ofHom (fstHom K K K).toRingHom)) := by
  apply specMap_surjective_of_nil_kernel _ fst_surjective
  intro z hz
  have hfst : z.fst = 0 := hz
  refine ⟨2, ?_⟩
  rw [pow_two]
  ext <;> simp [hfst]

/-- An open chart contains a morphism as soon as it contains its restriction
along a surjection of underlying spaces. -/
theorem existsUnique_factor_through_open_of_surjective {X U Y Z : Scheme.{u}}
    (a : U ⟶ X) [IsOpenImmersion a] (p : Y ⟶ X) (e : Z ⟶ Y) (he : Function.Surjective e)
    (q : Z ⟶ U) (hq : q ≫ a = e ≫ p) : ∃! b : Y ⟶ U, b ≫ a = p := by
  have hr : Set.range p ⊆ Set.range a := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := he y
    refine ⟨q z, ?_⟩
    exact congrArg (fun b : Z ⟶ X ↦ b z) hq
  exact ⟨IsOpenImmersion.lift a p hr, IsOpenImmersion.lift_fac a p hr,
    fun b hb ↦ IsOpenImmersion.lift_uniq a p hr b hb⟩

section AlgebraPoint

variable {S R K : Type u} [CommRing S] [CommRing R] [CommRing K] [Algebra S R] [Algebra S K]

local notation "red" => AlgHom.toRingHom (fstHom K K K)

/-- A first-order point over `Spec S` whose reduction factors through an open
`S`-chart is represented by a unique algebra homomorphism on that chart. -/
theorem existsUnique_dualNumber_affineChartLift {X : Scheme.{u}}
    (π : X ⟶ Spec (CommRingCat.of S))
    (a : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion a]
    (ha : a ≫ π = Spec.algebraMap S R)
    (p : Spec (CommRingCat.of (DualNumber K)) ⟶ X)
    (hp : p ≫ π = Spec.algebraMap S (DualNumber K))
    (q : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))
    (hq : q ≫ a = Spec.map (CommRingCat.ofHom red) ≫ p) :
    ∃! f : R →ₐ[S] DualNumber K, Spec.map (CommRingCat.ofHom f.toRingHom) ≫ a = p := by
  obtain ⟨b, hb, hUnique⟩ := existsUnique_factor_through_open_of_surjective a p _
    (specMap_fstHom_surjective K) q hq
  have hBase : b ≫ Spec.algebraMap S R = Spec.algebraMap S (DualNumber K) := by
    rw [← ha, ← Category.assoc, hb, hp]
  let e := Spec.homEquivAlgHom (R := S) (A := R) (B := DualNumber K)
  let f := e ⟨b, hBase⟩
  have hf : Spec.map (CommRingCat.ofHom f.toRingHom) = b :=
    congrArg Subtype.val (e.symm_apply_apply ⟨b, hBase⟩)
  refine ⟨f, ?_, ?_⟩
  · change Spec.map (CommRingCat.ofHom f.toRingHom) ≫ a = p
    rw [hf, hb]
  · intro g hg
    apply e.symm.injective
    apply Subtype.ext
    exact (hUnique _ hg).trans hf.symm

/-- If the special point is given by an algebra homomorphism, the lifted
algebra homomorphism reduces exactly to that specified map. -/
theorem existsUnique_dualNumber_affineChartLift_reduces {X : Scheme.{u}}
    (π : X ⟶ Spec (CommRingCat.of S))
    (a : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion a]
    (ha : a ≫ π = Spec.algebraMap S R)
    (p : Spec (CommRingCat.of (DualNumber K)) ⟶ X)
    (hp : p ≫ π = Spec.algebraMap S (DualNumber K))
    (f₀ : R →ₐ[S] K)
    (hq : Spec.map (CommRingCat.ofHom f₀.toRingHom) ≫ a =
      Spec.map (CommRingCat.ofHom red) ≫ p) :
    ∃! f : R →ₐ[S] DualNumber K, Spec.map (CommRingCat.ofHom f.toRingHom) ≫ a = p ∧
      (fstHom S K K).comp f = f₀ := by
  obtain ⟨f, hf, hUnique⟩ := existsUnique_dualNumber_affineChartLift π a ha p hp _ hq
  refine ⟨f, ⟨hf, ?_⟩, fun g hg ↦ hUnique g hg.1⟩
  have hSpec : Spec.map (CommRingCat.ofHom ((fstHom S K K).comp f).toRingHom) =
      Spec.map (CommRingCat.ofHom f₀.toRingHom) := by
    apply (cancel_mono a).mp
    change Spec.map (CommRingCat.ofHom ((AlgHom.toRingHom (fstHom S K K)).comp f.toRingHom)) ≫ a = _
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, hf]
    exact hq.symm
  exact AlgHom.toRingHom_injective (congrArg CommRingCat.Hom.hom (Spec.map_injective hSpec))

end AlgebraPoint

end QtSelection.Geometry
