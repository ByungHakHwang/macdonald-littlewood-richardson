import QtSelection.Geometry.Character.ActualPointConormal

/-!
# Ambient derivations lifting through an affine graph chart

A dual-number point lifts to the graph precisely when its derivation is
obtained by restriction from the affine graph chart.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.HamiltonianFlow

open Character MonomialTangent TraceBridge
open scoped TensorProduct

universe u

variable {K A R : Type u} [Field K] [CommRing A] [CommRing R] [Algebra K A] [Algebra K R]


private theorem restriction_dualPoint (q : A →ₐ[K] R) (e : R →ₐ[K] K)
    (v : PointDerivation e) :
    dualPointOfDerivation (e.comp q) (restrictPointDerivation e q v) =
      (dualPointOfDerivation e v).comp q := by
  apply AlgHom.ext
  intro a
  exact TrivSqZeroExt.ext rfl rfl

/-- An ambient dual-number point over the base lifts to the graph if and only
if it is the restriction of a derivation of the graph chart. -/
theorem pointDerivation_mem_range_iff_graphLift {X Y : Scheme.{u}}
    (π : Y ⟶ Spec (CommRingCat.of K)) (j : Y ⟶ X) [Mono j]
    (b : Spec (CommRingCat.of R) ⟶ Y) [IsOpenImmersion b]
    (c : Spec (CommRingCat.of A) ⟶ X) [Mono c]
    (hb : b ≫ π = Spec.algebraMap K R)
    (q : A →ₐ[K] R) (hq : b ≫ j = Spec.map (CommRingCat.ofHom q.toRingHom) ≫ c)
    (e : R →ₐ[K] K) (v : PointDerivation (e.comp q))
    (hBase : ∀ p : Spec (CommRingCat.of (DualNumber K)) ⟶ Y,
       p ≫ j = Spec.map (CommRingCat.ofHom (dualPointOfDerivation (e.comp q) v).toRingHom) ≫ c →
       p ≫ π = Spec.algebraMap K (DualNumber K)) :
    v ∈ (restrictPointDerivation e q).range ↔
      ∃ p : Spec (CommRingCat.of (DualNumber K)) ⟶ Y,
        p ≫ j = Spec.map (CommRingCat.ofHom (dualPointOfDerivation (e.comp q) v).toRingHom) ≫ c := by
  let red := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom)
  let qSpec := Spec.map (CommRingCat.ofHom q.toRingHom)
  let eSpec := Spec.map (CommRingCat.ofHom e.toRingHom)
  let dv := Spec.map (CommRingCat.ofHom (dualPointOfDerivation (e.comp q) v).toRingHom)
  have hComp (w : PointDerivation e) :
      Spec.map (CommRingCat.ofHom (dualPointOfDerivation (e.comp q)
        (restrictPointDerivation e q w)).toRingHom) =
        Spec.map (CommRingCat.ofHom (dualPointOfDerivation e w).toRingHom) ≫ qSpec := by
    dsimp only [qSpec]
    rw [restriction_dualPoint, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  change v ∈ _ ↔ ∃ p, p ≫ j = dv ≫ c
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨Spec.map (CommRingCat.ofHom (dualPointOfDerivation e w).toRingHom) ≫ b, ?_⟩
    change _ = Spec.map (CommRingCat.ofHom (dualPointOfDerivation (e.comp q)
      (restrictPointDerivation e q w)).toRingHom) ≫ c
    rw [hComp w, Category.assoc, hq, Category.assoc]
  · rintro ⟨p, hp⟩
    have hRed : eSpec ≫ b = red ≫ p := by
      have hRedV : red ≫ dv = eSpec ≫ qSpec := by
        dsimp only [red, dv, eSpec, qSpec]
        rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
          ← CommRingCat.ofHom_comp]
        rfl
      apply (cancel_mono j).mp
      rw [Category.assoc, Category.assoc, hp, hq, ← Category.assoc red, hRedV, Category.assoc]
    obtain ⟨d, ⟨hd, hdRed⟩, _⟩ :=
      existsUnique_dualNumber_affineChartLift_reduces π b hb p (hBase p hp) e hRed
    let w := dualPointDerivation e d hdRed
    refine ⟨w, ?_⟩
    have hSpec : Spec.map (CommRingCat.ofHom (dualPointOfDerivation (e.comp q)
        (restrictPointDerivation e q w)).toRingHom) = dv := by
      apply (cancel_mono c).mp
      rw [hComp w, Category.assoc, ← hq, ← Category.assoc]
      dsimp only [w]
      rw [dualPointOfDerivation_dualPointDerivation, hd, hp]
    change _ = Spec.map (CommRingCat.ofHom (dualPointOfDerivation (e.comp q) v).toRingHom) at hSpec
    have hDual : dualPointOfDerivation (e.comp q) (restrictPointDerivation e q w) =
        dualPointOfDerivation (e.comp q) v :=
      AlgHom.toRingHom_injective (congrArg CommRingCat.Hom.hom (Spec.map_injective hSpec))
    exact DFunLike.ext _ _ fun a ↦ congrArg TrivSqZeroExt.snd (AlgHom.congr_fun hDual a)

/-- In a quotient chart the lift criterion is vanishing on the defining ideal. -/
theorem quotientDerivation_range_iff
    (I : Ideal A) (e : (A ⧸ I) →ₐ[K] K)
    (v : PointDerivation (e.comp (Ideal.Quotient.mkₐ K I))) :
    v ∈ (restrictPointDerivation e (Ideal.Quotient.mkₐ K I)).range ↔ ∀ a ∈ I, v a = 0 := by
  let q := Ideal.Quotient.mkₐ K I
  let : Algebra A K := (e.comp q).toAlgebra
  constructor
  · rintro ⟨w, rfl⟩ a ha
    rw [restrictPointDerivation_apply]
    exact (congrArg w (Ideal.Quotient.eq_zero_iff_mem.mpr ha)).trans (map_zero w)
  · intro hv
    rw [← ker_pointConormalPairing q Ideal.Quotient.mk_surjective e, LinearMap.mem_ker]
    ext a
    have ha : a.val ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp a.prop
    change pointConormalPairing q e v (1 ⊗ₜ[A] a) = 0
    rw [pointConormalPairing_tmul, hv a.val ha, mul_zero]

end QtSelection.Geometry.HamiltonianFlow
