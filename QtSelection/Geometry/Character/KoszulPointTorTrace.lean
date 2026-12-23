import QtSelection.Geometry.Character.KoszulPointTorAction
import QtSelection.Geometry.Character.ConormalExterior

/-!
# Alternating character of actual point Tor

A compatible equation matrix computes the trace of the actual point Tor
action. A conormal eigenbasis then gives the hook-indexed Euler product.
-/

noncomputable section

open scoped TensorProduct

universe u

namespace QtSelection.Geometry.Koszul

open CategoryTheory CategoryTheory.MonoidalCategory RingTheory.Sequence

set_option quotPrecheck false
set_option hygiene false
local notation "I(" a ")" => Ideal.span (Set.range (finEquations a))
local notation "res" => ModuleCat.restrictScalars (algebraMap K R)
set_option hygiene true

variable (K : Type u) [Field K] {R : Type u} [CommRing R]
  [Algebra K R] [Algebra R K] [IsScalarTower K R K] {n : ℕ}

/-- View actual point Tor over the ground field through the chart's
ground-field algebra structure. -/
abbrev groundFieldPointTor (a : Fin n → R) (p : ℕ) : ModuleCat.{u} K :=
  (res).obj (((Tor (ModuleCat.{u} R) p).obj (ModuleCat.of R K)).obj
    (ModuleCat.of R (R ⧸ I(a))))

/-- On actual point Tor, the automorphism takes its ground-field linear action
by restriction of scalars. -/
def groundFieldPointTorAction (σ : R ≃+* R)
    (hσ : ∀ r, algebraMap R K (σ r) = algebraMap R K r)
    (a : Fin n → R) (hi : I(σ ∘ a) ≤ I(a)) (p : ℕ) :
    Module.End K (groundFieldPointTor K a p) :=
  ((res).map (torPointAutomorphism K σ hσ a hi p)).hom

private def groundFieldExteriorIso (p : ℕ) :
    (res).obj (ModuleCat.of R (⋀[K]^p ((KoszulFin.{u} n) → K))) ≅ ModuleCat.of K (⋀[K]^p ((KoszulFin.{u} n) → K)) := by
  let X := (res).obj (ModuleCat.of R (⋀[K]^p ((KoszulFin.{u} n) → K)))
  let e : X ≃ₗ[K] ⋀[K]^p ((KoszulFin.{u} n) → K) :=
    { AddEquiv.refl _ with
      map_smul' := fun c x ↦ by
        change algebraMap R K (algebraMap K R c) • (show ⋀[K]^p ((KoszulFin.{u} n) → K) from x) =
          c • (show ⋀[K]^p ((KoszulFin.{u} n) → K) from x)
        rw [← IsScalarTower.algebraMap_apply K R K, Algebra.algebraMap_self_apply] }
  exact e.toModuleIso

/-- The point Koszul isomorphism as a ground-field linear equivalence. -/
def groundFieldPointTorExteriorIso (a : Fin n → R)
    (hr : IsWeaklyRegular R (List.ofFn a))
    (ha : ∀ i, algebraMap R K (a i) = 0) (p : ℕ) :
    groundFieldPointTor K a p ≅ ModuleCat.of K (⋀[K]^p ((KoszulFin.{u} n) → K)) :=
  (res).mapIso (torPointIsoExterior K a hr ha p) ≪≫ groundFieldExteriorIso K (R := R) p

/-- The ground-field trace of the actual quotient automorphism on Tor is the
trace on the exterior power of the specialized matrix. -/
theorem trace_groundFieldPointTorAction_eq_exterior (σ : R ≃+* R)
    (hσ : ∀ r, algebraMap R K (σ r) = algebraMap R K r)
    (a : Fin n → R) (hr : IsWeaklyRegular R (List.ofFn a))
    (ha : ∀ i, algebraMap R K (a i) = 0)
    (hi : I(σ ∘ a) ≤ I(a)) (M : Matrix (KoszulFin.{u} n) (KoszulFin.{u} n) R)
    (hM : (coordinateCovector (finEquations a)).comp
        (Matrix.toLin (Pi.basisFun R (KoszulFin.{u} n)) (Pi.basisFun R (KoszulFin.{u} n)) M) =
      coordinateCovector (finEquations (σ ∘ a))) (p : ℕ) :
    LinearMap.trace K (groundFieldPointTor K a p) (groundFieldPointTorAction K σ hσ a hi p) =
      LinearMap.trace K (⋀[K]^p ((KoszulFin.{u} n) → K)) (exteriorPower.map p
        (Matrix.toLin (Pi.basisFun K (KoszulFin.{u} n)) (Pi.basisFun K (KoszulFin.{u} n)) (M.map (algebraMap R K)))) := by
  let E := (groundFieldPointTorExteriorIso K a hr ha p).toLinearEquiv
  let g := groundFieldPointTorAction K σ hσ a hi p
  let f := exteriorPower.map p
    (Matrix.toLin (Pi.basisFun K (KoszulFin.{u} n)) (Pi.basisFun K (KoszulFin.{u} n)) (M.map (algebraMap R K)))
  have hI := torPointIsoExterior_hom_automorphism K σ hσ a hr ha hi M hM p
  have hEq (x : groundFieldPointTor K a p) : E (g x) = f (E x) := by
    exact DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp hI) x
  have hConj : E.conj g = f := by
    apply LinearMap.ext
    intro x
    change E (g (E.symm x)) = f x
    rw [hEq, E.apply_symm_apply]
  rw [← LinearMap.trace_conj' g E, hConj]

/-- The Euler character in the degrees supported by the finite Koszul resolution. -/
def groundFieldPointTorEulerTrace (σ : R ≃+* R)
    (hσ : ∀ r, algebraMap R K (σ r) = algebraMap R K r)
    (a : Fin n → R) (hi : I(σ ∘ a) ≤ I(a)) : K :=
  ∑ p ∈ Finset.range (n + 1), (-1 : K) ^ p *
    LinearMap.trace K (groundFieldPointTor K a p) (groundFieldPointTorAction K σ hσ a hi p)

open Character QtSelection.Macdonald

end QtSelection.Geometry.Koszul
