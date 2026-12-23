import QtSelection.Geometry.Canonical.AffineTopExtCotangentLocalization

/-!
# Base change of the affine top Ext cotangent comparison
-/

noncomputable section

open CategoryTheory CategoryTheory.Abelian Module RingTheory.Sequence
open QtSelection.Algebra
open scoped ChangeOfRings TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false
set_option hygiene false
local notation "C" => (B ⊗[R] RingHom.ker (algebraMap R B))
local notation "C'" => (D ⊗[S] RingHom.ker (algebraMap S D))
local notation "qTop" => (n + 1)
local notation "cR" => regularQuotientConormalBasis a hGenR hRegR
local notation "cS" => regularQuotientConormalBasis (algebraMap R S ∘ a) hGenS hRegS
local notation "ExtU" => Ext (ModuleCat.of R U) (ModuleCat.of R R) qTop
set_option hygiene true

variable {R S B D U V T Q T' Q' ι : Type u} [CommRing R] [CommRing S] [CommRing B] [CommRing D]
  [Algebra R S] [Algebra R B] [Algebra S D] [Algebra R D] [Algebra B D]
  [IsScalarTower R S D] [IsScalarTower R B D] [Module.Flat R S]
  [AddCommGroup U] [Module R U] [Module B U] [IsScalarTower R B U]
  [AddCommGroup V] [Module S V] [Module D V] [IsScalarTower S D V]
  [Module B V] [IsScalarTower B D V] [Fintype ι]
  [AddCommGroup T] [Module B T] [AddCommGroup Q] [Module B Q]
  [AddCommGroup T'] [Module B T'] [Module D T'] [IsScalarTower B D T']
  [AddCommGroup Q'] [Module B Q'] [Module D Q'] [IsScalarTower B D Q']
  {n s : ℕ} (a : Fin (n + 1) → R)
  (hGenR : Ideal.ofList (List.ofFn a) = RingHom.ker (algebraMap R B))
  (hB : Function.Surjective (algebraMap R B)) (hRegR : IsWeaklyRegular R (List.ofFn a))
  (hGenS : Ideal.ofList (List.ofFn (algebraMap R S ∘ a)) = RingHom.ker (algebraMap S D))
  (hD : Function.Surjective (algebraMap S D))
  (hRegS : IsWeaklyRegular S (List.ofFn (algebraMap R S ∘ a)))
  (bR : Basis ι B U) (bS : Basis ι D V)

/-- The top Ext comparison through the cotangent sequence commutes with
flat extension on quotient vectors and in compatible ambient frames. -/
theorem extFiniteFreeRegularCotangentEquiv_baseChange_eval
    (l : U →ₗ[B] V) (hl : ∀ i, l (bR i) = bS i)
    {u : C →ₗ[B] C'} (hu : IsBaseChange D u) (hU : ∀ i, u ((cR) i) = (cS) i)
    (f : T →ₗ[B] T') {g : Q →ₗ[B] Q'} (hg : IsBaseChange D g)
    (c : Basis (Fin s) B Q) (e : T ≃ₗ[B] C × Q) (e' : T' ≃ₗ[D] C' × Q')
    (hi : ∀ x, f (e.symm (x, 0)) = e'.symm (u x, 0))
    (hp : ∀ x, (e' (f x)).2 = g (e x).2)
    (v : (⋀[B]^(qTop + s) T) ≃ₗ[B] B) (v' : (⋀[D]^(qTop + s) T') ≃ₗ[D] D)
    (hv : exteriorCoefficientMap (A := D) (qTop + s) f (v.symm 1) = v'.symm 1)
    (ξ : ExtU) (x : U) :
    exteriorCoefficientMap (A := D) s g
      (extFiniteFreeRegularCotangentEquiv a hGenR hB hRegR bR v c e ξ x) =
    extFiniteFreeRegularCotangentEquiv (algebraMap R S ∘ a) hGenS hD hRegS bS v' (hg.basis c) e'
      ((finiteFreeQuotientTopExtFlatBaseChangeIso a hGenR hB hRegR hGenS hD hRegS bR bS).hom
        ((1 : S) ⊗ₜ[R, algebraMap R S] ξ)) (l x) := by
  have hb : hu.basis (cR) = cS := by
    ext i
    exact (hu.basis_apply cR i).trans (hU i)
  let ξ' := (finiteFreeQuotientTopExtFlatBaseChangeIso a hGenR hB hRegR hGenS hD hRegS bR bS).hom
    ((1 : S) ⊗ₜ[R, algebraMap R S] ξ)
  let φ := extFiniteFreeRegularQuotientTopEquiv a hGenR hB hRegR bR ξ
  let φ' := extFiniteFreeRegularQuotientTopEquiv (algebraMap R S ∘ a) hGenS hD hRegS bS ξ'
  have hφ : ∀ x, φ' (l x) = (exteriorCoefficientMap_isBaseChange hu qTop).toDual (φ x) :=
    extFiniteFreeRegularQuotientTopEquiv_baseChange_dual a hGenR hB hRegR hGenS hD hRegS bR bS
      l hl hu hU ξ
  have h := cotangentAdjunctionHomEquiv_coefficient_of_exact (cR) c e e' hu f hg hi hp
    v v' hv l φ φ' hφ x
  change exteriorCoefficientMap (A := D) s g
    (cotangentAdjunctionHomEquiv v (splitCotangentAdjunction (cR) c e) φ x) =
    cotangentAdjunctionHomEquiv v' (splitCotangentAdjunction (cS) (hg.basis c) e') φ' (l x)
  exact h.trans (congrArg (fun b ↦ cotangentAdjunctionHomEquiv v'
    (splitCotangentAdjunction b (hg.basis c) e') φ' (l x)) hb)

end QtSelection.Geometry.Canonical
