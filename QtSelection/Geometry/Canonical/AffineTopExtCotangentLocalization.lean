import QtSelection.Geometry.Canonical.AffineTopExtCotangent
import QtSelection.Geometry.Canonical.FiniteFreeQuotientTopExtLocalization
import QtSelection.Geometry.Canonical.SmoothClosedImmersionAdjunctionNaturality

/-!
# Coefficient change of the top Ext cotangent coordinates

The conormal normal functional extends by the exterior dual coefficient
map. Compatible ambient frames then give the same quotient determinant
value through the two exact cotangent sequences.
-/

noncomputable section

open CategoryTheory CategoryTheory.Abelian Module RingTheory.Sequence
open QtSelection.Algebra
open scoped ChangeOfRings TensorProduct

namespace QtSelection.Geometry.Canonical

universe u


section Determinant

variable {B D C T Q C' T' Q' E E' : Type u} [CommRing B] [CommRing D] [Algebra B D]
  [AddCommGroup C] [Module B C] [AddCommGroup T] [Module B T] [AddCommGroup Q] [Module B Q]
  [AddCommGroup C'] [Module B C'] [Module D C'] [IsScalarTower B D C']
  [AddCommGroup T'] [Module B T'] [Module D T'] [IsScalarTower B D T']
  [AddCommGroup Q'] [Module B Q'] [Module D Q'] [IsScalarTower B D Q']
  [AddCommGroup E] [Module B E] [AddCommGroup E'] [Module B E'] [Module D E']
  {r s : ℕ}

/-- A compatible ambient frame transports coefficient extension of the
normal functional into coefficient extension of the cotangent functional. -/
theorem cotangentAdjunctionHomEquiv_coefficient_of_exact
    (b : Basis (Fin r) B C) (c : Basis (Fin s) B Q)
    (e : T ≃ₗ[B] C × Q) (e' : T' ≃ₗ[D] C' × Q')
    {u : C →ₗ[B] C'} (hu : IsBaseChange D u) (f : T →ₗ[B] T')
    {g : Q →ₗ[B] Q'} (hg : IsBaseChange D g)
    (hi : ∀ x, f (e.symm (x, 0)) = e'.symm (u x, 0))
    (hp : ∀ x, (e' (f x)).2 = g (e x).2)
    (v : (⋀[B]^(r + s) T) ≃ₗ[B] B) (v' : (⋀[D]^(r + s) T') ≃ₗ[D] D)
    (hv : exteriorCoefficientMap (A := D) (r + s) f (v.symm 1) = v'.symm 1)
    (l : E →ₗ[B] E') (φ : E →ₗ[B] Dual B (⋀[B]^r C))
    (φ' : E' →ₗ[D] Dual D (⋀[D]^r C'))
    (hφ : ∀ x, φ' (l x) = (exteriorCoefficientMap_isBaseChange hu r).toDual (φ x)) (x : E) :
    exteriorCoefficientMap (A := D) s g
        (cotangentAdjunctionHomEquiv v (splitCotangentAdjunction b c e) φ x) =
      cotangentAdjunctionHomEquiv v'
        (splitCotangentAdjunction (hu.basis b) (hg.basis c) e') φ' (l x) := by
  let a := splitCotangentAdjunction b c e
  let a' := splitCotangentAdjunction (hu.basis b) (hg.basis c) e'
  let d := (exteriorCoefficientMap_isBaseChange hu r).toDual
  let w := v.symm 1 ⊗ₜ[B] φ x
  let w' := v'.symm 1 ⊗ₜ[D] φ' (l x)
  change exteriorCoefficientMap (A := D) s g (a.symm w) = a'.symm w'
  apply a'.injective
  calc
    _ = tensorCoefficientMap (A := D) (exteriorCoefficientMap (A := D) (r + s) f) d
        (a (a.symm w)) := splitCotangentAdjunction_coefficient_of_exact b c e e' hu f hg hi hp _
    _ = w' := by
      rw [a.apply_symm_apply, show w = v.symm 1 ⊗ₜ[B] φ x from rfl,
        tensorCoefficientMap_tmul, hv]
      exact congrArg (fun z ↦ v'.symm 1 ⊗ₜ[D] z) (hφ x).symm
    _ = _ := (a'.apply_symm_apply _).symm

end Determinant

section Ext

variable {R S B D U V ι : Type u} [CommRing R] [CommRing S] [CommRing B] [CommRing D]
  [Algebra R S] [Algebra R B] [Algebra S D] [Algebra R D] [Algebra B D]
  [IsScalarTower R S D] [IsScalarTower R B D] [Module.Flat R S]
  [AddCommGroup U] [Module R U] [Module B U] [IsScalarTower R B U]
  [AddCommGroup V] [Module S V] [Module D V] [IsScalarTower S D V]
  [Module B V] [IsScalarTower B D V] [Fintype ι]
  {n : ℕ} (a : Fin (n + 1) → R)
  (hGenR : Ideal.ofList (List.ofFn a) = RingHom.ker (algebraMap R B))
  (hB : Function.Surjective (algebraMap R B)) (hRegR : IsWeaklyRegular R (List.ofFn a))
  (hGenS : Ideal.ofList (List.ofFn (algebraMap R S ∘ a)) = RingHom.ker (algebraMap S D))
  (hD : Function.Surjective (algebraMap S D))
  (hRegS : IsWeaklyRegular S (List.ofFn (algebraMap R S ∘ a)))
  (bR : Basis ι B U) (bS : Basis ι D V)

local notation "C" => (B ⊗[R] RingHom.ker (algebraMap R B))
local notation "C'" => (D ⊗[S] RingHom.ker (algebraMap S D))
local notation "qTop" => (n + 1)
local notation "cR" => regularQuotientConormalBasis a hGenR hRegR
local notation "cS" => regularQuotientConormalBasis (algebraMap R S ∘ a) hGenS hRegS
local notation "ExtU" => Ext (ModuleCat.of R U) (ModuleCat.of R R) qTop

/-- With corresponding finite free bases and regular equations, the
normal functional of the extended top Ext class is its exterior dual
coefficient extension on every quotient module vector. -/
theorem extFiniteFreeRegularQuotientTopEquiv_baseChange_dual
    (l : U →ₗ[B] V) (hl : ∀ i, l (bR i) = bS i)
    {f : C →ₗ[B] C'} (hf : IsBaseChange D f) (hF : ∀ i, f ((cR) i) = (cS) i)
    (ξ : ExtU) (x : U) :
    extFiniteFreeRegularQuotientTopEquiv (algebraMap R S ∘ a) hGenS hD hRegS bS
      ((finiteFreeQuotientTopExtFlatBaseChangeIso a hGenR hB hRegR hGenS hD hRegS bR bS).hom
        ((1 : S) ⊗ₜ[R, algebraMap R S] ξ)) (l x) =
      (exteriorCoefficientMap_isBaseChange hf qTop).toDual
        (extFiniteFreeRegularQuotientTopEquiv a hGenR hB hRegR bR ξ x) := by
  let ξS := (finiteFreeQuotientTopExtFlatBaseChangeIso a hGenR hB hRegR hGenS hD hRegS bR bS).hom
    ((1 : S) ⊗ₜ[R, algebraMap R S] ξ)
  let φR := extFiniteFreeRegularQuotientTopEquiv a hGenR hB hRegR bR ξ
  let φS := extFiniteFreeRegularQuotientTopEquiv (algebraMap R S ∘ a) hGenS hD hRegS bS ξS
  let wR := topExteriorBasis cR ()
  let wS := topExteriorBasis cS ()
  let d := (exteriorCoefficientMap_isBaseChange hf qTop).toDual
  have hw : exteriorCoefficientMap (A := D) qTop f wR = wS := by
    simp only [wR, wS, topExteriorBasis_apply, exteriorCoefficientMap_ιMulti]
    exact congrArg (exteriorPower.ιMulti D qTop) (funext hF)
  have he : (φS.restrictScalars B).comp l = d.comp φR := by
    apply bR.ext
    intro i
    apply (topExteriorBasis cS).ext
    rintro ⟨⟩
    change φS (l (bR i)) wS = d (φR (bR i)) wS
    calc
      _ = φS (bS i) wS := congrArg (fun z ↦ φS z wS) (hl i)
      _ = algebraMap B D (φR (bR i) wR) :=
        (congrArg (φS (bS i)) (topExteriorBasis_apply cS)).trans
          ((extFiniteFreeRegularQuotientTopEquiv_baseChange_eval_basis
            a hGenR hB hRegR hGenS hD hRegS bR bS ξ i).trans
              (congrArg (fun z ↦ algebraMap B D (φR (bR i) z)) (topExteriorBasis_apply cR)).symm)
      _ = d (φR (bR i)) (exteriorCoefficientMap (A := D) qTop f wR) :=
        ((exteriorCoefficientMap_isBaseChange hf qTop).toDual_comp_apply (φR (bR i)) wR).symm
      _ = _ := congrArg (d (φR (bR i))) hw
  exact LinearMap.congr_fun he x

end Ext

end QtSelection.Geometry.Canonical
