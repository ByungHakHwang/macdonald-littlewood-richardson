import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Transport of components in an affine product decomposition

The basic open of a component idempotent is the spectral image of its
projection. Transport of these opens therefore transports the idempotents,
which control the support of vectors in the product decomposition.
-/

noncomputable section

namespace QtSelection.Geometry

variable {K A I : Type*} [CommRing K] [CommRing A] [Algebra K A]
  {B : I → Type*} [∀ i, CommRing (B i)] [∀ i, Algebra K (B i)]

/-- The component map of a product algebra decomposition. -/
def productComponentAlgHom (e : A ≃ₐ[K] (∀ i, B i)) (i : I) : A →ₐ[K] B i :=
  (Pi.evalAlgHom K B i).comp e.toAlgHom

@[simp]
theorem productComponentAlgHom_apply (e : A ≃ₐ[K] (∀ i, B i)) (i : I) (a : A) :
    productComponentAlgHom e i a = e a i := rfl

variable [DecidableEq I]

/-- The idempotent corresponding to one factor in a product algebra decomposition. -/
def productComponentIdempotent (e : A ≃ₐ[K] (∀ i, B i)) (i : I) : A :=
  e.symm (Pi.single i 1)

theorem productComponentIdempotent_isIdempotent (e : A ≃ₐ[K] (∀ i, B i)) (i : I) :
    IsIdempotentElem (productComponentIdempotent e i) := by
  rw [IsIdempotentElem, productComponentIdempotent, ← map_mul, ← Pi.single_mul, one_mul]

/-- The spectral image of projection to a product factor is the basic open
cut out by the corresponding component idempotent. -/
theorem productComponentAlgHom_comap_range (e : A ≃ₐ[K] (∀ i, B i)) (i : I) :
    Set.range (PrimeSpectrum.comap (productComponentAlgHom e i).toRingHom) =
      (PrimeSpectrum.basicOpen (productComponentIdempotent e i) : Set (PrimeSpectrum A)) := by
  let E := (PrimeSpectrum.comapEquiv e.toRingEquiv).toEquiv
  have hRange : Set.range (PrimeSpectrum.comap (Pi.evalRingHom B i)) =
      (PrimeSpectrum.basicOpen (Pi.single i (1 : B i)) : Set (PrimeSpectrum (∀ i, B i))) := by
    simpa only [PrimeSpectrum.basicOpen_one, TopologicalSpace.Opens.coe_top, Set.image_univ] using
      PrimeSpectrum.comap_evalRingHom_basicOpen i (1 : B i)
  change Set.range (E.symm ∘ PrimeSpectrum.comap (Pi.evalRingHom B i)) =
    E ⁻¹' (PrimeSpectrum.basicOpen (Pi.single i (1 : B i)) : Set (PrimeSpectrum (∀ i, B i)))
  rw [Set.range_comp, hRange, Equiv.image_symm_eq_preimage]

/-- An endomorphism whose spectral preimage takes one component to another
sends the first component's idempotent to the second. -/
theorem productComponentIdempotent_map_of_preimage (e : A ≃ₐ[K] (∀ i, B i))
    (r : A →ₐ[K] A) (i j : I)
    (hPreimage : PrimeSpectrum.comap r.toRingHom ⁻¹'
        Set.range (PrimeSpectrum.comap (productComponentAlgHom e i).toRingHom) =
      Set.range (PrimeSpectrum.comap (productComponentAlgHom e j).toRingHom)) :
    r (productComponentIdempotent e i) = productComponentIdempotent e j := by
  have hIdem : IsIdempotentElem (r (productComponentIdempotent e i)) := by
    rw [IsIdempotentElem, ← map_mul, (productComponentIdempotent_isIdempotent e i).eq]
  let x : {a : A // IsIdempotentElem a} := ⟨_, hIdem⟩
  let y : {a : A // IsIdempotentElem a} := ⟨_, productComponentIdempotent_isIdempotent e j⟩
  have hClopen : PrimeSpectrum.isIdempotentElemEquivClopens x =
      PrimeSpectrum.isIdempotentElemEquivClopens y := by
    apply SetLike.coe_injective
    rw [PrimeSpectrum.coe_isIdempotentElemEquivClopens_apply,
      PrimeSpectrum.coe_isIdempotentElemEquivClopens_apply]
    rw [productComponentAlgHom_comap_range, productComponentAlgHom_comap_range] at hPreimage
    exact hPreimage
  exact congrArg Subtype.val (PrimeSpectrum.isIdempotentElemEquivClopens.injective hClopen)

/-- A vector supported on a component can only map to the component picked
out by the spectral preimage. -/
theorem productEquiv_component_eq_zero_of_preimage (e : A ≃ₐ[K] (∀ i, B i))
    (r : A →ₐ[K] A) (i j k : I)
    (hPreimage : PrimeSpectrum.comap r.toRingHom ⁻¹'
        Set.range (PrimeSpectrum.comap (productComponentAlgHom e i).toRingHom) =
      Set.range (PrimeSpectrum.comap (productComponentAlgHom e j).toRingHom))
    (hkj : k ≠ j) (x : B i) : e (r (e.symm (Pi.single i x))) k = 0 := by
  have hSupport : productComponentIdempotent e i * e.symm (Pi.single i x) =
      e.symm (Pi.single i x) := by
    rw [productComponentIdempotent, ← map_mul, ← Pi.single_mul, one_mul]
  calc
    _ = e (r (productComponentIdempotent e i * e.symm (Pi.single i x))) k := by rw [hSupport]
    _ = e (r (productComponentIdempotent e i)) k * e (r (e.symm (Pi.single i x))) k := by
      simp only [map_mul, Pi.mul_apply]
    _ = 0 := by
      rw [productComponentIdempotent_map_of_preimage e r i j hPreimage,
        productComponentIdempotent, e.apply_symm_apply, Pi.single_eq_of_ne hkj, zero_mul]

end QtSelection.Geometry
