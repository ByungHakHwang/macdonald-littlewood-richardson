import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.RingHom.Surjective

/-!
# The localized ideal of an affine closed immersion

At a prime of the quotient, the kernel of the map on local rings is
the extension of the original ideal. The quotient by this local ideal
is the target local algebra, via the actual localization of the map.
-/

noncomputable section

universe u

namespace QtSelection.Geometry

variable {K A B : Type u} [CommRing K] [CommRing A] [CommRing B]
variable [Algebra K A] [Algebra K B]
variable (f : A →ₐ[K] B) (q : Ideal B) [q.IsPrime]

local notation "p" => q.comap f.toRingHom
local notation "Aₚ" => Localization.AtPrime p
local notation "Bₛ" => Localization.AtPrime q
local notation "J" => Ideal.map (algebraMap A Aₚ) (RingHom.ker f.toRingHom)

/-- Localization of the algebra map at a prime of its target. -/
def closedImmersionLocalAlgHom : Aₚ →ₐ[K] Bₛ :=
  Localization.localAlgHom p q f rfl

@[simp] theorem closedImmersionLocalAlgHom_algebraMap (a : A) :
    closedImmersionLocalAlgHom f q (algebraMap A Aₚ a) = algebraMap B Bₛ (f a) :=
  Localization.localRingHom_to_map p q f.toRingHom rfl a

theorem closedImmersionLocalAlgHom_surjective (hf : Function.Surjective f) :
    Function.Surjective (closedImmersionLocalAlgHom f q) :=
  RingHom.surjective_localRingHom_of_surjective f.toRingHom hf q

theorem closedImmersionLocalAlgHom_ker (hf : Function.Surjective f) :
    RingHom.ker (closedImmersionLocalAlgHom f q) = J := by
  have hcompl : Submonoid.map f.toRingHom (Ideal.primeCompl p) = Ideal.primeCompl q :=
    Submonoid.map_comap_eq_of_surjective hf q.primeCompl
  exact IsLocalization.ker_map Bₛ f.toRingHom hcompl

/-- The quotient by the extended defining ideal is the actual local algebra
of the closed subscheme. -/
def closedImmersionLocalQuotientEquiv (hf : Function.Surjective f) :
    (Aₚ ⧸ J) ≃ₐ[K] Bₛ :=
  (Ideal.quotientEquivAlgOfEq K (closedImmersionLocalAlgHom_ker f q hf).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (closedImmersionLocalAlgHom_surjective f q hf))

@[simp] theorem closedImmersionLocalQuotientEquiv_mk (hf : Function.Surjective f) (x : Aₚ) :
    closedImmersionLocalQuotientEquiv f q hf (Ideal.Quotient.mk J x) =
      closedImmersionLocalAlgHom f q x := by
  rw [closedImmersionLocalQuotientEquiv, AlgEquiv.trans_apply,
    Ideal.quotientEquivAlgOfEq_mk, Ideal.quotientKerAlgEquivOfSurjective_mk]

end QtSelection.Geometry
