import QtSelection.Algebra.DualPolynomial
import QtSelection.FirstOrder.Diagonal

/-!
# First-order polynomial coefficients

Compatibility names for the dual polynomial maps used by the Macdonald
diagonal specialization.
-/

namespace QtSelection.Macdonald

open FirstOrder MvPolynomial TrivSqZeroExt

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Apply a ring homomorphism to both components of a dual number. -/
abbrev mapDualRingHom (f : R →+* S) : DualNumber R →+* DualNumber S :=
  DualPolynomial.mapDualRingHom f

@[simp] theorem mapDualRingHom_apply (f : R →+* S) (c : DualNumber R) :
    mapDualRingHom f c = parts (f c.fst) (f c.snd) := rfl

variable {σ K : Type*} [CommRing K]

/-- Collect first-order polynomial coefficients in a single dual number. -/
noncomputable abbrev splitDualCoefficients :
    MvPolynomial σ (DualNumber K) →+* DualNumber (MvPolynomial σ K) :=
  DualPolynomial.splitDualCoefficients

@[simp] theorem splitDualCoefficients_C (c : DualNumber K) :
    splitDualCoefficients (σ := σ) (C c) = parts (C c.fst) (C c.snd) :=
  DualPolynomial.splitDualCoefficients_C c

@[simp] theorem splitDualCoefficients_X (i : σ) :
    splitDualCoefficients (X i : MvPolynomial σ (DualNumber K)) = inl (X i) :=
  DualPolynomial.splitDualCoefficients_X i

theorem splitDualCoefficients_fst (p : MvPolynomial σ (DualNumber K)) :
    (splitDualCoefficients p).fst = MvPolynomial.map (fstHom K K K).toRingHom p :=
  DualPolynomial.splitDualCoefficients_fst p

theorem splitDualCoefficients_fst_coeff (p : MvPolynomial σ (DualNumber K)) (d : σ →₀ ℕ) :
    (splitDualCoefficients p).fst.coeff d = (p.coeff d).fst :=
  DualPolynomial.splitDualCoefficients_fst_coeff p d

theorem splitDualCoefficients_snd_coeff (p : MvPolynomial σ (DualNumber K)) (d : σ →₀ ℕ) :
    (splitDualCoefficients p).snd.coeff d = (p.coeff d).snd :=
  DualPolynomial.splitDualCoefficients_snd_coeff p d

theorem splitDualCoefficients_rename {τ : Type*} (f : σ → τ)
    (p : MvPolynomial σ (DualNumber K)) :
    splitDualCoefficients (rename f p) =
      mapDualRingHom (rename f).toRingHom (splitDualCoefficients p) :=
  DualPolynomial.splitDualCoefficients_rename f p

end QtSelection.Macdonald
