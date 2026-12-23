import QtSelection.Geometry.AffineFamily
import QtSelection.Geometry.AffineFamily.ResidualSocleBaseChange

/-!
# Residual socles in constant affine families
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.AffineFamily

variable {σ : Type*}

section ResidualPoint

open MvPolynomial

variable {S T : Type*} [CommRing S] [CommRing T] [Algebra S T] {n : ℕ}

/-- The part of the quotient algebra killed by all coordinate differences
from the prescribed point. -/
def idealPointSocle (I : Ideal (MvPolynomial σ S)) (c : σ → S) :
    Submodule S (MvPolynomial σ S ⧸ I) :=
  annihilatorSubmodule S (fun i ↦ Ideal.Quotient.mk I (X i - C (c i)))

/-- The common annihilator at the specified point in the family's quotient. -/
abbrev residualPointSocle (F : AffineFamily σ S n) (c : σ → S) :
    Submodule S (MvPolynomial σ S ⧸ F.ideal) := idealPointSocle F.ideal c

@[simp]
theorem mem_residualPointSocle (F : AffineFamily σ S n) (c : σ → S)
    (z : MvPolynomial σ S ⧸ F.ideal) :
    z ∈ residualPointSocle F c ↔ ∀ i, Ideal.Quotient.mk F.ideal (X i - C (c i)) * z = 0 :=
  mem_annihilatorSubmodule S _ z

private theorem map_point_differences (I : Ideal (MvPolynomial σ S)) (c : σ → S) :
    (fun i ↦ quotientBaseChangeEquiv (S := T) I
      (1 ⊗ₜ[S] Ideal.Quotient.mk I (X i - C (c i)))) =
    fun i ↦ Ideal.Quotient.mk (I.map (MvPolynomial.map (algebraMap S T)))
      (X i - C (algebraMap S T (c i))) := by
  funext i
  rw [quotientBaseChangeEquiv_one_tmul_mk, map_sub, map_X, map_C]

/-- The point socle of a polynomial quotient commutes with flat scalar extension. -/
def idealPointSocleBaseChangeEquiv [Module.Flat S T] [Finite σ]
    (I : Ideal (MvPolynomial σ S)) (c : σ → S) :
    T ⊗[S] idealPointSocle I c ≃ₗ[T]
      idealPointSocle (I.map (MvPolynomial.map (algebraMap S T)))
        (fun i ↦ algebraMap S T (c i)) :=
  annihilatorSubmoduleBaseChangeAlongAlgEquivOfEq S T (quotientBaseChangeEquiv I)
    (fun i ↦ Ideal.Quotient.mk I (X i - C (c i)))
    (fun i ↦ Ideal.Quotient.mk _ (X i - C (algebraMap S T (c i)))) (map_point_differences I c)

@[simp]
theorem idealPointSocleBaseChangeEquiv_tmul [Module.Flat S T] [Finite σ]
    (I : Ideal (MvPolynomial σ S)) (c : σ → S) (r : T) (z : idealPointSocle I c) :
    (idealPointSocleBaseChangeEquiv (T := T) I c (r ⊗ₜ[S] z) :
      MvPolynomial σ T ⧸ I.map (MvPolynomial.map (algebraMap S T))) =
      quotientBaseChangeEquiv (S := T) I (r ⊗ₜ[S] (z : MvPolynomial σ S ⧸ I)) :=
  annihilatorSubmoduleBaseChangeAlongAlgEquivOfEq_tmul S T (quotientBaseChangeEquiv I)
    (fun i ↦ Ideal.Quotient.mk I (X i - C (c i)))
    (fun i ↦ Ideal.Quotient.mk _ (X i - C (algebraMap S T (c i)))) (map_point_differences I c) r z

/-- Scalar extension of the residual socle in the base-changed family. -/
abbrev residualPointSocleBaseChangeEquiv [Module.Flat S T] [Finite σ]
    (F : AffineFamily σ S n) (c : σ → S) :
    T ⊗[S] residualPointSocle F c ≃ₗ[T]
      residualPointSocle (F.baseChange (algebraMap S T)) (fun i ↦ algebraMap S T (c i)) :=
  idealPointSocleBaseChangeEquiv F.ideal c

@[simp]
theorem residualPointSocleBaseChangeEquiv_tmul [Module.Flat S T] [Finite σ]
    (F : AffineFamily σ S n) (c : σ → S) (r : T) (z : residualPointSocle F c) :
    (residualPointSocleBaseChangeEquiv (T := T) F c (r ⊗ₜ[S] z) :
      MvPolynomial σ T ⧸ (F.baseChange (algebraMap S T)).ideal) =
      quotientBaseChangeEquiv (S := T) F.ideal (r ⊗ₜ[S] (z : MvPolynomial σ S ⧸ F.ideal)) :=
  idealPointSocleBaseChangeEquiv_tmul F.ideal c r z

/-- Over a field of coefficients the residual socle in the constant family
admits a linear retraction even over a nonreduced test ring. -/
theorem residualPointSocle_exists_retraction {k : Type*} [Field k] [Algebra k T] [Finite σ]
    (F : AffineFamily σ k n) (c : σ → k) :
    ∃ p : (MvPolynomial σ T ⧸ (F.baseChange (algebraMap k T)).ideal) →ₗ[T]
        residualPointSocle (F.baseChange (algebraMap k T)) (fun i ↦ algebraMap k T (c i)),
      p.comp (residualPointSocle (F.baseChange (algebraMap k T))
        (fun i ↦ algebraMap k T (c i))).subtype = LinearMap.id :=
  annihilatorSubmoduleBaseChange_exists_retraction T (quotientBaseChangeEquiv F.ideal)
    (fun i ↦ Ideal.Quotient.mk F.ideal (X i - C (c i)))
    (fun i ↦ Ideal.Quotient.mk _ (X i - C (algebraMap k T (c i))))
    (map_point_differences F.ideal c)

end ResidualPoint

end QtSelection.Geometry.AffineFamily
