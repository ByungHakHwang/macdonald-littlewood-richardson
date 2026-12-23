import Mathlib.RingTheory.RingHom.StandardSmooth

/-!
# Reducedness over an integral domain

An étale algebra over a domain embeds into its generic fibre by flatness.
The generic fibre is unramified over a field and hence reduced. Applying
the standard smooth factorization through a polynomial ring gives
reducedness for standard smooth algebras over a domain.
-/

open scoped TensorProduct

namespace QtSelection

/-- An étale algebra over an integral domain is reduced. -/
theorem isReduced_of_etale_over_domain (A B : Type*) [CommRing A] [IsDomain A]
    [CommRing B] [Algebra A B] [Algebra.Etale A B] : IsReduced B := by
  let F := FractionRing A
  let _ : IsReduced (F ⊗[A] B) :=
    Algebra.FormallyUnramified.isReduced_of_field F (F ⊗[A] B)
  exact isReduced_of_injective (Algebra.TensorProduct.includeRight (R := A) (A := F) (B := B))
    (Module.Flat.tensorProduct_mk_injective (R := A) (S := F) (M := B))

/-- A standard smooth algebra over an integral domain is reduced. -/
theorem isReduced_of_isStandardSmooth (A B : Type*) [CommRing A] [IsDomain A]
    [CommRing B] [Algebra A B] [Algebra.IsStandardSmooth A B] : IsReduced B := by
  have hSmooth : (algebraMap A B).IsStandardSmooth :=
    RingHom.isStandardSmooth_algebraMap.mpr inferInstance
  obtain ⟨n, g, _, hEtale⟩ := hSmooth.exists_etale_mvPolynomial
  let P := MvPolynomial (Fin n) A
  let _ : Algebra P B := g.toAlgebra
  let _ : Algebra.Etale P B := hEtale
  exact isReduced_of_etale_over_domain P B

end QtSelection
