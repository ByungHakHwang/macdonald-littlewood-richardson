import QtSelection.Geometry.Canonical.AffineTopExtCotangent

/-!
# The top Ext determinant comparison on native stalks
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian RingTheory.Sequence
open CochainComplex HomologicalComplex
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u


variable {X : Scheme.{u}} (x : X) {S E T Q ι : Type u} [CommRing S]
  [Algebra (X.presheaf.stalk x) S]
  [AddCommGroup E] [Module (X.presheaf.stalk x) E] [Module S E]
  [IsScalarTower (X.presheaf.stalk x) S E] [SMulCommClass S (X.presheaf.stalk x) E]
  [AddCommGroup T] [Module S T] [AddCommGroup Q] [Module S Q] [Fintype ι]
  {k s : ℕ}

variable (a : Fin (k + 1) → X.presheaf.stalk x)
  (hGen : Ideal.ofList (List.ofFn a) = RingHom.ker (algebraMap (X.presheaf.stalk x) S))
  (hS : Function.Surjective (algebraMap (X.presheaf.stalk x) S))
  (hReg : IsWeaklyRegular (X.presheaf.stalk x) (List.ofFn a))
  (b : Module.Basis ι S E)

end QtSelection.Geometry.Canonical
