import QtSelection.Geometry.Canonical.ModuleMorphismGluing

/-!
# Section isomorphisms induced by module isomorphisms on an open subscheme
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.Canonical

universe u


variable {X : Scheme.{u}} {M N : X.Modules} (U : X.Opens)
  (e : M.restrict U.ι ≅ N.restrict U.ι)

private def moduleIsoOver :
    M.over U ≅ N.over U :=
  (Scheme.Modules.overEquiv U).functor.preimageIso
    ((Scheme.Modules.overFunctorEquiv U).app M ≪≫ e ≪≫
      (Scheme.Modules.overFunctorEquiv U).symm.app N)

/-- An isomorphism of modules on an open subscheme induces an
isomorphism of the ambient section modules on each smaller open. -/
def moduleIsoOnOpen {V : X.Opens} (h : V ≤ U) :
    M.val.obj (op V) ≅ N.val.obj (op V) :=
  (SheafOfModules.evaluation (X.ringCatSheaf.over U) (op (Over.mk (homOfLE h)))).mapIso
    (moduleIsoOver U e)

@[simp]
theorem moduleIsoOnOpen_hom {V : X.Opens} (h : V ≤ U) :
    (moduleIsoOnOpen U e h).hom = moduleMorphismOnOpen U e.hom h := rfl

@[simp]
theorem moduleIsoOnOpen_inv {V : X.Opens} (h : V ≤ U) :
    (moduleIsoOnOpen U e h).inv = moduleMorphismOnOpen U e.inv h := by
  change (moduleIsoOnOpen U e.symm h).hom = _
  exact moduleIsoOnOpen_hom U e.symm h

end QtSelection.Geometry.Canonical
