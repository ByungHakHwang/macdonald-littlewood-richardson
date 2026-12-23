import QtSelection.Geometry.GraphClosedImmersion
import QtSelection.Geometry.GraphClosure

/-!
# A graph closure restricts to the original graph on its open domain
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry

universe u

variable {U X Y S : Scheme.{u}} (i : U ⟶ X) (s : X ⟶ S) (t : Y ⟶ S)

/-- The inverse image of the open domain of definition in the ambient product. -/
def graphDomainMap : pullback (i ≫ s) t ⟶ pullback s t :=
  (pullbackRightPullbackFstIso s t i).inv ≫ pullback.snd i (pullback.fst s t)

instance [IsOpenImmersion i] : IsOpenImmersion (graphDomainMap i s t) := by
  unfold graphDomainMap
  infer_instance

@[reassoc (attr := simp)]
theorem graphDomainMap_fst :
    graphDomainMap i s t ≫ pullback.fst s t = pullback.fst (i ≫ s) t ≫ i := by
  rw [graphDomainMap, Category.assoc, pullbackRightPullbackFstIso_inv_snd_fst]

@[reassoc (attr := simp)]
theorem graphDomainMap_snd :
    graphDomainMap i s t ≫ pullback.snd s t = pullback.snd (i ≫ s) t := by
  rw [graphDomainMap, Category.assoc, pullbackRightPullbackFstIso_inv_snd_snd]

variable (g : U ⟶ Y) (h : i ≫ s = g ≫ t)

/-- The graph copy of the open domain inside the ambient product. -/
def openGraph : U ⟶ pullback s t :=
  pullback.lift i g h

private def graphOnDomain : U ⟶ pullback (i ≫ s) t :=
  pullback.lift (𝟙 U) g (by simpa using h)

theorem graphOnDomain_comp_graphDomainMap :
    graphOnDomain i s t g h ≫ graphDomainMap i s t = openGraph i s t g h := by
  apply pullback.hom_ext
  · rw [Category.assoc, graphDomainMap_fst, graphOnDomain, openGraph,
      pullback.lift_fst_assoc, Category.id_comp, pullback.lift_fst]
  · rw [Category.assoc, graphDomainMap_snd, graphOnDomain, openGraph,
      pullback.lift_snd, pullback.lift_snd]

end QtSelection.Geometry
