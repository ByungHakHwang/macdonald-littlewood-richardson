import QtSelection.Geometry.MonomialChart.Atlas.UnionGraph.GlobalClosure

/-!
# Induced maps of schematic union graph closures

A compatible map of disjoint union graphs and their ambient schemes
induces a map of the scheme-theoretic closures. We first construct the
map for an arbitrary commutative square of schemes.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.Replication

universe u

section SchemeTheoreticImage

variable {U U' X X' : Scheme.{u}} (j : U ⟶ X) (j' : U' ⟶ X') (d : U ⟶ U') (a : X ⟶ X')
  (h : j ≫ a = d ≫ j')

/-- A commutative square of scheme morphisms induces a map of schematic images. -/
def mapSchemeTheoreticImage : j.image ⟶ j'.image :=
  IsClosedImmersion.lift j'.imageι (j.imageι ≫ a) (by
    change j'.ker.subschemeι.ker ≤ j.ker.map a
    rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.IdealSheafData.map_ker, h]
    exact d.le_ker_comp j')

/-- The induced map lies over the map of ambient schemes. -/
@[reassoc (attr := simp)]
theorem mapSchemeTheoreticImage_imageι :
    mapSchemeTheoreticImage j j' d a h ≫ j'.imageι = j.imageι ≫ a :=
  IsClosedImmersion.lift_fac _ _ _

/-- The induced map restricts to the given square on the source schemes. -/
@[reassoc (attr := simp)]
theorem toImage_mapSchemeTheoreticImage :
    j.toImage ≫ mapSchemeTheoreticImage j j' d a h = d ≫ j'.toImage := by
  apply (cancel_mono j'.imageι).mp
  simpa only [Category.assoc, mapSchemeTheoreticImage_imageι, Scheme.Hom.toImage_imageι_assoc,
    Scheme.Hom.toImage_imageι] using h

end SchemeTheoreticImage

section GlobalUnionGraph

open MonomialChart.Atlas

variable {S T : Type u} [CommRing S] [CommRing T] {n m n' m' : ℕ}
  {hn : 0 < n} {hm : 0 < m} {h : 0 < n + m}
  {hn' : 0 < n'} {hm' : 0 < m'} {h' : 0 < n' + m'}
  (d : (disjointPairOpen S hn hm : Scheme) ⟶ (disjointPairOpen T hn' hm' : Scheme))
  (a : unionGraphAmbient S hn hm h ⟶ unionGraphAmbient T hn' hm' h')
  (w : globalUnionGraphMap S hn hm h ≫ a = d ≫ globalUnionGraphMap T hn' hm' h')

/-- A map on disjoint union graphs and their ambient triples induces a map
of the actual global union graph closures. -/
def mapGlobalUnionGraphClosure :
    globalUnionGraphClosure S hn hm h ⟶ globalUnionGraphClosure T hn' hm' h' :=
  mapSchemeTheoreticImage _ _ d a w

@[reassoc (attr := simp)]
theorem mapGlobalUnionGraphClosure_imageι :
    mapGlobalUnionGraphClosure d a w ≫ (globalUnionGraphMap T hn' hm' h').imageι =
      (globalUnionGraphMap S hn hm h).imageι ≫ a :=
  mapSchemeTheoreticImage_imageι _ _ d a w

@[reassoc (attr := simp)]
theorem toImage_mapGlobalUnionGraphClosure :
    (globalUnionGraphMap S hn hm h).toImage ≫ mapGlobalUnionGraphClosure d a w =
      d ≫ (globalUnionGraphMap T hn' hm' h').toImage :=
  toImage_mapSchemeTheoreticImage _ _ d a w

end GlobalUnionGraph

end QtSelection.Geometry.Replication
