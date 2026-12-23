import QtSelection.Geometry.Punctual.GraphMatchingChartSections
import QtSelection.Geometry.Character.ClosedImmersionStalkComparison

/-!
# The actual graph ideal on the local rings of a matching chart
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

private def specIsoOfSectionsIso {U : Scheme.{u}} [IsAffine U] {Q : CommRingCat.{u}}
    (e : Γ(U, ⊤) ≅ Q) : Spec Q ≅ U :=
  Scheme.Spec.mapIso e.op ≪≫ U.isoSpec.symm

private theorem specIsoOfSectionsIso_hom_comp {U : Scheme.{u}} [IsAffine U]
    {R Q : CommRingCat.{u}} (f : U ⟶ Spec R) (q : R ⟶ Q) (e : Γ(U, ⊤) ≅ Q)
    (he : (Scheme.ΓSpecIso R).inv ≫ f.appTop ≫ e.hom = q) :
    (specIsoOfSectionsIso e).hom ≫ f = Spec.map q := by
  apply (cancel_mono (Spec R).toSpecΓ).mp
  rw [Category.assoc, Scheme.toSpecΓ_naturality, ← SpecMap_ΓSpecIso_hom]
  change (Spec.map e.hom ≫ U.isoSpec.inv) ≫ U.isoSpec.hom ≫ Spec.map f.appTop =
    Spec.map q ≫ Spec.map (Scheme.ΓSpecIso R).hom
  rw [Category.assoc, Iso.inv_hom_id_assoc, ← Spec.map_comp, ← Spec.map_comp, ← he,
    Iso.hom_inv_id_assoc]

set_option quotPrecheck false
set_option hygiene false
local notation "c" => hilbertChartTriple K D E L R hn hm h
local notation "X" => globalUnionGraphClosure K hn hm h
local notation "j" => Scheme.Hom.imageι (globalUnionGraphMap K hn hm h)
local notation "W" => graphClosureChartIdealSheaf K D E L R hn hm h
local notation "JΓ" => graphClosureChartIdeal K D E L R hn hm h
local notation "Q" => CommRingCat.of (R ⧸ JΓ)
local notation "quot" => CommRingCat.ofHom (Ideal.Quotient.mk JΓ)
local notation "A" => CommRingCat.of R
set_option hygiene true

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] {n m : ℕ}
variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (L : FerrersIndex.{u} (n + m))
variable (R : Type u) [CommRing R] [Algebra K R]
variable [Algebra (CoordinateRing K (ferrersWords D)) R]
variable [Algebra (CoordinateRing K (ferrersWords E)) R]
variable [Algebra (CoordinateRing K (ferrersWords L)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords E)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords L)) R]
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

local instance : Algebra R Γ((W).subscheme, ⊤) :=
  graphClosureChartSectionsAlgebra K D E L R hn hm h

private def affineGraphSectionsIso : Γ((W).subscheme, ⊤) ≅ Q :=
  (graphClosureChartSectionsAlgEquiv K D E L R hn hm h).toRingEquiv.toCommRingCatIso

omit [CharZero K] [IsAlgClosed K] in
private theorem affineGraphSectionsIso_scalar :
    (Scheme.ΓSpecIso A).inv ≫ (W).subschemeι.appTop ≫
      (affineGraphSectionsIso K D E L R hn hm h).hom = quot := by
  apply CommRingCat.hom_ext
  ext r
  exact (graphClosureChartSectionsAlgEquiv K D E L R hn hm h).commutes r

private local instance : IsAffine (W).subscheme :=
  isAffine_of_isAffineHom (W).subschemeι

/-- The pullback of the original graph to the Hilbert chart is the
spectrum of the quotient by its actual affine graph ideal. -/
def graphClosureChartSpecIso : Spec Q ≅ pullback c j :=
  specIsoOfSectionsIso (affineGraphSectionsIso K D E L R hn hm h) ≪≫
    (globalUnionGraphMap K hn hm h).ker.comapIso c

omit [CharZero K] [IsAlgClosed K] in
@[reassoc]
theorem graphClosureChartSpecIso_hom_fst :
    (graphClosureChartSpecIso K D E L R hn hm h).hom ≫ pullback.fst c j = Spec.map quot := by
  rw [graphClosureChartSpecIso, Iso.trans_hom, Category.assoc, Scheme.IdealSheafData.comapIso_hom_fst]
  exact specIsoOfSectionsIso_hom_comp (W).subschemeι quot (affineGraphSectionsIso K D E L R hn hm h)
    (affineGraphSectionsIso_scalar K D E L R hn hm h)

/-- The graph quotient chart maps into the original graph closure. -/
def graphClosureChartToGraph : Spec Q ⟶ X :=
  (graphClosureChartSpecIso K D E L R hn hm h).hom ≫ pullback.snd c j

omit [CharZero K] [IsAlgClosed K] in
theorem graphClosureChartToGraph_isOpenImmersion (cOpen : IsOpenImmersion c) :
    IsOpenImmersion (graphClosureChartToGraph K D E L R hn hm h) := by
  let := cOpen
  unfold graphClosureChartToGraph
  infer_instance

omit [CharZero K] [IsAlgClosed K] in
@[reassoc]
theorem graphClosureChartToGraph_comp :
    graphClosureChartToGraph K D E L R hn hm h ≫ j = Spec.map quot ≫ c := by
  rw [graphClosureChartToGraph, Category.assoc, ← pullback.condition,
    graphClosureChartSpecIso_hom_fst_assoc]

end QtSelection.Geometry.MonomialChart.Atlas
