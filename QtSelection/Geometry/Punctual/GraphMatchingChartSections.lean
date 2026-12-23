import QtSelection.Geometry.Punctual.GraphMatchingSurjection

/-!
# The coefficient algebras of the actual matching and graph charts
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

universe u

set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
set_option hygiene false
local notation "X" => Spec (CommRingCat.of R)
local notation "c" => hilbertChartTriple K D E L R hn hm h
local notation "Z" => pullback c (orderedUnionTripleToAmbient K hn hm h)
local notation "g" => globalUnionGraphMap K hn hm h
local notation "A" => orderedChartFiberRing K D R
local notation "B" => orderedChartFiberRing K E R
local notation "U" => A ⊗[R] B
local notation "e" => Scheme.ΓSpecIso (CommRingCat.of R)
local notation "JΓ" => graphClosureChartIdeal K D E L R hn hm h
set_option hygiene true

variable (K : Type u) [Field K] [CharZero K] {n m : ℕ}
variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (L : FerrersIndex.{u} (n + m))
variable (R : Type u) [CommRing R] [Algebra K R]
variable [Algebra (CoordinateRing K (ferrersWords D)) R]
variable [Algebra (CoordinateRing K (ferrersWords E)) R]
variable [Algebra (CoordinateRing K (ferrersWords L)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords E)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords L)) R]
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

local instance graphChartSectionsInputRing : CommRing U :=
  @Algebra.TensorProduct.instCommRing R A B inferInstance inferInstance inferInstance
    inferInstance inferInstance
local instance graphChartSectionsInputAlgebra : Algebra R U :=
  Algebra.TensorProduct.leftAlgebra (R := R) (S := R) («A» := A) («B» := B)

/-- The scalar algebra of functions on the actual affine matching chart is
induced by its projection to the Hilbert chart. -/
@[instance_reducible]
def orderedMatchingChartSectionsAlgebra : Algebra R Γ(Z, ⊤) :=
  ((e).inv ≫ (pullback.fst c (orderedUnionTripleToAmbient K hn hm h)).appTop).hom.toAlgebra

local instance orderedMatchingChartSectionsAlgebra_instance : Algebra R Γ(Z, ⊤) :=
  orderedMatchingChartSectionsAlgebra K D E L R hn hm h

variable [IsAlgClosed K]

/-- The ideal sheaf of the actual graph closure restricted to the Hilbert chart. -/
abbrev graphClosureChartIdealSheaf : (X).IdealSheafData := (g).ker.comap c

local notation "W" => graphClosureChartIdealSheaf K D E L R hn hm h

/-- The scalar algebra of functions on the closed subscheme cut out by the
actual graph closure ideal on the affine chart. -/
@[instance_reducible]
def graphClosureChartSectionsAlgebra : Algebra R Γ((W).subscheme, ⊤) :=
  ((e).inv ≫ (W).subschemeι.appTop).hom.toAlgebra

local instance graphClosureChartSectionsAlgebra_instance : Algebra R Γ((W).subscheme, ⊤) :=
  graphClosureChartSectionsAlgebra K D E L R hn hm h

/-- Sections of the actual graph closure on the chart are the graph quotient
of the coefficient ring, compatibly with the chart scalar map. -/
def graphClosureChartSectionsAlgEquiv : Γ((W).subscheme, ⊤) ≃ₐ[R] (R ⧸ JΓ) := by
  let T : (X).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let J₀ := (W).ideal T
  let ε := (e).commRingCatIsoToRingEquiv
  have hJ : JΓ = J₀.map ε.toRingHom := by
    change J₀.comap ε.symm.toRingHom = J₀.map ε.toRingHom
    exact Ideal.comap_symm ε
  let q := Ideal.quotientEquiv J₀ JΓ ε hJ
  let ξ := (W).subschemeObjIso T
  refine { __ := ξ.commRingCatIsoToRingEquiv.trans q, commutes' := ?_ }
  intro r
  have hSc := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom ((W).subschemeι_app T)) ((e).inv r)
  change (W).subschemeι.appTop ((e).inv r) = ξ.inv (Ideal.Quotient.mk J₀ ((e).inv r)) at hSc
  change q (ξ.hom ((W).subschemeι.appTop ((e).inv r))) = Ideal.Quotient.mk JΓ r
  rw [hSc]
  have hIso (x : Γ(X, ⊤) ⧸ J₀) : ξ.hom (ξ.inv x) = x :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom ξ.inv_hom_id) x
  rw [hIso, Ideal.quotientEquiv_mk]
  change (Ideal.Quotient.mk JΓ) (ε (ε.symm r)) = _
  rw [RingEquiv.apply_symm_apply]

end QtSelection.Geometry.MonomialChart.Atlas
