import QtSelection.Geometry.Punctual.KernelPrincipalDetection
import QtSelection.Geometry.Punctual.LocalizedDisjointSignKernel
import QtSelection.Geometry.Punctual.OrderedTripleHilbertChart

/-!
# The graph closure ideal tested on disjoint principal opens
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable QuadraticChart AffineFamily

universe u v

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

set_option hygiene false
local notation "D₀" => CoordinateRing K (ferrersWords D)
local notation "E₀" => CoordinateRing K (ferrersWords E)
local notation "F" => (chartAffineFamily (IsScalarTower.toAlgHom K D₀ R) (by simp) : AffineFamily PlaneVar R n)
local notation "G" => (chartAffineFamily (IsScalarTower.toAlgHom K E₀ R) (by simp) : AffineFamily PlaneVar R m)
local notation "X" => Spec (CommRingCat.of R)
local notation "A" => orderedChartFiberRing K D R
local notation "B" => orderedChartFiberRing K E R
local notation "c" => hilbertChartTriple K D E L R hn hm h
local notation "P" => pullback.fst (inputPairToBase K hn hm) (ferrersToBase K h)
local notation "graph" => globalUnionGraphMap K hn hm h
local notation "Y" => disjointPairOpen K hn hm
local notation "B₀" => {s : R | (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum R)) ⊆ disjointLocus F G}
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

local instance disjointGraphPrincipalInputRing : CommRing (A ⊗[R] B) :=
  @Algebra.TensorProduct.instCommRing R A B inferInstance inferInstance inferInstance
    inferInstance inferInstance

omit [CharZero K] [IsAlgClosed K] in
/-- The disjoint input locus restricts to coprimality of the affine chart families. -/
theorem hilbertChartTriple_preimage_disjointPairOpen : (c ≫ P) ⁻¹ᵁ Y = disjointOpen F G := by
  rw [hilbertChartTriple_eq_familyTriplePoint, familyTriplePoint_fst]
  have hPair : familyInputPair («S» := K) hn hm F G = familyPairToFerrers («S» := K) hn hm F G := by
    apply pullback.hom_ext
    · rw [familyInputPair_fst, familyPairToFerrers_fst]
    · rw [familyInputPair_snd, familyPairToFerrers_snd]
  rw [hPair, familyPairToFerrers_preimage_disjointPairOpen]

omit [CharZero K] [IsAlgClosed K] in
/-- Every disjoint point in an affine chart is on a principal open of disjoint families. -/
theorem exists_disjointBasicOpen_mem {x : X} (hx : x ∈ disjointOpen F G) :
    ∃ s ∈ B₀, x ∈ PrimeSpectrum.basicOpen s := by
  obtain ⟨i, z, hz⟩ := (disjointPrincipalCover F G).exists_eq ⟨x, hx⟩
  refine ⟨i.val, i.property, ?_⟩
  have hEq : principalMap i.val z = x := by
    rw [← disjointPrincipal_comp F G i, Scheme.Hom.comp_apply]
    exact congrArg Subtype.val hz
  rw [← principalMap_opensRange i.val]
  exact ⟨z, hEq⟩

/-- Ring equivalences preserve membership in the transported ideal. -/
theorem mem_map_ringEquiv_iff {A₀ B₁ : Type*} [CommRing A₀] [CommRing B₁]
    (e : A₀ ≃+* B₁) (J : Ideal A₀) (r : A₀) : e r ∈ J.map e.toRingHom ↔ r ∈ J := by
  have h : J.map e.toRingHom = J.comap e.symm.toRingHom := (Ideal.comap_symm e).symm
  rw [h]
  change e.symm (e r) ∈ J ↔ r ∈ J
  rw [e.symm_apply_apply]

omit [CharZero K] [IsAlgClosed K] in
/-- Local descriptions of the actual graph kernel on the disjoint principal
opens detect membership in its restriction to the ambient chart. -/
theorem graphClosure_chart_ideal_mem_iff_disjointLocalizations (cOpen : IsOpenImmersion c) (J : Ideal R)
    (hLocal : ∀ s : DisjointBasic F G,
      (graph).ker.comap (principalMap s.val ≫ c) =
        Scheme.IdealSheafData.ofIdealTop
          ((J.map (algebraMap R (Localization.Away s.val))).map
            (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away s.val))).inv.hom))
    (r : R) :
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv r ∈
      ((graph).ker.comap c).ideal ⟨⊤, isAffineOpen_top _⟩ ↔
      ∀ s ∈ B₀, algebraMap R (Localization.Away s) r ∈ J.map (algebraMap R (Localization.Away s)) := by
  let f := pullback.fst c graph
  let g := pullback.snd c graph
  let : QuasiCompact f := MorphismProperty.pullback_fst _ _ inferInstance
  have hKer : f.ker = (graph).ker.comap c := by
    apply Scheme.IdealSheafData.ext
    funext W
    rw [@Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion _ _ (graph).ker c cOpen W]
    exact @Scheme.ker_ideal_of_isPullback_of_isOpenImmersion _ _ _ _ graph f g c cOpen _
      (IsPullback.of_hasPullback c graph) W
  have hCover (x : (pullback c graph : Scheme.{u})) : ∃ s ∈ B₀, f x ∈ PrimeSpectrum.basicOpen s := by
    apply exists_disjointBasicOpen_mem K D E R
    rw [← hilbertChartTriple_preimage_disjointPairOpen K D E L R hn hm h]
    change (f ≫ c ≫ P) x ∈ Y
    rw [← Category.assoc, pullback.condition, Category.assoc, globalUnionGraphMap_fst]
    exact (g x).property
  rw [← hKer, mem_ker_idealTop_iff_principal_cover f B₀ hCover]
  apply forall_congr'
  intro s
  apply imp_congr_right
  intro hs
  let sr : DisjointBasic F G := ⟨s, hs⟩
  change (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away sr.val))).inv
      (algebraMap R (Localization.Away sr.val) r) ∈
    ((f.ker).comap (principalMap sr.val)).ideal ⟨⊤, isAffineOpen_top _⟩ ↔ _
  rw [hKer, ← Scheme.IdealSheafData.comap_comp, hLocal sr]
  let Xs := Spec (CommRingCat.of (Localization.Away s))
  have ofIdealTop_top (J : Ideal Γ(Xs, ⊤)) :
      (Scheme.IdealSheafData.ofIdealTop J).ideal ⟨⊤, isAffineOpen_top _⟩ = J :=
    Scheme.IdealSheafData.equivOfIsAffine.apply_symm_apply J
  rw [ofIdealTop_top]
  let eqv := (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away s))).symm.commRingCatIsoToRingEquiv
  exact mem_map_ringEquiv_iff eqv _ _

end QtSelection.Geometry.MonomialChart.Atlas
