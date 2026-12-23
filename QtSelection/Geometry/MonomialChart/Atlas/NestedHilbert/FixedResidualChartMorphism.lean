import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.FixedResidualCharts
import QtSelection.Geometry.AffineFamily.ResidualSublineBaseChange

/-!
# Naturality of the standard affine chart morphisms
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.MonomialChart.Atlas

open AffineFamily
open QuadraticChart (PlaneVar)

universe u

variable {K : Type u} [Field K] {n : ℕ}
variable (G : AffineFamily PlaneVar K (n + 1)) (c : PlaneVar → K)
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable (b : Module.Basis ι K (residualPointSocle G c))
variable {R : Type u} [CommRing R] [Algebra K R]

private theorem fixedResidualPoint_smallerFamily
    (f : {f : Spec (CommRingCat.of R) ⟶ fixedNestedResidualFiber G c //
      f ≫ fixedNestedResidualFiberToBase G c = Spec.algebraMap K R}) :
    (fixedNestedResidualFiber_affinePointEquivSubfamily G c R f).val =
      (fixedNestedResidualFiber_affinePointEquivSubline G c R f).smallerFamily :=
  congrArg Subtype.val
    ((residualSubfamilyEquivSubline _ _).left_inv
      (fixedNestedResidualFiber_affinePointEquivSubfamily G c R f)).symm

set_option backward.isDefEq.respectTransparency false in
/-- Extension of scalars takes the chart point of a homomorphism to the chart
point of its composite. -/
private theorem specMap_comp_chartPoint {A : Type u} [CommRing A] [Algebra K A] (i : ι)
    (u : MvPolynomial {j : ι // j ≠ i} K →ₐ[K] A) (g : A →ₐ[K] R) :
    Spec.map (CommRingCat.ofHom g.toRingHom) ≫
        ((fixedNestedResidualFiberChartPointEquiv G c b A i).symm u).val.val =
      ((fixedNestedResidualFiberChartPointEquiv G c b R i).symm (g.comp u)).val.val := by
  let : Algebra A R := g.toRingHom.toAlgebra
  let : IsScalarTower K A R := IsScalarTower.of_algebraMap_eq' g.comp_algebraMap.symm
  let y := ((fixedNestedResidualFiberChartPointEquiv G c b A i).symm u).val
  let z := ((fixedNestedResidualFiberChartPointEquiv G c b R i).symm (g.comp u)).val
  have hf : (Spec.map (CommRingCat.ofHom g.toRingHom) ≫ y.val) ≫
      fixedNestedResidualFiberToBase G c = Spec.algebraMap K R := by
    rw [Category.assoc, y.property]
    exact spec_algHom_comp_algebraMap g
  let v := ((normalizedVectorEquiv A i).symm fun j ↦ u (MvPolynomial.X j)).val
  have hv : (fun j ↦ algebraMap A R (v j)) =
      ((normalizedVectorEquiv R i).symm fun j ↦ g.comp u (MvPolynomial.X j)).val := by
    funext j
    by_cases h : j = i
    · subst j
      simp [v, normalizedVectorEquiv]
    · simp [v, normalizedVectorEquiv, h, RingHom.algebraMap_toAlgebra]
  have hm : (fixedNestedResidualFiber_affinePointEquivSubline G c R z).line =
      Submodule.span R {fixedResidualSocleCoordinates G c b R (fun j ↦ algebraMap A R (v j))} := by
    rw [hv]
    exact fixedNestedResidualFiberChartPointEquiv_symm_line G c b R i (g.comp u)
  have hFam := ResidualSubline.smallerFamily_baseChange_of_coordinateSpan G c b
    (fixedNestedResidualFiber_affinePointEquivSubline G c A y) _ v
    (fixedNestedResidualFiberChartPointEquiv_symm_line G c b A i u) hm
  have h1 := fixedResidualPoint_smallerFamily G c y
  have h2 := fixedResidualPoint_smallerFamily G c z
  have hNat := fixedNestedResidualFiber_affinePointEquivSubfamily_baseChange_val G c A g y.val
    y.property hf
  have hEq := hNat.trans ((congrArg (fun F : AffineFamily PlaneVar A n ↦
    F.baseChange g.toRingHom) h1).trans (hFam.trans h2.symm))
  exact congrArg Subtype.val ((fixedNestedResidualFiber_affinePointEquivSubfamily G c R).injective
    (Subtype.ext hEq))

/-- Every test point obtained by a polynomial-ring homomorphism is the
pullback of the universal point defining the chart morphism. -/
theorem comp_fixedNestedResidualFiberChartMap (i : ι)
    (g : MvPolynomial {j : ι // j ≠ i} K →ₐ[K] R) :
    Spec.map (CommRingCat.ofHom g.toRingHom) ≫ fixedNestedResidualFiberChartMap G c b i =
      ((fixedNestedResidualFiberChartPointEquiv G c b R i).symm g).val.val :=
  (specMap_comp_chartPoint G c b i (AlgHom.id K _) g).trans (congrArg
    (fun k ↦ ((fixedNestedResidualFiberChartPointEquiv G c b R i).symm k).val.val) g.comp_id)

private def fixedResidualChartAlgHomOfFactor (i : ι)
    (x : Spec (CommRingCat.of R) ⟶ fixedNestedResidualFiber G c)
    (hx : x ≫ fixedNestedResidualFiberToBase G c = Spec.algebraMap K R)
    (p : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (MvPolynomial {j : ι // j ≠ i} K)))
    (hp : p ≫ fixedNestedResidualFiberChartMap G c b i = x) :
    MvPolynomial {j : ι // j ≠ i} K →ₐ[K] R where
  __ := (Spec.preimage p).hom
  commutes' a := by
    have h : p ≫ Spec.algebraMap K (MvPolynomial {j : ι // j ≠ i} K) =
        Spec.algebraMap K R := by
      rw [← fixedNestedResidualFiberChartMap_overBase G c b i,
        ← Category.assoc, hp, hx]
    have e := Spec.map_preimage p
    change Spec.map (CommRingCat.ofHom (Spec.preimage p).hom) = p at e
    rw [← e] at h
    change Spec.map (CommRingCat.ofHom (Spec.preimage p).hom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial {j : ι // j ≠ i} K))) =
      Spec.map (CommRingCat.ofHom (algebraMap K R)) at h
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp] at h
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h)) a

/-- A factor through a standard chart makes the selected coordinate invertible. -/
theorem fixedNestedResidualFiberChartMap_coordinate_of_factor (i : ι)
    (x : Spec (CommRingCat.of R) ⟶ fixedNestedResidualFiber G c)
    (hx : x ≫ fixedNestedResidualFiberToBase G c = Spec.algebraMap K R)
    (p : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (MvPolynomial {j : ι // j ≠ i} K)))
    (hp : p ≫ fixedNestedResidualFiberChartMap G c b i = x) :
      Function.Bijective (lineCoordinate
        ((fixedNestedResidualFiber_affinePointEquivSubline G c R ⟨x, hx⟩).line.comap
          (fixedResidualSocleCoordinates G c b R)) i) := by
  let g := fixedResidualChartAlgHomOfFactor G c b i x hx p hp
  let q := (fixedNestedResidualFiberChartPointEquiv G c b R i).symm g
  have hq : q.val = ⟨x, hx⟩ := by
    apply Subtype.ext
    change ((fixedNestedResidualFiberChartPointEquiv G c b R i).symm g).val.val = x
    rw [← comp_fixedNestedResidualFiberChartMap]
    exact (congrArg (fun k ↦ k ≫ fixedNestedResidualFiberChartMap G c b i)
      (Spec.map_preimage p)).trans hp
  exact hq ▸ q.property

/-- A test point factors uniquely through a standard chart precisely when its
coordinate on the difference line is invertible. -/
theorem fixedNestedResidualFiberChartMap_existsUnique_factor (i : ι)
    (x : Spec (CommRingCat.of R) ⟶ fixedNestedResidualFiber G c)
    (hx : x ≫ fixedNestedResidualFiberToBase G c = Spec.algebraMap K R) :
    (∃! p : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (MvPolynomial {j : ι // j ≠ i} K)),
      p ≫ fixedNestedResidualFiberChartMap G c b i = x) ↔
      Function.Bijective (lineCoordinate
        ((fixedNestedResidualFiber_affinePointEquivSubline G c R ⟨x,hx⟩).line.comap
          (fixedResidualSocleCoordinates G c b R)) i) := by
  let e := fixedNestedResidualFiberChartPointEquiv G c b R i
  have he (p : Spec (CommRingCat.of R) ⟶
      Spec (CommRingCat.of (MvPolynomial {j : ι // j ≠ i} K)))
      (hp : p ≫ fixedNestedResidualFiberChartMap G c b i = x) :
      (e.symm (fixedResidualChartAlgHomOfFactor G c b i x hx p hp)).val.val = x := by
    rw [← comp_fixedNestedResidualFiberChartMap]
    exact (congrArg (fun k ↦ k ≫ fixedNestedResidualFiberChartMap G c b i)
      (Spec.map_preimage p)).trans hp
  constructor
  · rintro ⟨p, hp, _⟩
    exact fixedNestedResidualFiberChartMap_coordinate_of_factor G c b i x hx p hp
  · intro h
    let q : fixedNestedResidualFiberChartPoint G c b R i := ⟨⟨x, hx⟩, h⟩
    let p := Spec.map (CommRingCat.ofHom (e q).toRingHom)
    refine ⟨p, ?_, ?_⟩
    · change Spec.map (CommRingCat.ofHom (e q).toRingHom) ≫
        fixedNestedResidualFiberChartMap G c b i = x
      rw [comp_fixedNestedResidualFiberChartMap]
      exact congrArg (fun t : fixedNestedResidualFiberChartPoint G c b R i ↦ t.val.val)
        (e.symm_apply_apply q)
    · intro p' hp'
      let g' := fixedResidualChartAlgHomOfFactor G c b i x hx p' hp'
      have hq : e.symm g' = q := Subtype.ext (Subtype.ext (he p' hp'))
      have hg : g' = e q := e.symm.injective (hq.trans (e.symm_apply_apply q).symm)
      rw [← Spec.map_preimage p']
      exact congrArg (fun g : MvPolynomial {j : ι // j ≠ i} K →ₐ[K] R ↦
        Spec.map (CommRingCat.ofHom g.toRingHom)) hg

/-- The images of the standard chart morphisms cover the underlying fibre. -/
theorem fixedNestedResidualFiberChartMap_jointlySurjective (y : fixedNestedResidualFiber G c) :
    ∃ i : ι, ∃ z : Spec (CommRingCat.of (MvPolynomial {j : ι // j ≠ i} K)),
      fixedNestedResidualFiberChartMap G c b i z = y := by
  let Y := fixedNestedResidualFiber G c
  let kx := Y.residueField y
  let f : Spec (CommRingCat.of kx) ⟶ Y := Y.fromSpecResidueField y
  let _ : Algebra K kx := (Spec.preimage (f ≫ fixedNestedResidualFiberToBase G c)).hom.toAlgebra
  have hf : f ≫ fixedNestedResidualFiberToBase G c = Spec.algebraMap K kx :=
    (Spec.map_preimage _).symm
  obtain ⟨i, hi⟩ := fixedNestedResidualFiber_exists_chart G c b kx f hf
  let p : fixedNestedResidualFiberChartPoint G c b kx i := ⟨⟨f, hf⟩,hi⟩
  let e := fixedNestedResidualFiberChartPointEquiv G c b kx i
  let g := e p
  have hcomp : Spec.map (CommRingCat.ofHom g.toRingHom) ≫ fixedNestedResidualFiberChartMap G c b i = f := by
    rw [comp_fixedNestedResidualFiberChartMap]
    exact congrArg (fun q : fixedNestedResidualFiberChartPoint G c b kx i ↦ q.val.val)
      (e.symm_apply_apply p)
  let r : Spec (CommRingCat.of kx) := IsLocalRing.closedPoint kx
  refine ⟨i, Spec.map (CommRingCat.ofHom g.toRingHom) r, ?_⟩
  exact (congrArg (fun a : Spec (CommRingCat.of kx) ⟶ Y ↦ a r) hcomp).trans
    (Scheme.fromSpecResidueField_apply y r)

end QtSelection.Geometry.MonomialChart.Atlas
