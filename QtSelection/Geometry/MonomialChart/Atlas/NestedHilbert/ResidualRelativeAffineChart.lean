import QtSelection.Geometry.AffineFamily.ResidualSublineAffineChart
import QtSelection.Geometry.AffineFamily.ResidualSublineBaseChange
import QtSelection.Geometry.AffineFamily.ProjectiveLineChartLocus
import QtSelection.Geometry.Replication.AffineFactorIsomorphism
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ResidualFiberBaseChange

/-!
# Relative affine charts of the residual nested incidence

Fix a larger affine family and residual point over a coefficient ring.
A choice of linear functional on the larger quotient gives the chart in
which it trivializes the residual line.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open scoped TensorProduct

namespace QtSelection.Geometry.AffineFamily

set_option backward.isDefEq.respectTransparency false

variable {K R T σ ι : Type*} [CommRing K] [CommRing R] [CommRing T] [Algebra K R] [Algebra K T]
  [Fintype ι] {n : ℕ}

private theorem smallerIdeal_eq_sup_span_of_line {c : σ → R} {G : AffineFamily σ R (n + 1)}
    (L : ResidualSubline G c) (p : MvPolynomial σ R)
    (h : L.line = Submodule.span R {Ideal.Quotient.mk G.ideal p}) :
    L.smallerIdeal = G.ideal ⊔ Ideal.span {p} := by
  apply le_antisymm
  · intro q hq
    rw [L.mem_smallerIdeal, h] at hq
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hq
    have hd : q - C a * p ∈ G.ideal := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub, map_mul]
      let Q := MvPolynomial σ R ⧸ G.ideal
      have hh : a • Ideal.Quotient.mk G.ideal p = Ideal.Quotient.mk G.ideal (C a) *
          Ideal.Quotient.mk G.ideal p :=
        @Algebra.smul_def R Q _ _ _ a (Ideal.Quotient.mk G.ideal p)
      rw [← hh, ha, sub_self]
    have hm : C a * p ∈ Ideal.span ({p} : Set (MvPolynomial σ R)) :=
      Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
    exact Submodule.mem_sup.mpr ⟨_, hd, _, hm, sub_add_cancel q (C a * p)⟩
  · apply sup_le L.le_smallerIdeal
    apply Ideal.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    apply (L.mem_smallerIdeal p).2
    rw [h]
    exact Submodule.mem_span_singleton_self _

variable (G : AffineFamily σ K (n + 1)) (c : σ → K)
  (b : Module.Basis ι K (MvPolynomial σ K ⧸ G.ideal))
  (ℓ : (MvPolynomial σ K ⧸ G.ideal) →ₗ[K] K)

local notation "G_R" => G.baseChange (algebraMap K R)
local notation "G_T" => G.baseChange (algebraMap K T)
local notation "A" => ResidualSublineAffineRing G c b ℓ
local notation "L" => residualSublineAffineChartPointEquiv G c b ℓ

/-- The family classified by a relative-chart point commutes with
arbitrary coefficient extensions. -/
theorem residualSublineAffineChartPointEquiv_baseChange_smallerFamily (f : R →ₐ[K] T)
    (g : A →ₐ[K] R) :
    (((L T).symm (f.comp g)).val.smallerFamily) =
      (((L R).symm g).val.smallerFamily).baseChange f.toRingHom := by
  let W := ((L R).symm g).val
  let Z := ((L T).symm (f.comp g)).val
  let v := (residualSublineChartBasis G b R).equivFun.symm (fun i ↦ g (Ideal.Quotient.mk _ (X i)))
  have hv : W.line = Submodule.span R {v} :=
    residualSublineAffineChartPointEquiv_symm_line G c b ℓ R g
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective v
  have hw := smallerIdeal_eq_sup_span_of_line W p (hv.trans (congrArg (fun x ↦ Submodule.span R {x}) hp.symm))
  have hz : Z.line = Submodule.span T {Ideal.Quotient.mk (AffineFamily.ideal G_T) (MvPolynomial.map f.toRingHom p)} :=
    (residualSublineAffineChartPointEquiv_symm_line G c b ℓ T (f.comp g)).trans (by
      let vt := (residualSublineChartBasis G b T).equivFun.symm
        (fun i ↦ f (g (Ideal.Quotient.mk _ (X i))))
      change Submodule.span T {vt} = _
      have hvt : vt = residualSublineChartCoefficientMap G f v :=
        (residualSublineChartCoefficientMap_coordinates G b f
          (fun i ↦ g (Ideal.Quotient.mk _ (X i)))).symm
      rw [hvt, ← hp, residualSublineChartCoefficientMap_mk])
  have hZ := smallerIdeal_eq_sup_span_of_line Z (MvPolynomial.map f.toRingHom p) hz
  apply AffineFamily.ext
  change Z.smallerIdeal = Ideal.map (MvPolynomial.map f.toRingHom) W.smallerIdeal
  rw [hw, hZ, Ideal.map_sup, Ideal.map_span, Set.image_singleton]
  congr 1
  change (AffineFamily.ideal G_T) = ((G_R).baseChange f.toRingHom).ideal
  rw [baseChange_comp]
  exact congrArg (fun h : K →+* T ↦ (G.baseChange h).ideal) f.comp_algebraMap.symm

/-- The embedded residual line is the span of the coefficient-map image
when the smaller family is extended. -/
theorem residualSubline_line_baseChange_of_smallerFamily_eq
    (f : R →ₐ[K] T)
    (W : ResidualSubline (G.baseChange (algebraMap K R)) (fun s ↦ algebraMap K R (c s)))
    (Z : ResidualSubline (G.baseChange (algebraMap K T)) (fun s ↦ algebraMap K T (c s)))
    (hZ : W.smallerFamily.baseChange f.toRingHom = Z.smallerFamily) :
    Z.line = Submodule.span T (residualSublineChartCoefficientMap G f ''
      (W.line : Set (MvPolynomial σ R ⧸ (AffineFamily.ideal G_R)))) := by
  let _ : Algebra R T := f.toRingHom.toAlgebra
  let J := (G_R).baseChange f.toRingHom
  let F := W.smallerFamily.baseChange f.toRingHom
  let hF : J.ideal ≤ F.ideal := baseChange_ideal_le _ _ W.le_smallerIdeal _
  have hJ : J.ideal = (AffineFamily.ideal G_T) := by
    change ((G_R).baseChange f.toRingHom).ideal = (AffineFamily.ideal G_T)
    rw [baseChange_comp]
    exact congrArg (fun r : K →+* T ↦ (G.baseChange r).ideal) f.comp_algebraMap
  let q := quotientBaseChangeEquiv (S := T) (AffineFamily.ideal G_R)
  let e := Ideal.quotientEquivAlgOfEq T hJ
  have he (z : MvPolynomial σ R ⧸ (AffineFamily.ideal G_R)) :
      e (q (1 ⊗ₜ[R] z)) = residualSublineChartCoefficientMap G f z := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [residualSublineChartCoefficientMap_mk]
    change e (quotientBaseChangeEquiv (S := T) (AffineFamily.ideal G_R)
        (1 ⊗ₜ[R] Ideal.Quotient.mk (AffineFamily.ideal G_R) p)) = _
    rw [quotientBaseChangeEquiv_one_tmul_mk]
    exact Ideal.quotientEquivAlgOfEq_mk T hJ _
  have hker : (containmentKernel F J hF).map e.toLinearMap = Z.line := by
    apply (Submodule.comap_injective_of_surjective (f := e.toLinearMap) e.surjective)
    rw [Submodule.comap_map_eq_of_injective e.injective]
    ext z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [Submodule.mem_comap]
    change Ideal.Quotient.mk J.ideal p ∈ containmentKernel F J hF ↔
      e (Ideal.Quotient.mk J.ideal p) ∈ Z.line
    rw [show e (Ideal.Quotient.mk J.ideal p) = _ from Ideal.quotientEquivAlgOfEq_mk T hJ p,
      ← Z.mem_smallerIdeal, LinearMap.mem_ker]
    change containmentQuotient F J hF (Ideal.Quotient.mk J.ideal p) = 0 ↔
      p ∈ Z.smallerFamily.ideal
    rw [containmentQuotient_mk, Ideal.Quotient.eq_zero_iff_mem, show F = Z.smallerFamily from hZ]
  have hK := containmentKernel_baseChange_eq_range T W.smallerFamily G_R W.le_smallerIdeal
  change containmentKernel F J hF = _ at hK
  rw [← hker, hK, LinearMap.range_comp]
  change (((containmentKernel W.smallerFamily G_R W.le_smallerIdeal).baseChange T).map
    q.toLinearMap).map e.toLinearMap = _
  rw [W.containmentKernel_smallerFamily, Submodule.baseChange_eq_span, Submodule.map_span,
    Submodule.map_span]
  apply congrArg (Submodule.span T)
  ext x
  constructor
  · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
    exact ⟨z, hz, (he z).symm⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, he z⟩

end QtSelection.Geometry.AffineFamily

namespace QtSelection.Geometry.MonomialChart.Atlas

open AffineFamily
open QuadraticChart (PlaneVar)

universe u

set_option backward.isDefEq.respectTransparency false

variable {K : Type u} [CommRing K] {n : ℕ}
variable (G : AffineFamily PlaneVar K (n + 1)) (c : PlaneVar → K)
  {ι : Type u} [Fintype ι]
  (b : Module.Basis ι K (MvPolynomial PlaneVar K ⧸ G.ideal))
  (ℓ : (MvPolynomial PlaneVar K ⧸ G.ideal) →ₗ[K] K)

local notation "Y" => fixedNestedResidualFiber G c
local notation "π" => fixedNestedResidualFiberToBase G c
local notation "A" => ResidualSublineAffineRing G c b ℓ

variable (R : Type u) [CommRing R] [Algebra K R]

/-- Affine points on which the chosen functional trivializes the residual line. -/
def relativeResidualChartPoint :=
  {x : {x : Spec (CommRingCat.of R) ⟶ Y // x ≫ π = Spec.algebraMap K R} //
    Function.Bijective ((residualSublineChartFunctional G b ℓ R).comp
      (fixedNestedResidualFiber_affinePointEquivSubline G c R x).line.subtype)}

/-- The affine chart represents exactly the residual lines trivialized by its functional. -/
def relativeResidualChartPointEquiv : relativeResidualChartPoint G c b ℓ R ≃ (A →ₐ[K] R) :=
  ((fixedNestedResidualFiber_affinePointEquivSubline G c R).subtypeEquiv
    (fun _ ↦ Iff.rfl)).trans (residualSublineAffineChartPointEquiv G c b ℓ R)

private theorem relativeResidualChartPointEquiv_symm_subline (g : A →ₐ[K] R) :
    fixedNestedResidualFiber_affinePointEquivSubline G c R
      ((relativeResidualChartPointEquiv G c b ℓ R).symm g).val =
        ((residualSublineAffineChartPointEquiv G c b ℓ R).symm g).val := by
  let e := fixedNestedResidualFiber_affinePointEquivSubline G c R
  change e (e.symm _) = _
  exact e.apply_symm_apply _

/-- The universal normalized residual vector gives the chart morphism. -/
def relativeResidualChartMap : Spec (CommRingCat.of A) ⟶ Y :=
  ((relativeResidualChartPointEquiv G c b ℓ A).symm (AlgHom.id K A)).val.val

@[reassoc (attr := simp)]
theorem relativeResidualChartMap_toBase :
    relativeResidualChartMap G c b ℓ ≫ π = Spec.algebraMap K A :=
  ((relativeResidualChartPointEquiv G c b ℓ A).symm (AlgHom.id K A)).val.property

private theorem relativeResidualPoint_smallerFamily
    (x : {x : Spec (CommRingCat.of R) ⟶ Y // x ≫ π = Spec.algebraMap K R}) :
    (fixedNestedResidualFiber_affinePointEquivSubfamily G c R x).val =
      (fixedNestedResidualFiber_affinePointEquivSubline G c R x).smallerFamily :=
  congrArg Subtype.val ((residualSubfamilyEquivSubline _ _).left_inv
    (fixedNestedResidualFiber_affinePointEquivSubfamily G c R x)).symm

/-- Composition with an affine point of the chart classifies its base-changed line. -/
theorem comp_relativeResidualChartMap (g : A →ₐ[K] R) :
    Spec.map (CommRingCat.ofHom g.toRingHom) ≫ relativeResidualChartMap G c b ℓ =
      ((relativeResidualChartPointEquiv G c b ℓ R).symm g).val.val := by
  let a := relativeResidualChartMap G c b ℓ
  have ha : a ≫ π = Spec.algebraMap K A := relativeResidualChartMap_toBase G c b ℓ
  let x := Spec.map (CommRingCat.ofHom g.toRingHom) ≫ a
  have hx : x ≫ π = Spec.algebraMap K R := by
    dsimp only [x]
    rw [Category.assoc, ha, spec_algHom_comp_algebraMap]
  let y := ((relativeResidualChartPointEquiv G c b ℓ R).symm g).val
  have h1 := relativeResidualPoint_smallerFamily G c A ⟨a, ha⟩
  have h2 := relativeResidualPoint_smallerFamily G c R y
  change _ = (fixedNestedResidualFiber_affinePointEquivSubline G c A
    ((relativeResidualChartPointEquiv G c b ℓ A).symm (AlgHom.id K A)).val).smallerFamily at h1
  change _ = (fixedNestedResidualFiber_affinePointEquivSubline G c R
    ((relativeResidualChartPointEquiv G c b ℓ R).symm g).val).smallerFamily at h2
  rw [relativeResidualChartPointEquiv_symm_subline] at h1 h2
  have hNat := fixedNestedResidualFiber_affinePointEquivSubfamily_baseChange_val G c A g a ha hx
  have hSmall := residualSublineAffineChartPointEquiv_baseChange_smallerFamily G c b ℓ g (AlgHom.id K A)
  rw [AlgHom.comp_id] at hSmall
  have hEq : (fixedNestedResidualFiber_affinePointEquivSubfamily G c R ⟨x, hx⟩).val =
      (fixedNestedResidualFiber_affinePointEquivSubfamily G c R y).val :=
    hNat.trans ((congrArg (fun F : AffineFamily PlaneVar A n ↦ F.baseChange g.toRingHom) h1).trans
      (hSmall.symm.trans h2.symm))
  exact congrArg Subtype.val
    ((fixedNestedResidualFiber_affinePointEquivSubfamily G c R).injective (Subtype.ext hEq))

private def relativeResidualChartAlgHomOfFactor
    (x : Spec (CommRingCat.of R) ⟶ Y) (hx : x ≫ π = Spec.algebraMap K R)
    (r : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of A))
    (hr : r ≫ relativeResidualChartMap G c b ℓ = x) : A →ₐ[K] R where
  __ := (Spec.preimage r).hom
  commutes' a := by
    have h : r ≫ Spec.algebraMap K A = Spec.algebraMap K R := by
      rw [← relativeResidualChartMap_toBase G c b ℓ, ← Category.assoc, hr, hx]
    have e : Spec.map (CommRingCat.ofHom (Spec.preimage r).hom) = r := Spec.map_preimage r
    rw [← e] at h
    change Spec.map (CommRingCat.ofHom (Spec.preimage r).hom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K A)) = Spec.map (CommRingCat.ofHom (algebraMap K R)) at h
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp] at h
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h)) a

/-- An affine test point factors through the chart if and only if the
chosen functional is an isomorphism on its residual line. -/
theorem relativeResidualChartMap_existsUnique_factor
    (x : Spec (CommRingCat.of R) ⟶ Y) (hx : x ≫ π = Spec.algebraMap K R) :
    (∃! z : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of A),
      z ≫ relativeResidualChartMap G c b ℓ = x) ↔
      Function.Bijective ((residualSublineChartFunctional G b ℓ R).comp
        (fixedNestedResidualFiber_affinePointEquivSubline G c R ⟨x, hx⟩).line.subtype) := by
  let e := relativeResidualChartPointEquiv G c b ℓ R
  have hEq (z : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of A))
      (hz : z ≫ relativeResidualChartMap G c b ℓ = x) :
      (e.symm (relativeResidualChartAlgHomOfFactor G c b ℓ R x hx z hz)).val = ⟨x, hx⟩ := by
    apply Subtype.ext
    rw [← comp_relativeResidualChartMap]
    exact (congrArg (fun k ↦ k ≫ relativeResidualChartMap G c b ℓ) (Spec.map_preimage z)).trans hz
  constructor
  · rintro ⟨z, hz, _⟩
    let a := e.symm (relativeResidualChartAlgHomOfFactor G c b ℓ R x hx z hz)
    exact hEq z hz ▸ a.property
  · intro h
    let q : relativeResidualChartPoint G c b ℓ R := ⟨⟨x, hx⟩, h⟩
    let z := Spec.map (CommRingCat.ofHom (e q).toRingHom)
    refine ⟨z, ?_, ?_⟩
    · change Spec.map (CommRingCat.ofHom (e q).toRingHom) ≫ relativeResidualChartMap G c b ℓ = x
      rw [comp_relativeResidualChartMap]
      exact congrArg (fun t : relativeResidualChartPoint G c b ℓ R ↦ t.val.val)
        (e.symm_apply_apply q)
    · intro z' hz'
      let g' := relativeResidualChartAlgHomOfFactor G c b ℓ R x hx z' hz'
      have hq : e.symm g' = q := Subtype.ext (hEq z' hz')
      have hg : g' = e q := e.symm.injective (hq.trans (e.symm_apply_apply q).symm)
      rw [← Spec.map_preimage z']
      exact congrArg (fun g : A →ₐ[K] R ↦ Spec.map (CommRingCat.ofHom g.toRingHom)) hg

section OpenLocus

variable {R} {T : Type u} [CommRing T] [Algebra K T]

local notation "A_R" => MvPolynomial PlaneVar R ⧸ (AffineFamily.ideal (G.baseChange (algebraMap K R)))
local notation "B_R" => residualSublineChartBasis G b R
local notation "φ" => residualSublineChartFunctional G b ℓ

set_option maxRecDepth 1500 in
private theorem functional_bijective_iff_range_eq_top
    (W : ResidualSubline (G.baseChange (algebraMap K R)) (fun i ↦ algebraMap K R (c i))) :
    Function.Bijective ((φ R).comp W.line.subtype) ↔
      LinearMap.range ((φ R).comp W.line.subtype) = ⊤ := by
  let f : A_R →ₗ[R] (Option ι → R) := LinearMap.pi (fun o ↦ match o with
    | none => φ R
    | some i => (LinearMap.proj i).comp (B_R).equivFun.toLinearMap)
  let r : (Option ι → R) →ₗ[R] A_R := (B_R).equivFun.symm.toLinearMap.comp
    (LinearMap.pi fun i ↦ LinearMap.proj (some i))
  have hr : r.comp f = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change (B_R).equivFun.symm ((B_R).equivFun x) = x
    exact (B_R).equivFun.symm_apply_apply x
  have hLeft : Function.LeftInverse r f := fun x ↦ LinearMap.congr_fun hr x
  have hf : Function.Injective f := hLeft.injective
  let L := (SplitRankOneSubmodule.mk W.line W.split W.rank_one).map f r hr
  let e : W.line ≃ₗ[R] L.line := Submodule.equivMapOfInjective f hf W.line
  have he : ((φ R).comp W.line.subtype) = (lineCoordinate L.line none).comp e.toLinearMap := by
    apply LinearMap.ext
    intro v
    change (φ R) v.val = (f v.val) none
    rfl
  have hBij : Function.Bijective ((φ R).comp W.line.subtype) ↔
      Function.Bijective (lineCoordinate L.line none) := by
    rw [he]
    change Function.Bijective ((lineCoordinate L.line none : L.line → R) ∘ (e : W.line → L.line)) ↔ _
    exact Function.Bijective.of_comp_iff (lineCoordinate L.line none : L.line → R) e.bijective
  rw [hBij, lineCoordinate_bijective_iff_ideal_eq_top, he, LinearMap.range_comp,
    LinearEquiv.range, Submodule.map_top]
  rfl

private theorem chartFunctional_coefficientMap (f : R →ₐ[K] T) (z : A_R) :
    (φ T) (residualSublineChartCoefficientMap G f z) = f ((φ R) z) := by
  let B_T := residualSublineChartBasis G b T
  let v := (B_R).equivFun z
  have hz : (B_R).equivFun.symm v = z := (B_R).equivFun.symm_apply_apply z
  rw [← hz, residualSublineChartCoefficientMap_coordinates G b f]
  unfold residualSublineChartFunctional
  rw [Module.Basis.constr_apply_fintype, Module.Basis.constr_apply_fintype]
  change (∑ j, B_T.equivFun (B_T.equivFun.symm (fun i ↦ f (v i))) j •
    algebraMap K T (ℓ (b j))) = f (∑ j, (B_R).equivFun ((B_R).equivFun.symm v) j •
      algebraMap K R (ℓ (b j)))
  simp only [LinearEquiv.apply_symm_apply, smul_eq_mul, map_sum, map_mul, AlgHom.commutes]

variable (a : Spec (CommRingCat.of R) ⟶ fixedNestedResidualFiber G c)
variable (ha : a ≫ fixedNestedResidualFiberToBase G c = Spec.algebraMap K R)

local notation "W" => fixedNestedResidualFiber_affinePointEquivSubline G c R (Subtype.mk a ha)

private def relativeResidualFunctionalIdeal : Ideal R :=
  LinearMap.range ((φ R).comp (W).line.subtype)

/-- The locus on an affine test scheme where the functional trivializes
the classified residual line. -/
def relativeResidualFunctionalOpen : (Spec (CommRingCat.of R)).Opens :=
  ⟨(PrimeSpectrum.zeroLocus (relativeResidualFunctionalIdeal G c b ℓ a ha : Set R))ᶜ,
    (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩

omit [Fintype ι] in
/-- Equivalently, at least one value of the functional on the residual
line is nonzero in the residue field of the point. -/
theorem mem_relativeResidualFunctionalOpen_iff (p : PrimeSpectrum R) :
    p ∈ relativeResidualFunctionalOpen G c b ℓ a ha ↔
      ¬ (LinearMap.range ((φ R).comp (W).line.subtype) : Ideal R) ≤ p.asIdeal := by
  change p ∉ PrimeSpectrum.zeroLocus (relativeResidualFunctionalIdeal G c b ℓ a ha : Set R) ↔ _
  rw [PrimeSpectrum.mem_zeroLocus]
  rfl

variable (f : R →ₐ[K] T)

local notation "aT" => Spec.map (CommRingCat.ofHom f.toRingHom) ≫ a

private theorem relativeResidualFunctionalIdeal_baseChange
    (haT : aT ≫ π = Spec.algebraMap K T) :
    relativeResidualFunctionalIdeal G c b ℓ aT haT =
      Ideal.map f.toRingHom (relativeResidualFunctionalIdeal G c b ℓ a ha) := by
  let Z := fixedNestedResidualFiber_affinePointEquivSubline G c T ⟨aT, haT⟩
  have hFam :
      (W).smallerFamily.baseChange f.toRingHom = Z.smallerFamily := by
    rw [← relativeResidualPoint_smallerFamily, ← relativeResidualPoint_smallerFamily]
    exact (fixedNestedResidualFiber_affinePointEquivSubfamily_baseChange_val G c R f a ha haT).symm
  have hLine := residualSubline_line_baseChange_of_smallerFamily_eq G c f (W) Z hFam
  change LinearMap.range ((φ T).comp Z.line.subtype) =
    Ideal.map f.toRingHom (relativeResidualFunctionalIdeal G c b ℓ a ha)
  change LinearMap.range ((φ T).comp Z.line.subtype) =
    Submodule.span T (f '' (relativeResidualFunctionalIdeal G c b ℓ a ha : Set R))
  rw [LinearMap.range_comp, Submodule.range_subtype, hLine, Submodule.map_span]
  apply congrArg (Submodule.span T)
  ext t
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨(φ R) w, ⟨⟨w, hw⟩, rfl⟩, (chartFunctional_coefficientMap G b ℓ f w).symm⟩
  · rintro ⟨r, ⟨w, rfl⟩, rfl⟩
    exact ⟨_, ⟨w.val, w.property, rfl⟩, chartFunctional_coefficientMap G b ℓ f w.val⟩

private theorem ideal_map_top_iff_open_factor (I : Ideal R) :
    let U : (Spec (CommRingCat.of R)).Opens :=
      ⟨(PrimeSpectrum.zeroLocus (I : Set R))ᶜ, (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩
    Ideal.map f.toRingHom I = ⊤ ↔
      ∃! z : Spec (CommRingCat.of T) ⟶ U.toScheme, z ≫ U.ι = Spec.map (CommRingCat.ofHom f.toRingHom) := by
  let U : (Spec (CommRingCat.of R)).Opens :=
    ⟨(PrimeSpectrum.zeroLocus (I : Set R))ᶜ, (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩
  let g := Spec.map (CommRingCat.ofHom f.toRingHom)
  change _ ↔ ∃! z : Spec (CommRingCat.of T) ⟶ U.toScheme, z ≫ U.ι = g
  have hg (p : PrimeSpectrum T) : g p ∈ U ↔ ¬ Ideal.map f.toRingHom I ≤ p.asIdeal := by
    change (PrimeSpectrum.comap f.toRingHom p : PrimeSpectrum R) ∉
      PrimeSpectrum.zeroLocus (I : Set R) ↔ _
    rw [PrimeSpectrum.mem_zeroLocus, Ideal.map_le_iff_le_comap]
    rfl
  constructor
  · intro h
    have hs : Set.range g ⊆ Set.range U.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨p, rfl⟩
      apply (hg p).2
      rw [h]
      exact fun htop ↦ p.isPrime.ne_top (top_le_iff.mp htop)
    refine ⟨IsOpenImmersion.lift _ _ hs, IsOpenImmersion.lift_fac _ _ hs, ?_⟩
    intro z hz
    exact (cancel_mono U.ι).1 (hz.trans (IsOpenImmersion.lift_fac _ _ hs).symm)
  · rintro ⟨z, hz, _⟩
    apply (PrimeSpectrum.zeroLocus_empty_iff_eq_top).mp
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hm : g p ∈ U := by
      have h := congrArg (fun u : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R) ↦ u p) hz
      exact h ▸ (z p).property
    apply (hg p).1 hm
    exact (PrimeSpectrum.mem_zeroLocus _ _).1 hp

private theorem relativeResidualFunctionalOpen_existsUnique_factor
    (haT : aT ≫ π = Spec.algebraMap K T) :
    Function.Bijective ((φ T).comp
      (fixedNestedResidualFiber_affinePointEquivSubline G c T ⟨aT, haT⟩).line.subtype) ↔
      ∃! z : Spec (CommRingCat.of T) ⟶ (relativeResidualFunctionalOpen G c b ℓ a ha).toScheme,
        z ≫ (relativeResidualFunctionalOpen G c b ℓ a ha).ι = Spec.map (CommRingCat.ofHom f.toRingHom) := by
  rw [functional_bijective_iff_range_eq_top]
  change relativeResidualFunctionalIdeal G c b ℓ aT haT = ⊤ ↔ _
  rw [relativeResidualFunctionalIdeal_baseChange G c b ℓ a ha f haT]
  exact ideal_map_top_iff_open_factor f _

end OpenLocus

section Pullback

variable (a : Spec (CommRingCat.of R) ⟶ fixedNestedResidualFiber G c)
variable (ha : a ≫ fixedNestedResidualFiberToBase G c = Spec.algebraMap K R)

local notation "j" => relativeResidualChartMap G c b ℓ
local notation "U" => relativeResidualFunctionalOpen G c b ℓ a ha
local notation "p" => pullback.snd j a

private theorem relativeResidualChart_pullback_factor (T : CommRingCat.{u})
    (w : Spec T ⟶ Spec (CommRingCat.of R)) :
    (∃! x : Spec T ⟶ pullback j a, x ≫ p = w) ↔
      ∃! x : Spec T ⟶ (U).toScheme, x ≫ (U).ι = w := by
  let q : R →+* T := (Spec.preimage w).hom
  let _ : Algebra K T := (q.comp (algebraMap K R)).toAlgebra
  let f : R →ₐ[K] T := ⟨q, fun _ ↦ rfl⟩
  have hw : Spec.map (CommRingCat.ofHom f.toRingHom) = w := Spec.map_preimage w
  have hwa : (w ≫ a) ≫ π = Spec.algebraMap K T := by
    rw [Category.assoc, ha, ← hw]
    exact (Spec.map_comp _ _).symm
  have hwa' : (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ a) ≫ π = Spec.algebraMap K T := by
    rw [hw]
    exact hwa
  have hOpen := relativeResidualFunctionalOpen_existsUnique_factor G c b ℓ a ha f hwa'
  have hpoint : (⟨Spec.map (CommRingCat.ofHom f.toRingHom) ≫ a, hwa'⟩ :
      {z : Spec T ⟶ Y // z ≫ π = Spec.algebraMap K T}) = ⟨w ≫ a, hwa⟩ :=
    Subtype.ext (congrArg (fun z ↦ z ≫ a) hw)
  rw [hpoint, hw] at hOpen
  apply Iff.trans ?_ hOpen
  rw [← relativeResidualChartMap_existsUnique_factor G c b ℓ T (w ≫ a) hwa]
  constructor
  · rintro ⟨x, hx, hu⟩
    let z := x ≫ pullback.fst j a
    have hz : z ≫ j = w ≫ a := by
      rw [Category.assoc, pullback.condition, ← Category.assoc, hx]
    refine ⟨z, hz, fun y hy ↦ ?_⟩
    have he := hu (pullback.lift y w hy) (pullback.lift_snd _ _ _)
    change y = x ≫ pullback.fst j a
    rw [← he, pullback.lift_fst]
  · rintro ⟨z, hz, hu⟩
    refine ⟨pullback.lift z w hz, pullback.lift_snd _ _ _, ?_⟩
    intro x hx
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      apply hu
      rw [Category.assoc, pullback.condition, ← Category.assoc, hx]
    · rw [pullback.lift_snd]
      exact hx

/-- Pulling the chart back to an affine test scheme gives exactly the
open locus of the chosen functional. -/
def relativeResidualChart_pullback_iso :
    {e : pullback j a ≅ (U).toScheme // e.hom ≫ (U).ι = p} := by
  have hu (T : CommRingCat.{u}) (x : Spec T ⟶ (U).toScheme) :
      ∃! z : Spec T ⟶ (U).toScheme, z ≫ (U).ι = x ≫ (U).ι :=
    ⟨x, rfl, fun _ hz ↦ (cancel_mono (U).ι).1 hz⟩
  have hl (T : CommRingCat.{u}) (x : Spec T ⟶ pullback j a) :
      ∃! z : Spec T ⟶ (U).toScheme, z ≫ (U).ι = x ≫ p := by
    let w := x ≫ p
    let q : R →+* T := (Spec.preimage w).hom
    let _ : Algebra K T := (q.comp (algebraMap K R)).toAlgebra
    let f : R →ₐ[K] T := ⟨q, fun _ ↦ rfl⟩
    have hw : Spec.map (CommRingCat.ofHom f.toRingHom) = w := Spec.map_preimage w
    have hwa : (w ≫ a) ≫ π = Spec.algebraMap K T := by
      rw [Category.assoc, ha, ← hw]
      exact (Spec.map_comp _ _).symm
    have hx : (x ≫ pullback.fst j a) ≫ j = w ≫ a := by
      simp only [Category.assoc, w, pullback.condition]
    let g := relativeResidualChartAlgHomOfFactor G c b ℓ T (w ≫ a) hwa (x ≫ pullback.fst j a) hx
    have hq : ((relativeResidualChartPointEquiv G c b ℓ T).symm g).val.val = w ≫ a := by
      rw [← comp_relativeResidualChartMap]
      exact (congrArg (fun z ↦ z ≫ j) (Spec.map_preimage (x ≫ pullback.fst j a))).trans hx
    have haff := (relativeResidualChartMap_existsUnique_factor G c b ℓ T (w ≫ a) hwa)
    have hcond : Function.Bijective ((residualSublineChartFunctional G b ℓ T).comp
        (fixedNestedResidualFiber_affinePointEquivSubline G c T ⟨w ≫ a, hwa⟩).line.subtype) := by
      have he : ((relativeResidualChartPointEquiv G c b ℓ T).symm g).val = ⟨w ≫ a, hwa⟩ :=
        Subtype.ext hq
      exact he ▸ ((relativeResidualChartPointEquiv G c b ℓ T).symm g).property
    obtain ⟨z, hz, huz⟩ := haff.mpr hcond
    apply (relativeResidualChart_pullback_factor G c b ℓ R a ha T w).mp
    refine ⟨x, rfl, ?_⟩
    intro x' hx'
    apply pullback.hom_ext
    · apply (huz _ ?_).trans (huz _ hx).symm
      rw [Category.assoc, pullback.condition, ← Category.assoc, hx']
    · exact hx'
  let hr (T : CommRingCat.{u}) (x : Spec T ⟶ (U).toScheme) :=
    (relativeResidualChart_pullback_factor G c b ℓ R a ha T (x ≫ (U).ι)).mpr (hu T x)
  exact ⟨schemeIsoOfAffineFactors p (U).ι hl hr, schemeIsoOfAffineFactors_hom_comp p (U).ι hl hr⟩

end Pullback

/-- The relative affine chart is an open subscheme of the ordinary residual incidence. -/
instance relativeResidualChartMap_isOpenImmersion : IsOpenImmersion (relativeResidualChartMap G c b ℓ) := by
  let W := (fixedNestedResidualFiber G c).affineOpenCover
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsOpenImmersion) W.openCover).mpr
  intro i
  let R := W.X i
  let a : Spec (CommRingCat.of R) ⟶ fixedNestedResidualFiber G c := W.f i
  let _ : Algebra K R := (Spec.preimage (a ≫ π)).hom.toAlgebra
  have ha : a ≫ π = Spec.algebraMap K R := (Spec.map_preimage _).symm
  let e := relativeResidualChart_pullback_iso G c b ℓ R a ha
  change IsOpenImmersion (pullback.snd (relativeResidualChartMap G c b ℓ) a)
  rw [← e.property]
  infer_instance

/-- The pullback of the chart open along an affine point is the functional nonvanishing locus. -/
theorem relativeResidualChartOpen_preimage
    (a : Spec (CommRingCat.of R) ⟶ Y) (ha : a ≫ π = Spec.algebraMap K R) :
    a ⁻¹ᵁ (relativeResidualChartMap G c b ℓ).opensRange =
      relativeResidualFunctionalOpen G c b ℓ a ha := by
  let j := relativeResidualChartMap G c b ℓ
  let e := relativeResidualChart_pullback_iso G c b ℓ R a ha
  rw [← Scheme.Hom.opensRange_pullbackSnd j a]
  apply TopologicalSpace.Opens.ext
  let U := relativeResidualFunctionalOpen G c b ℓ a ha
  change Set.range (pullback.snd j a) = (U : Set (Spec (CommRingCat.of R)))
  rw [← e.property, ← Scheme.Opens.range_ι U]
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨e.val.hom z, rfl⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨q, hq⟩ := e.val.hom.surjective z
    exact ⟨q, congrArg U.ι hq⟩

section Ordered

variable (S : Type u) [CommRing S] [Algebra ℚ S] [Algebra S K] (k : ℕ)
variable (x : Spec (CommRingCat.of K) ⟶ isospectralHilbertScheme S (Nat.succ_pos (k + 1)))
variable (H : AffineFamily PlaneVar K (k + 2)) (d : PlaneVar → K)
variable (basis : Module.Basis ι K (MvPolynomial PlaneVar K ⧸ H.ideal))
variable (ψ : (MvPolynomial PlaneVar K ⧸ H.ideal) →ₗ[K] K)
variable (hx : x ≫ isospectralToResidualAmbient S (k + 1) =
  fixedNestedResidualTarget H d ≫ nestedResidualAmbientCoefficientMap S K (k + 1) ≫
    (nestedHilbertResidualAmbientIsoPlane S (k + 1)).hom)

local notation "P" => pullback x (orderedNestedFirstToLarge S k)
local notation "Q" => ResidualSublineAffineRing H d basis ψ

/-- The ordered incidence after base change is a closed subscheme of the
ordinary relative incidence with the same larger family and label. -/
def orderedRelativeResidualComparison : P ⟶ fixedNestedResidualFiber H d :=
  (orderedNestedFirstFiberIsoResidual S k x).hom ≫
    orderedNestedResidualFiberComparison S (k + 1) x ≫
      (orderedNestedOrdinaryFixedCoefficientFiberIso S K (k + 1) H d x hx).hom

instance orderedRelativeResidualComparison_isClosedImmersion :
    IsClosedImmersion (orderedRelativeResidualComparison S k x H d hx) := by
  unfold orderedRelativeResidualComparison
  infer_instance

/-- The actual ordered chart is the closed preimage inside the ordinary
affine chart. -/
abbrev orderedRelativeResidualAffineChart : Scheme.{u} :=
  pullback (relativeResidualChartMap H d basis ψ) (orderedRelativeResidualComparison S k x H d hx)

/-- The actual ordered chart's canonical map to the ordered pullback. -/
def orderedRelativeResidualChartInclusion :
    orderedRelativeResidualAffineChart S k x H d basis ψ hx ⟶ P :=
  pullback.snd _ _

instance orderedRelativeResidualChartInclusion_isOpenImmersion :
    IsOpenImmersion (orderedRelativeResidualChartInclusion S k x H d basis ψ hx) := by
  unfold orderedRelativeResidualChartInclusion
  infer_instance

instance orderedRelativeResidualAffineChart_isAffine :
    IsAffine (orderedRelativeResidualAffineChart S k x H d basis ψ hx) := by
  let j : orderedRelativeResidualAffineChart S k x H d basis ψ hx ⟶ Spec (CommRingCat.of Q) :=
    pullback.fst (relativeResidualChartMap H d basis ψ) (orderedRelativeResidualComparison S k x H d hx)
  have : IsClosedImmersion j := by
    dsimp only [j]
    infer_instance
  exact isAffine_of_isAffineHom j

/-- The ordered chart has exactly the preimage of the functional open
locus in the ordinary incidence. -/
theorem orderedRelativeResidualChartInclusion_opensRange :
    (orderedRelativeResidualChartInclusion S k x H d basis ψ hx).opensRange =
      orderedRelativeResidualComparison S k x H d hx ⁻¹ᵁ
        (relativeResidualChartMap H d basis ψ).opensRange :=
  Scheme.Hom.opensRange_pullbackSnd _ _

/-- On an affine test point of the ordered incidence, chart membership is
the ordinary functional nonvanishing condition on the residual line. -/
theorem orderedRelativeResidualChartOpen_preimage {T : Type u} [CommRing T] [Algebra K T]
    (a : Spec (CommRingCat.of T) ⟶ P)
    (ha : (a ≫ orderedRelativeResidualComparison S k x H d hx) ≫ fixedNestedResidualFiberToBase H d =
      Spec.algebraMap K T) :
    a ⁻¹ᵁ (orderedRelativeResidualChartInclusion S k x H d basis ψ hx).opensRange =
      relativeResidualFunctionalOpen H d basis ψ (a ≫ orderedRelativeResidualComparison S k x H d hx) ha := by
  rw [orderedRelativeResidualChartInclusion_opensRange, ← Scheme.Hom.comp_preimage,
    relativeResidualChartOpen_preimage]

/-- Over an affine open of the ordered Hilbert scheme, the chart also
embeds as an affine open of the entire ordered nested scheme. -/
def orderedRelativeResidualAmbientInclusion [IsOpenImmersion x] :
    orderedRelativeResidualAffineChart S k x H d basis ψ hx ⟶ orderedNestedFirstScheme S k :=
  orderedRelativeResidualChartInclusion S k x H d basis ψ hx ≫
    pullback.snd x (orderedNestedFirstToLarge S k)

instance orderedRelativeResidualAmbientInclusion_isOpenImmersion [IsOpenImmersion x] :
    IsOpenImmersion (orderedRelativeResidualAmbientInclusion S k x H d basis ψ hx) := by
  unfold orderedRelativeResidualAmbientInclusion
  infer_instance

end Ordered

end QtSelection.Geometry.MonomialChart.Atlas
