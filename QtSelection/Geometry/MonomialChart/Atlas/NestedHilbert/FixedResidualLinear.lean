import QtSelection.Geometry.AffineFamily.ResidualSubline
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ResidualPoint
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.Proper

/-!
# Affine points of a fixed residual nested Hilbert fibre

Fix the larger family and its distinguished point. The functor of affine
points of the scheme-theoretic fibre is the functor of split rank-one
submodules of the larger quotient annihilated by the shifted coordinates.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (PlaneVar)
open AffineFamily

universe u


variable (K : Type u) [CommRing K] (n : ℕ)

local notation "N" => nestedHilbertScheme K n (n + 1)
local notation "iN" => nestedHilbertInclusion K n (n + 1)
local notation "p₂" => nestedHilbertSecondProjection K n (n + 1)
local notation "r₁" => nestedHilbertResidualToHilbert K n

/-- The product of the larger Hilbert scheme and the length-one Hilbert scheme,
which is the affine plane. -/
abbrev nestedHilbertResidualAmbient : Scheme.{u} :=
  pullback (hilbertToBase K (n + 1)) (hilbertToBase K 1)

private theorem secondProjection_comp_base :
    p₂ ≫ hilbertToBase K (n + 1) =
      iN ≫ pullback.fst (hilbertToBase K n) (hilbertToBase K (n + 1)) ≫ hilbertToBase K n := by
  rw [nestedHilbertSecondProjection, Category.assoc, ← pullback.condition]

/-- The larger family and residual point of an adjacent nested family. -/
def nestedHilbertLargerResidualMap : N ⟶ nestedHilbertResidualAmbient K n :=
  pullback.lift p₂ r₁ ((secondProjection_comp_base K n).trans
    (nestedHilbertResidualToHilbert_over_base K n).symm)

variable {K} {n}

private abbrev familyClass {R : Type u} [CommRing R] [Algebra K R]
    {m : ℕ} (F : AffineFamily PlaneVar R m) : Spec (CommRingCat.of R) ⟶ hilbertScheme K m :=
  ((hilbertFamilyNaturalIso K m).hom.app (CommAlgCat.of K R) F).val

private theorem familyClass_base {R : Type u} [CommRing R] [Algebra K R]
    {m : ℕ} (F : AffineFamily PlaneVar R m) :
    familyClass (K := K) F ≫ hilbertToBase K m = Spec.algebraMap K R :=
  ((hilbertFamilyNaturalIso K m).hom.app (CommAlgCat.of K R) F).property

private theorem familyClass_baseChange {R T : Type u} [CommRing R] [CommRing T]
    [Algebra K R] [Algebra K T] {m : ℕ} (F : AffineFamily PlaneVar R m) (g : R →ₐ[K] T) :
    Spec.map (CommRingCat.ofHom g.toRingHom) ≫ familyClass (K := K) F =
      familyClass (K := K) (F.baseChange g.toRingHom) := by
  apply familyOfAffineHilbertPoint_injective_of_overBase
  · rw [Category.assoc, familyClass_base, familyClass_base, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    exact congrArg (fun h : K →+* T ↦ Spec.map (CommRingCat.ofHom h)) (AlgHom.comp_algebraMap g)
  · rw [familyOfAffineHilbertPoint_baseChange,
      familyOfAffineHilbertPoint_eq_of_classifying K m (familyClass (K := K) F) F rfl,
      familyOfAffineHilbertPoint_eq_of_classifying K m (familyClass (K := K) (F.baseChange g.toRingHom))
        (F.baseChange g.toRingHom) rfl]

variable (G : AffineFamily PlaneVar K (n + 1)) (c : PlaneVar → K)

/-- The point of the product specified by a larger family and a plane point. -/
def fixedNestedResidualTarget : Spec (CommRingCat.of K) ⟶ nestedHilbertResidualAmbient K n :=
  pullback.lift (familyClass G) (familyClass (ofPoint c))
    ((familyClass_base G).trans (familyClass_base (ofPoint c)).symm)

/-- The scheme-theoretic fibre at the specified family and residual point. -/
abbrev fixedNestedResidualFiber : Scheme.{u} :=
  pullback (fixedNestedResidualTarget G c) (nestedHilbertLargerResidualMap K n)

/-- The fixed fibre is a scheme over the field or ring of the given point. -/
abbrev fixedNestedResidualFiberToBase : fixedNestedResidualFiber G c ⟶ Spec (CommRingCat.of K) :=
  pullback.fst _ _

variable (R : Type u) [CommRing R] [Algebra K R]

local notation "G'" => G.baseChange (algebraMap K R)
local notation "c'" => (algebraMap K R) ∘ c
local notation "𝕋" => Spec (CommRingCat.of R)

/-- Affine points keeping the larger family and the residual point constant. -/
private def FixedNestedResidualPoint :=
  {f : 𝕋 ⟶ N //
    f ≫ p₂ = familyClass (K := K) G' ∧ f ≫ r₁ = familyClass (K := K) (ofPoint c')}

private theorem nestedPoint_base (f : FixedNestedResidualPoint G c R) :
    f.val ≫ iN ≫ pullback.fst (hilbertToBase K n) (hilbertToBase K (n + 1)) ≫
      hilbertToBase K n = Spec.algebraMap K R := by
  rw [← secondProjection_comp_base, ← Category.assoc, f.property.1, familyClass_base]

private theorem residualFamily_transport {F F' : AffineFamily PlaneVar R n}
    {H H' : AffineFamily PlaneVar R (n + 1)} (hF : F = F') (hH : H = H')
    (h : H.ideal ≤ F.ideal) (hPoint : residualPointFamily H h = ofPoint c') :
    ∃ h : H'.ideal ≤ F'.ideal, residualPointFamily H' h = ofPoint c' := by
  subst F'
  subst H'
  exact ⟨h, hPoint⟩

private def nestedPointToSubfamily (f : FixedNestedResidualPoint G c R) :
    ResidualSubfamily G' c' := by
  let F := nestedHilbertFirstFamily K n (n + 1) (f.val ≫ iN)
  have hG : nestedHilbertSecondFamily K n (n + 1) (f.val ≫ iN) = G' := by
    unfold nestedHilbertSecondFamily
    rw [Category.assoc, ← nestedHilbertSecondProjection, f.property.1]
    exact familyOfAffineHilbertPoint_eq_of_classifying K _ _ _ rfl
  have h := nestedHilbert_affinePoint_containment K n f.val
  have hc : nestedHilbertResidualFamily K n f.val = ofPoint c' := by
    rw [← familyOfAffineHilbertPoint_residual, f.property.2]
    exact familyOfAffineHilbertPoint_eq_of_classifying K _ _ _ rfl
  exact ⟨F, residualFamily_transport c R rfl hG h hc⟩

private theorem nestedPointToSubfamily_val (f : FixedNestedResidualPoint G c R) :
    (nestedPointToSubfamily G c R f).val = nestedHilbertFirstFamily K n (n + 1) (f.val ≫ iN) :=
  rfl

private def subfamilyAmbientPoint (F : ResidualSubfamily G' c') : 𝕋 ⟶ nestedHilbertAmbient K n (n + 1) :=
  pullback.lift (familyClass (K := K) F.val) (familyClass (K := K) G')
    ((familyClass_base F.val).trans (familyClass_base G').symm)

private theorem subfamilyAmbientPoint_first (F : ResidualSubfamily G' c') :
    nestedHilbertFirstFamily K n (n + 1) (subfamilyAmbientPoint G c R F) = F.val := by
  unfold nestedHilbertFirstFamily subfamilyAmbientPoint
  rw [pullback.lift_fst]
  exact familyOfAffineHilbertPoint_eq_of_classifying K _ _ _ rfl

private theorem subfamilyAmbientPoint_second (F : ResidualSubfamily G' c') :
    nestedHilbertSecondFamily K n (n + 1) (subfamilyAmbientPoint G c R F) = G' := by
  unfold nestedHilbertSecondFamily subfamilyAmbientPoint
  rw [pullback.lift_snd]
  exact familyOfAffineHilbertPoint_eq_of_classifying K _ _ _ rfl

private theorem subfamilyAmbientPoint_lift (F : ResidualSubfamily G' c') :
    ∃! f : 𝕋 ⟶ N, f ≫ iN = subfamilyAmbientPoint G c R F := by
  apply (nestedHilbert_existsUnique_affine_lift_iff K n (n + 1) _).mpr
  rw [subfamilyAmbientPoint_first, subfamilyAmbientPoint_second]
  exact F.property.choose

private def subfamilyToNestedPoint (F : ResidualSubfamily G' c') :
    FixedNestedResidualPoint G c R := by
  let f := (subfamilyAmbientPoint_lift G c R F).exists.choose
  have hf := (subfamilyAmbientPoint_lift G c R F).exists.choose_spec
  have h₂ : f ≫ p₂ = familyClass (K := K) G' := by
    rw [nestedHilbertSecondProjection, ← Category.assoc, hf]
    exact pullback.lift_snd _ _ _
  have hbase : f ≫ iN ≫ pullback.fst (hilbertToBase K n) (hilbertToBase K (n + 1)) ≫
      hilbertToBase K n = Spec.algebraMap K R := by
    rw [← secondProjection_comp_base, ← Category.assoc, h₂, familyClass_base]
  refine ⟨f, h₂, ?_⟩
  rw [comp_nestedHilbertResidualToHilbert K n f hbase]
  change familyClass (K := K) (nestedHilbertResidualFamily K n f) = familyClass (K := K) (ofPoint c')
  apply congrArg (familyClass (K := K))
  have hF : nestedHilbertFirstFamily K n (n + 1) (f ≫ iN) = F.val := by
    rw [hf, subfamilyAmbientPoint_first]
  have hG : nestedHilbertSecondFamily K n (n + 1) (f ≫ iN) = G' := by
    rw [hf, subfamilyAmbientPoint_second]
  exact (residualFamily_transport c R hF.symm hG.symm F.property.choose F.property.choose_spec).choose_spec

private theorem subfamilyToNestedPoint_fac (F : ResidualSubfamily G' c') :
    (subfamilyToNestedPoint G c R F).val ≫ iN = subfamilyAmbientPoint G c R F := by
  change (subfamilyAmbientPoint_lift G c R F).exists.choose ≫ iN = _
  exact (subfamilyAmbientPoint_lift G c R F).exists.choose_spec

private def nestedPointEquivSubfamily : FixedNestedResidualPoint G c R ≃ ResidualSubfamily G' c' where
  toFun := nestedPointToSubfamily G c R
  invFun := subfamilyToNestedPoint G c R
  left_inv f := by
    apply Subtype.ext
    apply (cancel_mono iN).mp
    rw [subfamilyToNestedPoint_fac]
    apply pullback.hom_ext
    · rw [subfamilyAmbientPoint, pullback.lift_fst]
      rw [nestedPointToSubfamily_val]
      apply familyOfAffineHilbertPoint_classifies K n
      rw [Category.assoc]
      exact nestedPoint_base G c R f
    · rw [subfamilyAmbientPoint, pullback.lift_snd, Category.assoc, ← nestedHilbertSecondProjection]
      exact f.property.1.symm
  right_inv F := by
    apply Subtype.ext
    rw [nestedPointToSubfamily_val, subfamilyToNestedPoint_fac, subfamilyAmbientPoint_first]

private theorem pointClass_baseChange :
    Spec.algebraMap K R ≫ familyClass (K := K) (ofPoint c) = familyClass (K := K) (ofPoint c') := by
  calc
    _ = familyClass (K := K) ((ofPoint c).baseChange (algebraMap K R)) :=
      familyClass_baseChange (ofPoint c) (Algebra.ofId K R)
    _ = _ := by rw [baseChange_ofPoint]

private def fixedFiberPointEquiv :
    {f : 𝕋 ⟶ fixedNestedResidualFiber G c //
      f ≫ fixedNestedResidualFiberToBase G c = Spec.algebraMap K R} ≃
    FixedNestedResidualPoint G c R where
  toFun f := by
    let g := f.val ≫ pullback.snd (fixedNestedResidualTarget G c) (nestedHilbertLargerResidualMap K n)
    have h : g ≫ nestedHilbertLargerResidualMap K n = Spec.algebraMap K R ≫ fixedNestedResidualTarget G c := by
      rw [Category.assoc, ← pullback.condition, ← Category.assoc, f.property]
    refine ⟨g, ?_, ?_⟩
    · have h₁ := congrArg (· ≫ pullback.fst (hilbertToBase K (n + 1)) (hilbertToBase K 1)) h
      simp only [nestedHilbertLargerResidualMap, fixedNestedResidualTarget, Category.assoc,
        pullback.lift_fst] at h₁
      rw [h₁]
      exact familyClass_baseChange G (Algebra.ofId K R)
    · have h₂ := congrArg (· ≫ pullback.snd (hilbertToBase K (n + 1)) (hilbertToBase K 1)) h
      simp only [nestedHilbertLargerResidualMap, fixedNestedResidualTarget, Category.assoc,
        pullback.lift_snd] at h₂
      rw [h₂]
      exact pointClass_baseChange c R
  invFun f := by
    have h : Spec.algebraMap K R ≫ fixedNestedResidualTarget G c = f.val ≫ nestedHilbertLargerResidualMap K n := by
      apply pullback.hom_ext
      · simp only [nestedHilbertLargerResidualMap, fixedNestedResidualTarget, Category.assoc, pullback.lift_fst]
        rw [f.property.1]
        exact familyClass_baseChange G (Algebra.ofId K R)
      · simp only [nestedHilbertLargerResidualMap, fixedNestedResidualTarget, Category.assoc, pullback.lift_snd]
        rw [f.property.2]
        exact pointClass_baseChange c R
    exact ⟨pullback.lift (Spec.algebraMap K R) f.val h, pullback.lift_fst _ _ _⟩
  left_inv f := by
    apply Subtype.ext
    apply pullback.hom_ext
    · change (pullback.lift (Spec.algebraMap K R) _ _) ≫ pullback.fst _ _ = _
      rw [pullback.lift_fst]
      exact f.property.symm
    · apply pullback.lift_snd
  right_inv f := by
    apply Subtype.ext
    apply pullback.lift_snd

/-- Recover the smaller embedded family from an affine point of the fibre. -/
def fixedNestedResidualFiber_affinePointEquivSubfamily :
    {f : 𝕋 ⟶ fixedNestedResidualFiber G c //
      f ≫ fixedNestedResidualFiberToBase G c = Spec.algebraMap K R} ≃
    ResidualSubfamily G' c' :=
  (fixedFiberPointEquiv G c R).trans (nestedPointEquivSubfamily G c R)

@[simp]
theorem fixedNestedResidualFiber_affinePointEquivSubfamily_apply_val
    (f : 𝕋 ⟶ fixedNestedResidualFiber G c)
    (hf : f ≫ fixedNestedResidualFiberToBase G c = Spec.algebraMap K R) :
    (fixedNestedResidualFiber_affinePointEquivSubfamily G c R ⟨f, hf⟩).val =
      nestedHilbertFirstFamily K n (n + 1)
        ((f ≫ pullback.snd (fixedNestedResidualTarget G c) (nestedHilbertLargerResidualMap K n)) ≫ iN) :=
  rfl

/-- Exact affine-point model of the scheme fibre over a larger family and
a distinguished point, valid over arbitrary commutative test algebras. -/
def fixedNestedResidualFiber_affinePointEquivSubline :
    {f : 𝕋 ⟶ fixedNestedResidualFiber G c //
      f ≫ fixedNestedResidualFiberToBase G c = Spec.algebraMap K R} ≃
    ResidualSubline G' c' :=
  (fixedNestedResidualFiber_affinePointEquivSubfamily G c R).trans
    (residualSubfamilyEquivSubline G' c')

/-- The recovered smaller family is compatible with every scalar extension. -/
theorem fixedNestedResidualFiber_affinePointEquivSubfamily_baseChange_val
    {T : Type u} [CommRing T] [Algebra K T] (g : R →ₐ[K] T)
    (f : 𝕋 ⟶ fixedNestedResidualFiber G c)
    (hf : f ≫ fixedNestedResidualFiberToBase G c = Spec.algebraMap K R)
    (hg : (Spec.map (CommRingCat.ofHom g.toRingHom) ≫ f) ≫ fixedNestedResidualFiberToBase G c =
      Spec.algebraMap K T) :
    (fixedNestedResidualFiber_affinePointEquivSubfamily G c T
      ⟨Spec.map (CommRingCat.ofHom g.toRingHom) ≫ f, hg⟩).val =
      ((fixedNestedResidualFiber_affinePointEquivSubfamily G c R ⟨f, hf⟩).val).baseChange g.toRingHom := by
  simp only [fixedNestedResidualFiber_affinePointEquivSubfamily_apply_val, Category.assoc]
  exact nestedHilbertFirstFamily_baseChange K n (n + 1) _ g.toRingHom

end QtSelection.Geometry.MonomialChart.Atlas
