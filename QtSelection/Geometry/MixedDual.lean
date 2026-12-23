import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Extracting an affine tangent point from a mixed dual-number point

The double dual ring has an inner and an outer square-zero parameter.
On the subring with zero inner coefficient in the outer reduction,
keeping the constant and mixed coefficients is multiplicative.
This projection preserves scheme-theoretic factorization through
closed subschemes of affine charts.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TrivSqZeroExt

namespace QtSelection.Geometry.MixedDual

set_option backward.isDefEq.respectTransparency false

universe u

variable (K : Type u) [CommRing K]

private abbrev specHom {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :
    Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (R := R) (S := S) f)

/-- Two independent square-zero parameters, with the first component taken in the outer parameter. -/
abbrev DoubleDual := DualNumber (DualNumber K)

/-- Reduce modulo the outer square-zero parameter. -/
def outerResidue : DoubleDual K →+* DualNumber K :=
  (fstHom (DualNumber K) (DualNumber K) (DualNumber K)).toRingHom

/-- Reduce modulo both square-zero parameters. -/
def residue : DoubleDual K →+* K :=
  (fstHom K K K).toRingHom.comp (outerResidue K)

@[simp] theorem outerResidue_apply (x : DoubleDual K) : outerResidue K x = x.fst := rfl
@[simp] theorem residue_apply (x : DoubleDual K) : residue K x = x.fst.fst := rfl

/-- The subring of mixed points whose outer reduction has no inner tangent coefficient. -/
def constantOuterReduction : Subalgebra K (DoubleDual K) where
  carrier := {x | x.fst.snd = 0}
  zero_mem' := rfl
  one_mem' := rfl
  algebraMap_mem' _ := rfl
  add_mem' {x y} hx hy := by
    change (x + y).fst.snd = 0
    simp [show x.fst.snd = 0 from hx, show y.fst.snd = 0 from hy]
  mul_mem' {x y} hx hy := by
    change (x * y).fst.snd = 0
    simp [show x.fst.snd = 0 from hx, show y.fst.snd = 0 from hy]

/-- Keep the constant and the mixed coefficient, identifying the latter with a new dual parameter. -/
def project : constantOuterReduction K →+* DualNumber K where
  toFun x := ⟨x.val.fst.fst, x.val.snd.snd⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' x y := rfl
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · rfl
    · change (x.val.fst * y.val.snd + x.val.snd * y.val.fst).snd =
        x.val.fst.fst * y.val.snd.snd + x.val.snd.snd * y.val.fst.fst
      simp [show x.val.fst.snd = 0 from x.prop,
        show y.val.fst.snd = 0 from y.prop]

/-- The mixed projection preserves the coefficient algebra. -/
def projectAlgHom : constantOuterReduction K →ₐ[K] DualNumber K where
  __ := project K
  commutes' _ := rfl

variable {K} {C C' : Type u} [CommRing C] [CommRing C']

/-- The tangent evaluation obtained by extracting the mixed coefficient of an affine point. -/
def extract (f : C →+* DoubleDual K) (hf : ∀ c, (f c).fst.snd = 0) : C →+* DualNumber K :=
  (project K).comp (f.codRestrict (constantOuterReduction K) hf)

@[simp] theorem extract_fst (f : C →+* DoubleDual K) (hf : ∀ c, (f c).fst.snd = 0) (c : C) :
    (extract f hf c).fst = (f c).fst.fst := rfl

@[simp] theorem extract_snd (f : C →+* DoubleDual K) (hf : ∀ c, (f c).fst.snd = 0) (c : C) :
    (extract f hf c).snd = (f c).snd.snd := rfl

theorem ker_le_ker_extract (f : C →+* DoubleDual K) (hf : ∀ c, (f c).fst.snd = 0) :
    RingHom.ker f ≤ RingHom.ker (extract f hf) := by
  intro c hc
  rw [RingHom.mem_ker] at hc ⊢
  apply TrivSqZeroExt.ext <;> simp [hc]

/-- The reduction of the double dual ring gives a surjection on the underlying spectrum. -/
theorem specResidue_surjective :
    Function.Surjective (specHom (R := DoubleDual K) (S := K) (residue K)) := by
  change Function.Surjective (PrimeSpectrum.comap (R := DoubleDual K) (S := K) (residue K))
  apply (PrimeSpectrum.isHomeomorph_comap (R := DoubleDual K) (S := K) (residue K) ?_ ?_).surjective
  · intro x
    refine ⟨1, Nat.one_pos, inl (inl x), ?_⟩
    simp
  · intro x hx
    rw [RingHom.mem_ker, residue_apply] at hx
    apply mem_nilradical.mpr
    have h₁ : (x.fst * x.fst).fst = 0 := by simp [hx]
    have h₂ : (x.fst * x.fst).snd = 0 := by simp [hx]
    have h3 : (x * x).fst = 0 := TrivSqZeroExt.ext h₁ h₂
    refine ⟨4, ?_⟩
    rw [show x ^ 4 = (x * x) * (x * x) by ring]
    apply TrivSqZeroExt.ext <;> simp [h3]

/-- If the reduction of a double dual point lies in an affine open, the entire point lifts
to the same affine open. -/
theorem exists_lift_to_affineOpen {X : Scheme.{u}}
    (p : Spec (CommRingCat.of (DoubleDual K)) ⟶ X)
    (j : Spec (CommRingCat.of C) ⟶ X) [IsOpenImmersion j]
    (q : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of C))
    (h : q ≫ j = specHom (R := DoubleDual K) (S := K) (residue K) ≫ p) :
    ∃ f : C →+* DoubleDual K, specHom (R := C) (S := DoubleDual K) f ≫ j = p := by
  have hr : Set.range p ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := specResidue_surjective (K := K) y
    refine ⟨q z, ?_⟩
    exact congrArg (fun a : Spec (CommRingCat.of K) ⟶ X ↦ a z) h
  let g := IsOpenImmersion.lift j p hr
  refine ⟨(Spec.preimage g).hom, ?_⟩
  change Spec.map (Spec.preimage g) ≫ j = p
  rw [Spec.map_preimage]
  exact IsOpenImmersion.lift_fac _ _ _

private theorem appTop_specMap_apply {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (c : Γ(Spec (CommRingCat.of R), ⊤)) :
    (Scheme.ΓSpecIso (CommRingCat.of S)).hom ((specHom (R := R) (S := S) f).appTop c) =
      f ((Scheme.ΓSpecIso (CommRingCat.of R)).hom c) := by
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f)) c

private theorem schemeKer_le_schemeKer_extract (f : C →+* DoubleDual K)
    (hf : ∀ c, (f c).fst.snd = 0) :
    (specHom (R := C) (S := DoubleDual K) f).ker ≤
      (specHom (R := C) (S := DualNumber K) (extract f hf)).ker := by
  rw [Scheme.ker_of_isAffine, Scheme.ker_of_isAffine]
  apply Scheme.IdealSheafData.le_of_isAffine
  simp only [Scheme.IdealSheafData.ofIdealTop_ideal]
  apply Ideal.map_mono
  intro c hc
  rw [RingHom.mem_ker] at hc ⊢
  change (specHom (R := C) (S := DoubleDual K) f).appTop c = 0 at hc
  change (specHom (R := C) (S := DualNumber K) (extract f hf)).appTop c = 0
  let r := (Scheme.ΓSpecIso (CommRingCat.of C)).hom c
  have hr : r ∈ RingHom.ker f := by
    rw [RingHom.mem_ker]
    exact (appTop_specMap_apply (R := C) (S := DoubleDual K) f c).symm.trans (by rw [hc, map_zero])
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of (DualNumber K))).hom).1
  exact (appTop_specMap_apply (R := C) (S := DualNumber K) (extract f hf) c).trans
    ((ker_le_ker_extract f hf hr).trans (map_zero _).symm)

/-- Extracting the mixed coefficient preserves factorization through any closed subscheme
of the affine chart. -/
theorem exists_extractSpecPoint_factor {Y : Scheme.{u}}
    (j : Y ⟶ Spec (CommRingCat.of C)) [IsClosedImmersion j]
    (f : C →+* DoubleDual K) (hf : ∀ c, (f c).fst.snd = 0)
    (p : Spec (CommRingCat.of (DoubleDual K)) ⟶ Y)
    (hp : p ≫ j = specHom (R := C) (S := DoubleDual K) f) :
    ∃ q : Spec (CommRingCat.of (DualNumber K)) ⟶ Y,
      q ≫ j = specHom (R := C) (S := DualNumber K) (extract f hf) := by
  have hk : j.ker ≤ (specHom (R := C) (S := DoubleDual K) f).ker := by
    rw [← hp]
    exact p.le_ker_comp j
  let g := specHom (R := C) (S := DualNumber K) (extract f hf)
  refine ⟨IsClosedImmersion.lift j g (hk.trans (schemeKer_le_schemeKer_extract f hf)), ?_⟩
  exact IsClosedImmersion.lift_fac _ _ _

/-- Constant outer reduction can be checked as an equality of ring maps. -/
theorem outerConstant_of_comp_eq (f : C →+* DoubleDual K) (f₀ : C →+* K)
    (h : (outerResidue K).comp f = (inlHom K K).comp f₀) :
    ∀ c, (f c).fst.snd = 0 := by
  intro c
  exact congrArg (fun g : C →+* DualNumber K ↦ (g c).snd) h

/-- A double-dual point with constant outer reduction has such an evaluation
on an affine chart of the scheme containing its reduction. -/
theorem exists_affineChart_of_constantOuterReduction {k : Type u} [Field k]
    {X : Scheme.{u}} (a : Spec (CommRingCat.of (DoubleDual k)) ⟶ X)
    (b : Spec (CommRingCat.of k) ⟶ X)
    (ha : specHom (R := DoubleDual k) (S := DualNumber k) (outerResidue k) ≫ a = specHom (R := k) (S := DualNumber k) (inlHom k k) ≫ b) :
    ∃ (C : CommRingCat.{u}) (j : Spec C ⟶ X) (f : C →+* DoubleDual k) (f₀ : C →+* k),
      IsOpenImmersion j ∧ specHom (R := C) (S := DoubleDual k) f ≫ j = a ∧ specHom (R := C) (S := k) f₀ ≫ j = b ∧
        (outerResidue k).comp f = (inlHom k k).comp f₀ := by
  let x : PrimeSpectrum k := default
  obtain ⟨i, y, hy⟩ := X.affineOpenCover.openCover.exists_eq (b x)
  change X.affineOpenCover.I₀ at i
  let C := X.affineOpenCover.X i
  let j : Spec C ⟶ X := X.affineOpenCover.f i
  let _ : IsOpenImmersion j := X.affineOpenCover.openCover.map_prop i
  have hr : Set.range b ⊆ Set.range j := by
    rintro _ ⟨z, rfl⟩
    change PrimeSpectrum k at z
    rw [Subsingleton.elim z x]
    exact ⟨y, hy⟩
  let b' := IsOpenImmersion.lift j b hr
  have hb' : b' ≫ j = b := IsOpenImmersion.lift_fac _ _ _
  have hred : specHom (R := DoubleDual k) (S := k) (residue k) ≫ a = b := by
    change Spec.map (CommRingCat.ofHom (R := DoubleDual k) (S := k)
      ((fstHom k k k).toRingHom.comp (outerResidue k))) ≫ a = b
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, ha, ← Category.assoc,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have h : (fstHom k k k).toRingHom.comp (inlHom k k) = RingHom.id k :=
      RingHom.ext fun _ ↦ rfl
    rw [h]
    change Spec.map (𝟙 (CommRingCat.of k)) ≫ b = b
    simp
  obtain ⟨f, hf⟩ := exists_lift_to_affineOpen (C := C) a j b' (hb'.trans hred.symm)
  let f₀ := (Spec.preimage b').hom
  have hb : specHom (R := C) (S := k) f₀ ≫ j = b := by
    rw [show specHom (R := C) (S := k) f₀ = b' from Spec.map_preimage b']
    exact hb'
  refine ⟨C, j, f, f₀, inferInstance, hf, hb, ?_⟩
  have H : specHom (R := C) (S := DualNumber k) ((outerResidue k).comp f) = specHom (R := C) (S := DualNumber k) ((inlHom k k).comp f₀) := by
    apply (cancel_mono j).mp
    have h₁ : specHom (R := C) (S := DualNumber k) ((outerResidue k).comp f) =
        specHom (R := DoubleDual k) (S := DualNumber k) (outerResidue k) ≫
          specHom (R := C) (S := DoubleDual k) f :=
      Spec.map_comp (CommRingCat.ofHom (R := C) (S := DoubleDual k) f)
        (CommRingCat.ofHom (R := DoubleDual k) (S := DualNumber k) (outerResidue k))
    have h₂ : specHom (R := C) (S := DualNumber k) ((inlHom k k).comp f₀) =
        specHom (R := k) (S := DualNumber k) (inlHom k k) ≫ specHom (R := C) (S := k) f₀ :=
      Spec.map_comp (CommRingCat.ofHom (R := C) (S := k) f₀)
        (CommRingCat.ofHom (R := k) (S := DualNumber k) (inlHom k k))
    rw [h₁, h₂, Category.assoc, Category.assoc, hf, hb]
    exact ha
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective H)

/-- In an affine chart of the ambient scheme, the mixed projection of a point
factoring through a closed immersion still factors through that immersion. -/
theorem exists_extractSpecPoint_factor_in_chart {X Y : Scheme.{u}}
    (i : Y ⟶ X) [IsClosedImmersion i]
    (j : Spec (CommRingCat.of C) ⟶ X)
    (f : C →+* DoubleDual K) (hf : ∀ c, (f c).fst.snd = 0)
    (p : Spec (CommRingCat.of (DoubleDual K)) ⟶ Y)
    (hp : p ≫ i = specHom (R := C) (S := DoubleDual K) f ≫ j) :
    ∃ q : Spec (CommRingCat.of (DualNumber K)) ⟶ Y,
      q ≫ i = specHom (R := C) (S := DualNumber K) (extract f hf) ≫ j := by
  let p' := pullback.lift p (specHom (R := C) (S := DoubleDual K) f) hp
  obtain ⟨q, hq⟩ := exists_extractSpecPoint_factor (pullback.snd i j) f hf p'
    (pullback.lift_snd _ _ _)
  refine ⟨q ≫ pullback.fst i j, ?_⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc, hq]

end QtSelection.Geometry.MixedDual
