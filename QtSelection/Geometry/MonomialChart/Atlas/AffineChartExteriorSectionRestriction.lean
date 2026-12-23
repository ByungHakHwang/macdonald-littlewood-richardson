import QtSelection.Geometry.MonomialChart.Atlas.AffineChartExteriorSections
import QtSelection.Geometry.MonomialChart.Atlas.UniversalFamilyAffineRestriction

/-!
# Restriction of the native exterior coordinates on affine opens
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

set_option hygiene false
local notation "U" => j.opensRange
local notation "V" => k.opensRange
local notation "s" => (homOfLE (affineSpecOpen_le_of_factor j k v hv)).op
local notation "P" => relativeExteriorCotangentPresheaf K p n
local notation "L" => relativeExteriorCotangentSheaf K p n
local notation "d₁" => CommRingCat.ofHom (algebraMap K R)
local notation "d₂" => CommRingCat.ofHom (algebraMap K T)
local notation "Ω₁" => CommRingCat.KaehlerDifferential (d₁)
local notation "Ω₂" => CommRingCat.KaehlerDifferential (d₂)
set_option hygiene true

variable (K : Type u) [CommRing K] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of K))
  {R T : Type u} [CommRing R] [CommRing T] [Algebra K R] [Algebra K T]
  (j : Spec (CommRingCat.of R) ⟶ X) (k : Spec (CommRingCat.of T) ⟶ X)
  [IsOpenImmersion j] [IsOpenImmersion k]
  (hj : j ≫ p = Spec.algebraMap K R) (hk : k ≫ p = Spec.algebraMap K T)
  (v : CommRingCat.of R ⟶ CommRingCat.of T) (hv : k = Spec.map v ≫ j) (n : ℕ)

include hv in
/-- In the affine section algebras, restricting a coordinate function
agrees with changing its native coefficients. -/
theorem affineSpecOpenCoordinateIso_inv_restrict :
    (affineSpecOpenCoordinateIso j).inv ≫ X.presheaf.map s =
      v ≫ (affineSpecOpenCoordinateIso k).inv := by
  apply (cancel_mono (affineSpecOpenCoordinateIso k).hom).mp
  rw [Category.assoc, Category.assoc, affineSpecOpenCoordinateIso_restrict j k v hv,
    Iso.inv_hom_id, Category.comp_id, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- Under the native exterior coordinate identifications, restriction of
a wedge is obtained by changing the coefficients of its chart functions. -/
theorem affineChartExteriorSectionsIso_restrict_mk_d (c : Fin n → R) :
    (L).presheaf.map s ((affineChartExteriorSectionsIso K p j hj n).hom
      (ModuleCat.exteriorPower.mk (R := R) (M := Ω₁) (n := n)
        (fun i ↦ CommRingCat.KaehlerDifferential.d (f := d₁) (c i)))) =
    (affineChartExteriorSectionsIso K p k hk n).hom
      (ModuleCat.exteriorPower.mk (R := T) (M := Ω₂) (n := n)
        (fun i ↦ CommRingCat.KaehlerDifferential.d (f := d₂) (v (c i)))) := by
  let η := CategoryTheory.toSheafify (Opens.grothendieckTopology X) (P).presheaf
  let A := relativeCotangentPresheaf K p
  let a (i : Fin n) : (A).obj (op U) :=
    CommRingCat.KaehlerDifferential.d ((affineSpecOpenCoordinateIso j).inv (c i))
  let b (i : Fin n) : (A).obj (op V) :=
    CommRingCat.KaehlerDifferential.d ((affineSpecOpenCoordinateIso k).inv (v (c i)))
  let z : (P).obj (op U) := ModuleCat.exteriorPower.mk (R := Γ(X, U)) a
  let z' : (P).obj (op V) := ModuleCat.exteriorPower.mk (R := Γ(X, V)) b
  rw [affineChartExteriorSectionsIso_hom_mk_d, affineChartExteriorSectionsIso_hom_mk_d]
  change (L).presheaf.map s (η.app (op U) z) = η.app (op V) z'
  have hη : (L).presheaf.map s (η.app (op U) z) = η.app (op V) ((P).map s z) :=
    (congr($(η.naturality s) z)).symm
  have hd (i : Fin n) : (A).map s (a i) = b i := by
    have hr := congr($(affineSpecOpenCoordinateIso_inv_restrict j k v hv) (c i))
    exact (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'_map_d
      (affineBaseSections K p) s ((affineSpecOpenCoordinateIso j).inv (c i))).trans
      (congrArg (CommRingCat.KaehlerDifferential.d
        (f := (affineBaseSections K p).app (op V))) hr)
  have hD : (P).map s z = z' := by
    change exteriorModuleRestrict (X.presheaf.map s) ((A).map s) n
      (ModuleCat.exteriorPower.mk (R := Γ(X, U)) a) = z'
    rw [exteriorModuleRestrict_mk]
    exact congrArg (fun d : Fin n → (A).obj (op V) ↦ ModuleCat.exteriorPower.mk (R := Γ(X, V)) d)
      (funext hd)
  exact hη.trans (congrArg (η.app (op V)) hD)

private theorem affineNativeExteriorCoefficientSquare (φ : R →ₐ[K] T) :
    𝟙 (CommRingCat.of K) ≫ (d₂) = (d₁) ≫ CommRingCat.ofHom φ.toRingHom := by
  rw [Category.id_comp]
  apply CommRingCat.hom_ext
  exact (RingHom.ext φ.commutes).symm

/-- The coefficient homomorphism of affine charts induces the native
semilinear map of exterior differential modules. -/
def affineNativeExteriorCoefficientMap (φ : R →ₐ[K] T) : (Ω₁).exteriorPower n ⟶
    (ModuleCat.restrictScalars φ.toRingHom).obj ((Ω₂).exteriorPower n) :=
  exteriorModuleRestrict (CommRingCat.ofHom φ.toRingHom)
    (CommRingCat.KaehlerDifferential.map (affineNativeExteriorCoefficientSquare K φ)) n

/-- Coefficient restriction carries wedges of universal differentials to the corresponding wedges. -/
theorem affineNativeExteriorCoefficientMap_mk_d (φ : R →ₐ[K] T) (c : Fin n → R) :
    (affineNativeExteriorCoefficientMap K n φ)
      (ModuleCat.exteriorPower.mk (R := R) (M := Ω₁) (n := n)
        (fun i ↦ CommRingCat.KaehlerDifferential.d (f := d₁) (c i))) =
    (ModuleCat.exteriorPower.mk (R := T) (M := Ω₂) (n := n)
      (fun i ↦ CommRingCat.KaehlerDifferential.d (f := d₂) (φ (c i)))) := by
  let u := CommRingCat.ofHom φ.toRingHom
  let g := CommRingCat.KaehlerDifferential.map (affineNativeExteriorCoefficientSquare K φ)
  let w (i : Fin n) : Ω₁ := CommRingCat.KaehlerDifferential.d (f := d₁) (c i)
  have hd (i : Fin n) : g (w i) = CommRingCat.KaehlerDifferential.d (f := d₂) (φ (c i)) :=
    CommRingCat.KaehlerDifferential.map_d (affineNativeExteriorCoefficientSquare K φ) (c i)
  exact (exteriorModuleRestrict_mk u g n w).trans
    (congrArg (fun a : Fin n → Ω₂ ↦ ModuleCat.exteriorPower.mk (R := T) a) (funext hd))

/-- Wedges of universal differentials generate the native exterior module. -/
theorem affineNativeExterior_mk_d_span :
    Submodule.span R (Set.range (fun c : Fin n → R ↦
      ModuleCat.exteriorPower.mk (R := R) (M := Ω₁) (n := n)
        (fun i ↦ CommRingCat.KaehlerDifferential.d (f := d₁) (c i)))) = ⊤ := by
  classical
  let d : R → Ω₁ := CommRingCat.KaehlerDifferential.d (f := d₁)
  let e : (Fin n → Ω₁) → (Ω₁).exteriorPower n := ModuleCat.exteriorPower.mk
  have hd : Submodule.span R (Set.range d) = ⊤ := by
    let : Algebra K R := (d₁).hom.toAlgebra
    exact KaehlerDifferential.span_range_derivation K R
  have he : Set.range (fun c : Fin n → R ↦ e (d ∘ c)) = e '' {a | Set.range a ⊆ Set.range d} := by
    ext z
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨d ∘ c, (by rintro _ ⟨i, rfl⟩; exact ⟨c i, rfl⟩), rfl⟩
    · rintro ⟨a, ha, rfl⟩
      choose c hc using fun i ↦ ha (Set.mem_range_self i)
      exact ⟨c, congrArg e (funext hc)⟩
  change Submodule.span R (Set.range (fun c : Fin n → R ↦ e (d ∘ c))) = ⊤
  rw [he]
  exact exteriorPower.ιMulti_span_of_span R n (Ω₁) hd

/-- The native exterior coordinates are compatible with restriction along
an affine factorization, for every exterior form over the original ring. -/
theorem affineChartExteriorSectionsIso_restrict (φ : R →ₐ[K] T)
    (hφ : k = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ j) (z : (Ω₁).exteriorPower n) :
    (L).presheaf.map (homOfLE (affineSpecOpen_le_of_factor j k _ hφ)).op
      ((affineChartExteriorSectionsIso K p j hj n).hom z) =
    (affineChartExteriorSectionsIso K p k hk n).hom (affineNativeExteriorCoefficientMap K n φ z) := by
  let a := (affineChartExteriorSectionsIso K p j hj n).hom
  let b := (affineChartExteriorSectionsIso K p k hk n).hom
  let c := affineNativeExteriorCoefficientMap K n φ
  let t := (homOfLE (affineSpecOpen_le_of_factor j k _ hφ)).op
  let q (d : Fin n → R) : (Ω₁).exteriorPower n :=
    ModuleCat.exteriorPower.mk (R := R) (M := Ω₁) (n := n)
      (fun i ↦ CommRingCat.KaehlerDifferential.d (f := d₁) (d i))
  have hz : z ∈ Submodule.span R (Set.range q) := by
    rw [show Submodule.span R (Set.range q) = ⊤ from affineNativeExterior_mk_d_span K n]
    exact Submodule.mem_top
  change (L).presheaf.map t (a z) = b (c z)
  induction hz using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨d, rfl⟩ := hx
      change (L).presheaf.map t (a (q d)) = b (affineNativeExteriorCoefficientMap K n φ (q d))
      rw [affineNativeExteriorCoefficientMap_mk_d]
      exact affineChartExteriorSectionsIso_restrict_mk_d K p j k hj hk _ hφ n d
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul r x _ hx =>
      have h₁ : a (r • x) = (affineSpecOpenCoordinateIso j).inv r • a x := a.hom.map_smul r x
      have h₂ : c (r • x) = φ r • c x := c.hom.map_smul r x
      have h₃ : b (φ r • c x) = (affineSpecOpenCoordinateIso k).inv (φ r) • b (c x) :=
        b.hom.map_smul (φ r) (c x)
      have h₄ : (X.presheaf.map t) ((affineSpecOpenCoordinateIso j).inv r) =
          (affineSpecOpenCoordinateIso k).inv (φ r) :=
        congr($(affineSpecOpenCoordinateIso_inv_restrict j k _ hφ) r)
      rw [h₁, h₂, h₃, Scheme.Modules.map_smul, h₄, hx]

end QtSelection.Geometry.MonomialChart.Atlas
