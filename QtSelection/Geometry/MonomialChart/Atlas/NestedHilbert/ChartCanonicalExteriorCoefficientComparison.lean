import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartCanonicalNativeExteriorRestriction

/-!
# Comparison of native exterior coefficient maps
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Module Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical

universe u

set_option backward.isDefEq.respectTransparency false

private theorem affineNativeExteriorObjIso_coefficient {S C T : Type u}
    [CommRing S] [CommRing C] [CommRing T] [Algebra S C] [Algebra S T]
    (d : ℕ) (f : C →ₐ[S] T)
    (b : letI : Algebra C T := f.toRingHom.toAlgebra
      (⋀[C]^d (KaehlerDifferential S C)) →ₗ[C] ⋀[T]^d (KaehlerDifferential S T))
    (hb : ∀ c : Fin d → C,
      b (exteriorPower.ιMulti C d (fun i ↦ KaehlerDifferential.D S C (c i))) =
        exteriorPower.ιMulti T d (fun i ↦ KaehlerDifferential.D S T (f (c i))))
    (z : (CommRingCat.KaehlerDifferential (CommRingCat.ofHom
      (algebraMap S C))).exteriorPower d) :
    (affineNativeExteriorObjIso S T d).hom (affineNativeExteriorCoefficientMap S d f z) =
      b ((affineNativeExteriorObjIso S C d).hom z) := by
  let : Algebra C T := f.toRingHom.toAlgebra
  let ΩC := CommRingCat.KaehlerDifferential (CommRingCat.ofHom (algebraMap S C))
  let e := affineNativeExteriorObjIso S C d
  let e' := affineNativeExteriorObjIso S T d
  let a := affineNativeExteriorCoefficientMap S d f
  let zc (c : Fin d → C) : ΩC.exteriorPower d :=
    ModuleCat.exteriorPower.mk (R := C) (M := ΩC) (n := d)
      (fun i ↦ CommRingCat.KaehlerDifferential.d (f := CommRingCat.ofHom (algebraMap S C)) (c i))
  have hz : z ∈ Submodule.span C (Set.range zc) := by
    rw [show Submodule.span C (Set.range zc) = ⊤ from affineNativeExterior_mk_d_span S d]
    exact Submodule.mem_top
  change e'.hom (a z) = b (e.hom z)
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    exact ((congrArg e'.hom (affineNativeExteriorCoefficientMap_mk_d S d f c)).trans
      (affineNativeExteriorObjIso_mk_d S T d (f ∘ c))).trans
      ((congrArg b (affineNativeExteriorObjIso_mk_d S C d c)).trans (hb c)).symm
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul c x _ hx =>
    have h₁ : a (c • x) = f c • a x := a.hom.map_smul c x
    have h₂ : e'.hom (f c • a x) = f c • e'.hom (a x) := e'.hom.hom.map_smul (f c) (a x)
    have h₃ : e.hom (c • x) = c • e.hom x := e.hom.hom.map_smul c x
    have h₄ : b (c • e.hom x) = f c • b (e.hom x) := b.map_smul c (e.hom x)
    exact (congrArg e'.hom h₁).trans (h₂.trans
      ((congrArg (fun t : ⋀[T]^d (KaehlerDifferential S T) ↦ f c • t) hx).trans
        ((congrArg b h₃).trans h₄).symm))

variable (S : Type u) [CommRing S] {n : ℕ}
  (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} (n + 1))
  {T : Type u} [CommRing T] [Algebra S T] (f : nestedChartRing S D E →ₐ[S] T)

local notation "C" => nestedChartRing S D E
local notation "d" => 2 * (n + 1)
local notation "ΩC" => CommRingCat.KaehlerDifferential (CommRingCat.ofHom (algebraMap S C))

/-- The affine restriction of native exterior forms agrees with the
coefficient map used in the canonical-residual comparison. -/
theorem chartNativeExteriorCoefficientObj_apply
    (hf : f.toRingHom.FormallyEtale) (z : (ΩC).exteriorPower (d)) :
    (affineNativeExteriorObjIso S T (d)).hom (affineNativeExteriorCoefficientMap S (d) f z) =
      chartAffineOpenExteriorCoefficientMap S D E f hf
        ((affineNativeExteriorObjIso S C (d)).hom z) :=
  affineNativeExteriorObjIso_coefficient (d) f (chartAffineOpenExteriorCoefficientMap S D E f hf)
    (chartAffineOpenExteriorCoefficientMap_mk_d S D E f hf) z

end QtSelection.Geometry.MonomialChart.Atlas
