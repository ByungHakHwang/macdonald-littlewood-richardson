import QtSelection.Geometry.Canonical.SchemeModuleAffineOpenExtStalk

/-!
# Precomposition in the affine-open Ext comparison
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CochainComplex HomologicalComplex

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false

variable {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)

local notation "SecRing" => Γ(X, U)
local notation "G" => schemeModuleSectionsOnOpen U
local notation "G₁" => Functor.mapHomologicalComplex (G) (ComplexShape.up ℤ)

private theorem schemeModuleAffineOpenReflectedDualIso_naturality (K : CochainComplex X.Modules ℤ)
    (N : X.Modules) (g : K ⟶ K) (hK : ∀ i : ℤ, (K.X i).IsQuasicoherent)
    (v : Γ(N, U) ≃ₗ[SecRing] SecRing) :
    (G₁).map (schemeModuleReflectedInternalHomMap g N) ≫
        (schemeModuleAffineOpenReflectedDualIso hU K N hK v).hom =
      (schemeModuleAffineOpenReflectedDualIso hU K N hK v).hom ≫ cochainLinearDualMap ((G₁).map g) := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro m
  change v (schemeModuleInternalHomSectionEval (K.X (-i)) N U
    ((schemeModuleInternalHomPrecomp (g.f (-i))).app U φ) m) =
    v (schemeModuleInternalHomSectionEval (K.X (-i)) N U φ ((g.f (-i)).app U m))
  exact congrArg v (LinearMap.congr_fun (schemeModuleInternalHomSectionEval_precomp
    (N := N) (g.f (-i)) U φ) m)

/-- An actual chain lift of an endomorphism acts by precomposition on Ext
and on the cohomology of the reflected internal Hom. -/
theorem schemeModuleAffineOpenExtEquiv_precomp
    (K : CochainComplex X.Modules ℤ) (A N : X.Modules) (d : ℤ) (e : K.homology 0 ≅ A)
    [CochainComplex.IsStrictlyLE ((G₁).obj K) d]
    [CochainComplex.IsGE ((G₁).obj K) 0] [CochainComplex.IsLE ((G₁).obj K) 0]
    [∀ z : ℤ, Projective (((G₁).obj K).X z)]
    (hK : ∀ j : ℤ, (K.X j).IsQuasicoherent)
    (hD : ∀ j : ℤ, ((schemeModuleReflectedInternalHom K N).X j).IsQuasicoherent)
    (v : Γ(N, U) ≃ₗ[SecRing] SecRing) (g : K ⟶ K) (φ : A ⟶ A)
    (hg : homologyMap g 0 ≫ e.hom = e.hom ≫ φ) (n : ℕ)
    (ξ : Ext ((G).obj A) (ModuleCat.of SecRing SecRing) n) :
    schemeModuleAffineOpenExtEquiv hU K A N d e hK hD v n
        ((Ext.mk₀ ((G).map φ)).comp ξ (zero_add n)) =
      (G).map (homologyMap (schemeModuleReflectedInternalHomMap g N) n)
        (schemeModuleAffineOpenExtEquiv hU K A N d e hK hD v n ξ) := by
  let K₀ : CochainComplex (ModuleCat.{u} SecRing) ℤ := (G₁).obj K
  let D := schemeModuleReflectedInternalHom K N
  let a : K₀ ⟶ K₀ := (G₁).map g
  let b := schemeModuleReflectedInternalHomMap g N
  let e₀ := schemeModuleAffineOpenResolutionIso hU K A hK e
  let δ := schemeModuleAffineOpenReflectedDualIso hU K N hK v
  let γ := schemeModuleAffineOpenSectionsHomologyIso hU D n hD
  have h₀ : homologyMap a 0 ≫ e₀.hom = e₀.hom ≫ (G).map φ := by
    let z := schemeModuleAffineOpenSectionsHomologyIso hU K 0 hK
    change homologyMap a 0 ≫ z.hom ≫ (G).map e.hom = (z.hom ≫ (G).map e.hom) ≫ (G).map φ
    rw [reassoc_of% schemeModuleAffineOpenSectionsHomologyIso_naturality hU g 0 hK hK,
      Category.assoc, ← (G).map_comp, hg, (G).map_comp]
  have h1 := extLinearEquivOfBoundedReflectedDual_precomp K₀ K₀ d d ((G).obj A) ((G).obj A) n
    e₀ e₀ a ((G).map φ) h₀ ξ
  have h2 : cochainLinearDualMap a ≫ δ.inv = δ.inv ≫ (G₁).map b := by
    apply (cancel_epi δ.hom).mp
    rw [δ.hom_inv_id_assoc, ← Category.assoc, ← schemeModuleAffineOpenReflectedDualIso_naturality hU K N g hK v,
      Category.assoc, δ.hom_inv_id, Category.comp_id]
  let u := extLinearEquivOfBoundedReflectedDual K₀ d ((G).obj A) n e₀
  change γ.hom (homologyMap δ.inv n (u ((Ext.mk₀ ((G).map φ)).comp ξ (zero_add n)))) =
    (G).map (homologyMap b n) (γ.hom (homologyMap δ.inv n (u ξ)))
  have hPairEval := congrArg (fun (z : cochainLinearDual K₀ ⟶ (G₁).obj D) ↦ homologyMap z n (u ξ)) h2
  rw [h1]
  have hPair' : homologyMap δ.inv n (homologyMap (cochainLinearDualMap a) n (u ξ)) =
      homologyMap ((G₁).map b) n (homologyMap δ.inv n (u ξ)) := by
    simpa only [homologyMap_comp, ModuleCat.comp_apply] using hPairEval
  rw [hPair']
  exact congrArg (fun z ↦ z (homologyMap δ.inv n (u ξ)))
    (schemeModuleAffineOpenSectionsHomologyIso_naturality hU b n hD hD)

end QtSelection.Geometry.Canonical
