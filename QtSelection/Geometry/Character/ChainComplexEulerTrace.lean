import QtSelection.Geometry.Character.LinearChainModuleHomology

/-!
# Euler traces of categorical chain endomorphisms
-/

noncomputable section

open CategoryTheory

namespace QtSelection.Geometry.Character

universe u v

variable {K : Type u} [Field K]
variable (C : ChainComplex (ModuleCat.{v} K) ℕ)

private def linearChainOfComplex : LinearChain K (fun p ↦ (C.X p : Type v)) where
  differential p := (C.d (p + 1) p).hom
  differential_squared_zero p x :=
    DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp (C.d_comp_d (p + 2) (p + 1) p)) x

private def linearChainComplexIso : (linearChainOfComplex C).toChainComplex ≅ C :=
  HomologicalComplex.Hom.isoOfComponents (fun p ↦ Iso.refl (C.X p)) (by
    intro i j hij
    have h : j + 1 = i := hij
    subst i
    simp only [LinearChain.toChainComplex_d_succ, linearChainOfComplex, ModuleCat.ofHom_hom]
    rfl)

private def linearActionOfChainMap (φ : C ⟶ C) : (linearChainOfComplex C).Action where
  term p := (φ.f p).hom
  commute p x :=
    DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp (φ.comm (p + 1) p)) x

private theorem linearChainComplexIso_intertwines (φ : C ⟶ C) :
    (linearActionOfChainMap C φ).toChainMap ≫ (linearChainComplexIso C).hom =
      (linearChainComplexIso C).hom ≫ φ := by
  apply HomologicalComplex.Hom.ext
  funext p
  change φ.f p ≫ 𝟙 (C.X p) = 𝟙 (C.X p) ≫ φ.f p
  simp

private theorem trace_homologyMap_linearActionOfChainMap (φ : C ⟶ C) (p : ℕ) :
    LinearMap.trace K (C.homology p) (HomologicalComplex.homologyMap φ p).hom =
      LinearMap.trace K ((linearChainOfComplex C).homology p)
        ((linearActionOfChainMap C φ).onHomology p) := by
  let F := HomologicalComplex.homologyFunctor (ModuleCat.{v} K) (ComplexShape.down ℕ) p
  let i := F.mapIso (linearChainComplexIso C)
  let e := i.toLinearEquiv
  let g := (F.map (linearActionOfChainMap C φ).toChainMap).hom
  let f := (F.map φ).hom
  have he : e.toLinearMap.comp g = f.comp e.toLinearMap := by
    apply ModuleCat.hom_ext_iff.mp
    change F.map (linearActionOfChainMap C φ).toChainMap ≫ F.map (linearChainComplexIso C).hom =
      F.map (linearChainComplexIso C).hom ≫ F.map φ
    rw [← F.map_comp, ← F.map_comp, linearChainComplexIso_intertwines]
  have h : e.conj g = f := by
    rw [LinearEquiv.conj_apply, he, LinearMap.comp_assoc]
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  change LinearMap.trace K (F.obj C) f = _
  rw [← h, LinearMap.trace_conj']
  exact LinearChain.Action.trace_homologyMap (linearActionOfChainMap C φ) p

variable [∀ p, FiniteDimensional K (C.X p)]

/-- A finite categorical chain endomorphism has the same alternating trace on its
terms and on its categorical homology. -/
theorem chainComplex_alternating_trace_eq_homology (φ : C ⟶ C) (N : ℕ)
    (hN : C.d (N + 1) N = 0) :
    (∑ p ∈ Finset.range (N + 1), (-1 : K) ^ p * LinearMap.trace K (C.X p) (φ.f p).hom) =
    ∑ p ∈ Finset.range (N + 1), (-1 : K) ^ p *
      LinearMap.trace K (C.homology p) (HomologicalComplex.homologyMap φ p).hom := by
  simp_rw [trace_homologyMap_linearActionOfChainMap C φ]
  exact (linearActionOfChainMap C φ).alternating_trace_eq_homology N (congrArg ModuleCat.Hom.hom hN)

/-- Weighted Euler traces commute with categorical homology. -/
theorem chainComplex_weighted_alternating_trace_eq_homology {ι : Type*} [Fintype ι]
    (φ : ι → (C ⟶ C)) (w : ι → K) (N : ℕ) (hN : C.d (N + 1) N = 0) :
    (∑ p ∈ Finset.range (N + 1), (-1 : K) ^ p *
      ∑ g, w g * LinearMap.trace K (C.X p) ((φ g).f p).hom) =
    ∑ p ∈ Finset.range (N + 1), (-1 : K) ^ p *
      ∑ g, w g * LinearMap.trace K (C.homology p) (HomologicalComplex.homologyMap (φ g) p).hom := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.range (N + 1))]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  simp only [mul_left_comm ((-1 : K) ^ _) (w g), ← Finset.mul_sum]
  rw [chainComplex_alternating_trace_eq_homology C (φ g) N hN]

end QtSelection.Geometry.Character
