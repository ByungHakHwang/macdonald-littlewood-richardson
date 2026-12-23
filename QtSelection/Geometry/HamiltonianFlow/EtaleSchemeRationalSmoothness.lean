import QtSelection.Geometry.HamiltonianFlow.EtaleRationalSmoothness
import QtSelection.Geometry.HamiltonianFlow.AffineSmoothnessBridge
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Étale descent of smoothness at rational scheme points
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.HamiltonianFlow

universe u

/-- If a rational point is smooth over the field on an étale neighbourhood,
then its image is smooth over the field. -/
theorem mem_smoothLocus_of_etale_at_rational
    {K : Type u} [NontriviallyNormedField K] {X Y : Scheme.{u}}
    (f : X ⟶ Y) [Etale f] (g : Y ⟶ Spec (CommRingCat.of K)) [LocallyOfFinitePresentation g]
    (x : Spec (CommRingCat.of K) ⟶ X) (hx : x ≫ f ≫ g = 𝟙 _)
    (hSmooth : x (default : PrimeSpectrum K) ∈ (f ≫ g).smoothLocus) :
    f (x (default : PrimeSpectrum K)) ∈ g.smoothLocus := by
  let x₀ := x (default : PrimeSpectrum K)
  obtain ⟨U, hU, hu, _⟩ := exists_isAffineOpen_mem_and_subset
    (X := Y) (x := f x₀) (U := ⊤) (by trivial)
  obtain ⟨V, hV, hv, hVU⟩ := exists_isAffineOpen_mem_and_subset
    (X := X) (x := x₀) (U := f ⁻¹ᵁ U) hu
  have hRange : Set.range x ⊆ Set.range hV.fromSpec := by
    rw [hV.range_fromSpec]
    rintro _ ⟨p, rfl⟩
    change PrimeSpectrum K at p
    have hp : p = default := Subsingleton.elim _ _
    rw [hp]
    exact hv
  let xloc := IsOpenImmersion.lift hV.fromSpec x hRange
  have hxloc : xloc ≫ hV.fromSpec = x := IsOpenImmersion.lift_fac _ _ _
  let xmap := Spec.preimage xloc
  have hxmap : Spec.map xmap = xloc := Spec.map_preimage xloc
  let A := Γ(Y, U)
  let B := Γ(X, V)
  let a := Spec.preimage (hU.fromSpec ≫ g)
  let b := Spec.preimage (hV.fromSpec ≫ f ≫ g)
  have ha : Spec.map a = hU.fromSpec ≫ g := Spec.map_preimage _
  have hb : Spec.map b = hV.fromSpec ≫ f ≫ g := Spec.map_preimage _
  let : Algebra K A := a.hom.toAlgebra
  let : Algebra K B := b.hom.toAlgebra
  let : Algebra.FinitePresentation K A := (LocallyOfFinitePresentation.SpecMap_iff a).mp
    (ha.symm ▸ (inferInstance : LocallyOfFinitePresentation (hU.fromSpec ≫ g)))
  let : Algebra.FinitePresentation K B := (LocallyOfFinitePresentation.SpecMap_iff b).mp
    (hb.symm ▸ (inferInstance : LocallyOfFinitePresentation (hV.fromSpec ≫ f ≫ g)))
  let ρ := f.appLE U V hVU
  have hChart : Spec.map ρ ≫ hU.fromSpec = hV.fromSpec ≫ f :=
    IsAffineOpen.SpecMap_appLE_fromSpec f hU hV hVU
  have hComm : a ≫ ρ = b := by
    apply Spec.map_injective
    rw [Spec.map_comp, ha, ← Category.assoc, hChart, Category.assoc, hb]
  let F : A →ₐ[K] B :=
    ⟨ρ.hom, fun k ↦ DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hComm) k⟩
  have hPt : b ≫ xmap = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_id, hxmap, hb, ← Category.assoc xloc, hxloc]
    exact hx
  let e' : B →ₐ[K] K :=
    ⟨xmap.hom, fun k ↦ DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hPt) k⟩
  let e := e'.comp F
  let q : PrimeSpectrum B := ⟨RingHom.ker e'.toRingHom, RingHom.ker_isPrime e'.toRingHom⟩
  let p : PrimeSpectrum A := ⟨RingHom.ker e.toRingHom, RingHom.ker_isPrime e.toRingHom⟩
  have hMapPoint : xloc (default : PrimeSpectrum K) = Spec.map xmap (default : PrimeSpectrum K) :=
    congrArg (fun j : Spec (CommRingCat.of K) ⟶ Spec B ↦ j (default : PrimeSpectrum K)) hxmap.symm
  have hKerPoint : Spec.map xmap (default : PrimeSpectrum K) = q := by
    change PrimeSpectrum.comap xmap.hom (default : PrimeSpectrum K) = q
    rw [show (default : PrimeSpectrum K) = ⊥ from Subsingleton.elim _ _]
    exact PrimeSpectrum.ext rfl
  have hq := hMapPoint.trans hKerPoint
  have hp : Spec.map ρ q = p := PrimeSpectrum.ext rfl
  have hqImg : hV.fromSpec q = x₀ := by
    calc
      _ = hV.fromSpec (xloc (default : PrimeSpectrum K)) := congrArg hV.fromSpec hq.symm
      _ = (xloc ≫ hV.fromSpec) (default : PrimeSpectrum K) :=
        (Scheme.Hom.comp_apply _ _ _).symm
      _ = _ := congrArg (· (default : PrimeSpectrum K)) hxloc
  have hpImg : hU.fromSpec p = f x₀ := by
    calc
      _ = hU.fromSpec (Spec.map ρ q) := congrArg hU.fromSpec hp.symm
      _ = (Spec.map ρ ≫ hU.fromSpec) q := (Scheme.Hom.comp_apply _ _ _).symm
      _ = (hV.fromSpec ≫ f) q := congrArg (· q) hChart
      _ = f (hV.fromSpec q) := Scheme.Hom.comp_apply _ _ _
      _ = _ := congrArg f hqImg
  let : q.asIdeal.IsPrime := q.isPrime
  let : p.asIdeal.IsPrime := p.isPrime
  have hLocal : Algebra.IsSmoothAt K q.asIdeal := by
    apply (mem_smoothLocus_openAffine_iff (f ≫ g) hV.fromSpec hb.symm q).mp
    rwa [hqImg]
  have hLocal' : Algebra.IsSmoothAt K p.asIdeal :=
    isSmoothAt_of_etale_rational F (f.etale_appLE hU hV hVU) e' hLocal
  have h := (mem_smoothLocus_openAffine_iff g hU.fromSpec ha.symm p).mpr hLocal'
  rwa [hpImg] at h

end QtSelection.Geometry.HamiltonianFlow
