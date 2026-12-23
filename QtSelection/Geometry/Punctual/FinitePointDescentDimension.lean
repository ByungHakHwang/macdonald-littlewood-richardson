import QtSelection.Geometry.MonomialChart.Atlas.PrincipalOpen
import QtSelection.Geometry.Punctual.AffineAmbientDimension
import QtSelection.Geometry.Punctual.OpenCoverDimension
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Dimension bounds from fields of definition of images of geometric points
-/

noncomputable section

namespace QtSelection.Geometry.Punctual

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

/-- For a finite type algebra integral over an ambient algebra, a uniform
transcendence bound on the fields containing the ambient images bounds the
Krull dimension. Testing over algebraically closed extensions suffices. -/
theorem ringKrullDim_le_of_integral_geometricPoint_descent {K A B : Type u}
    [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B] [Algebra.FiniteType K B]
    (f : A →ₐ[K] B) (hf : f.IsIntegral) (d : ℕ)
    (h : ∀ (L : Type u) [Field L] [IsAlgClosed L] [Algebra K L] (g : B →ₐ[K] L),
      ∃ E : IntermediateField K L, Algebra.trdeg K E ≤ d ∧ ∀ a, g (f a) ∈ E) :
    ringKrullDim B ≤ d := by
  refine ringKrullDim_le_of_prime_quotients (A := B) d fun p ↦ ?_
  let Q := B ⧸ p.asIdeal
  let F := FractionRing Q
  let L := AlgebraicClosure F
  let : Algebra K L := ((algebraMap F L).comp (algebraMap K F)).toAlgebra
  let j : F →ₐ[K] L := ⟨algebraMap F L, fun _ ↦ rfl⟩
  let g := j.comp (IsScalarTower.toAlgHom K Q F)
  have hg : Function.Injective g := (algebraMap F L).injective.comp (IsFractionRing.injective Q F)
  let q : B →ₐ[K] Q := Ideal.Quotient.mkₐ K p.asIdeal
  have hq : q.IsIntegral := RingHom.isIntegral_of_surjective q.toRingHom
    (Ideal.Quotient.mkₐ_surjective K p.asIdeal)
  have hInt : (q.comp f).IsIntegral := RingHom.IsIntegral.trans f.toRingHom q.toRingHom hf hq
  obtain ⟨E, hE, hDescent⟩ := h L (g.comp q)
  exact ringKrullDim_le_of_integral_ambient_range (q.comp f) hInt g hg E hDescent hE

private theorem topologicalKrullDim_le_of_affine_finite_geometricPoint_descent
    {K : Type u} [Field K] {A B : CommRingCat.{u}} (f : Spec B ⟶ Spec A) (π : Spec A ⟶ Spec ↧K)
    [IsFinite f] [LocallyOfFiniteType π] (d : ℕ)
    (h : ∀ (L : Type u) [Field L] [IsAlgClosed L] [Algebra K L] (x : Spec ↧L ⟶ Spec B),
      x ≫ (f ≫ π) = Spec.algebraMap K L →
      ∃ (E : IntermediateField K L) (y : Spec ↧E ⟶ Spec A),
        Algebra.trdeg K E ≤ d ∧ Spec.algebraMap E L ≫ y = x ≫ f) :
    topologicalKrullDim (Spec B) ≤ d := by
  let a : Algebra K A := (Spec.preimage π).hom.toAlgebra
  let b : Algebra K B := (Spec.preimage (f ≫ π)).hom.toAlgebra
  let g : A →ₐ[K] B :=
    { __ := (Spec.preimage f).hom
      commutes' := fun x ↦ by
        change (Spec.preimage f).hom ((Spec.preimage π).hom x) = (Spec.preimage (f ≫ π)).hom x
        rw [Spec.preimage_comp]
        rfl }
  have hB : Spec.algebraMap K B = f ≫ π := Spec.map_preimage (f ≫ π)
  have hG : Spec.map (CommRingCat.ofHom g.toRingHom) = f := Spec.map_preimage f
  have hComp : LocallyOfFiniteType (f ≫ π) := by infer_instance
  have hSpec : LocallyOfFiniteType (Spec.algebraMap K B) := by
    rw [hB]
    exact hComp
  let : Algebra.FiniteType K B := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hSpec)
  have hIntegral : g.IsIntegral := (IsIntegralHom.SpecMap_iff).mp
    (hG.symm ▸ inferInstanceAs (IsIntegralHom f))
  change topologicalKrullDim (PrimeSpectrum B) ≤ d
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim B]
  apply ringKrullDim_le_of_integral_geometricPoint_descent g hIntegral d
  intro L _ _ _ γ
  let x := Spec.map (CommRingCat.ofHom γ.toRingHom)
  have hx : x ≫ (f ≫ π) = Spec.algebraMap K L := by
    rw [← hB]
    exact spec_algHom_comp_algebraMap γ
  obtain ⟨E, y, hE, hDesc⟩ := h L x hx
  refine ⟨E, hE, fun r ↦ ?_⟩
  rw [← hG, ← Spec.map_preimage y] at hDesc
  change Spec.map (CommRingCat.ofHom (algebraMap E L)) ≫ Spec.map (Spec.preimage y) =
    Spec.map (CommRingCat.ofHom γ.toRingHom) ≫ Spec.map (CommRingCat.ofHom g.toRingHom) at hDesc
  rw [← Spec.map_comp, ← Spec.map_comp] at hDesc
  have hRing := congrArg CommRingCat.Hom.hom (Spec.map_injective hDesc)
  let z := (Spec.preimage y).hom r
  have hz : (algebraMap E L) z = γ (g r) := DFunLike.congr_fun hRing r
  exact hz ▸ z.property

/-- A finite map to a scheme locally of finite type over a field has
source dimension at most `d` if every geometric point has image defined
over a field of transcendence degree at most `d`. -/
theorem topologicalKrullDim_le_of_finite_fieldPoint_descent
    {K : Type u} [Field K] {X Y : Scheme.{u}} (f : X ⟶ Y) (π : Y ⟶ Spec ↧K)
    [IsFinite f] [LocallyOfFiniteType π] (d : ℕ)
    (h : ∀ (L : Type u) [Field L] [IsAlgClosed L] [Algebra K L] (x : Spec ↧L ⟶ X),
      (x ≫ f) ≫ π = Spec.algebraMap K L →
      ∃ (E : IntermediateField K L) (y : Spec ↧E ⟶ Y),
        Algebra.trdeg K E ≤ d ∧ Spec.algebraMap E L ≫ y = x ≫ f) :
    topologicalKrullDim X ≤ d := by
  let 𝒰 := Y.affineOpenCover
  let 𝒲 : X.OpenCover := 𝒰.openCover.pullback₁ f
  let W (i : 𝒲.I₀) : 𝒲.X i → X := 𝒲.f i
  have hOpen (i : 𝒲.I₀) : Topology.IsOpenEmbedding (W i) := by
    let : IsOpenImmersion (𝒲.f i) := 𝒲.map_prop i
    exact (𝒲.f i).isOpenEmbedding
  rw [topologicalKrullDim_eq_iSup_of_openCover W hOpen (fun x ↦ 𝒲.exists_eq x)]
  refine iSup_le fun i ↦ ?_
  let j := 𝒰.f i
  let p : 𝒲.X i ⟶ Spec (𝒰.X i) := 𝒰.openCover.pullbackHom f i
  let : IsFinite p := by
    change IsFinite (pullback.snd f (𝒰.f i))
    infer_instance
  let : IsOpenImmersion j := 𝒰.map_prop i
  let : IsAffine (𝒲.X i) := isAffine_of_isAffineHom p
  let e := (𝒲.X i).isoSpec
  let g := e.inv ≫ p
  let a := e.inv ≫ 𝒲.f i
  let πA := j ≫ π
  have hSquare : p ≫ j = 𝒲.f i ≫ f := 𝒰.openCover.pullbackHom_map f i
  have ha : a ≫ f = g ≫ j := by
    calc
      a ≫ f = e.inv ≫ (𝒲.f i ≫ f) := Category.assoc _ _ _
      _ = e.inv ≫ (p ≫ j) := by rw [hSquare]
      _ = g ≫ j := (Category.assoc _ _ _).symm
  let : IsFinite g := by dsimp only [g]; infer_instance
  let : LocallyOfFiniteType πA := by dsimp only [πA]; infer_instance
  rw [IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph]
  apply topologicalKrullDim_le_of_affine_finite_geometricPoint_descent g πA d
  intro L _ _ _ x hx
  have hx' : ((x ≫ a) ≫ f) ≫ π = Spec.algebraMap K L := by
    calc
      ((x ≫ a) ≫ f) ≫ π = x ≫ (a ≫ f) ≫ π := by simp only [Category.assoc]
      _ = x ≫ (g ≫ πA) := by rw [ha, Category.assoc]
      _ = _ := hx
  obtain ⟨E, y, hE, hy⟩ := h L (x ≫ a) hx'
  let t := Spec.algebraMap E L
  have hy' : t ≫ y = (x ≫ g) ≫ j := by
    calc
      t ≫ y = (x ≫ a) ≫ f := hy
      _ = x ≫ (a ≫ f) := Category.assoc _ _ _
      _ = x ≫ (g ≫ j) := by rw [ha]
      _ = (x ≫ g) ≫ j := (Category.assoc _ _ _).symm
  have hr : Set.range y ⊆ Set.range j := by
    rintro _ ⟨z, rfl⟩
    let v : Spec ↧L := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum L)
    have hz : t v = z := Subsingleton.elim _ _
    refine ⟨(x ≫ g) v, ?_⟩
    exact (congrArg (fun m : Spec ↧L ⟶ Y ↦ m v) hy').symm.trans (congrArg y hz)
  let y' := IsOpenImmersion.lift j y hr
  refine ⟨E, y', hE, ?_⟩
  apply (cancel_mono j).mp
  rw [Category.assoc, IsOpenImmersion.lift_fac]
  exact hy'

end QtSelection.Geometry.Punctual
