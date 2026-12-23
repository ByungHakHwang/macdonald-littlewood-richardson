import QtSelection.ContentRule.WedgeSplittingLocal
import QtSelection.Geometry.HamiltonianFlow.HilbertUnionGraph

/-!
# The exterior power identity

Let `Δ` be the map that splits `2d` variables into two sets of `d` variables. This file proves that
`Δ` maps the exterior power of the output ideal of a point of the union graph into the tensor
product of the exterior powers of the two input ideals. It also proves the consequence for the
matrices of minors of bases of the three ideals.

Let `k` be a noetherian ring, `S` a `k`-algebra and `F, G, H` families of ideals of `S[x, y]`
whose point of the triple product factors through the schematic image of the union graph
`hilbertUnionGraphMap k n m`. For `g_0, …, g_{2d-1}` in the output ideal of degree below `N`
in `y`, `splitDet_mem_wedgeIdeal_of_image` shows that the quotient of `det (g_j(y_i))` by
`∏ (y''_j - y'_i)` lies in `∏_i I₁(y'_i) ∏_j I₂(y''_j)`. Over a `ℚ`-algebra `k`,
`mulVec_mem_wedgeSpan_of_image` gives `Δ (⋀^{2d} I₃) ⊆ ⋀^d I₁ ⊗ ⋀^d I₂` on the coordinates of the
first `N` rows, where `Δ` has the Littlewood–Richardson coefficients `splitMatrix` as entries.
The statement holds for every `S`, and `image_point_baseChange` shows that the hypothesis is
stable under base change.

The proof works on charts with Ferrers monomial bases (`exists_ferrers_chart`). On a chart, the
coefficients that measure the failure of the inclusion vanish at the points of the union graph,
where the inputs are coprime with the output as their intersection, hence on its schematic image
(`image_point_eq_zero`). The inclusion is local on `S`.

For blocks `Ψ₁, Ψ₂, Ψ₃` of bases of the three ideals in the basis `y^i`,
`exists_splitMatrix_mul_minors` gives `Δ ⋀^{2d} Ψ₃ = (⋀^d Ψ₁ ⊗ ⋀^d Ψ₂) P` with `P` over `S[x]`,
and `exists_minors_inv_mul_splitMatrix_mul_minors` shows that
`(⋀^d Ψ₁^{-1} ⊗ ⋀^d Ψ₂^{-1}) Δ ⋀^{2d} Ψ₃` has polynomial entries in `x`. Here `minors r Ψ` is
the matrix of `r × r` minors, which is multiplicative by the Cauchy–Binet formula.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Matrix
open scoped Kronecker

namespace QtSelection.ContentRule

universe u

/-- Elements of the ring of an affine open that vanish at all points of `U` vanish at all points
of the schematic image of `U`. -/
theorem image_point_eq_zero {X U : Scheme.{u}} (f : U ⟶ X) [QuasiCompact f] {W : X.Opens}
    (hW : IsAffineOpen W) (c : Γ(X, W))
    (hU : ∀ (T : CommRingCat.{u}) (v : Spec T ⟶ U) (ψ : Γ(X, W) ⟶ T),
      v ≫ f = Spec.map ψ ≫ hW.fromSpec → ψ.hom c = 0)
    {S : CommRingCat.{u}} (φ : Γ(X, W) ⟶ S)
    (hφ : ∃ a : Spec S ⟶ f.image, a ≫ f.imageι = Spec.map φ ≫ hW.fromSpec) : φ.hom c = 0 := by
  have h₁ : (f.app W).hom c = 0 := by
    apply U.IsSheaf.section_ext
    intro x hx
    obtain ⟨V, hV, hxV, hVW⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp U.isBasis_affineOpens hx
    refine ⟨V, hVW, hxV, ?_⟩
    rw [map_zero]
    have := hU _ hV.fromSpec (f.appLE W V hVW)
      (IsAffineOpen.SpecMap_appLE_fromSpec f hW hV hVW).symm
    simpa [Scheme.Hom.appLE] using this
  have h₂ : c ∈ f.ker.ideal ⟨W, hW⟩ := by
    rw [Scheme.Hom.ker_apply]
    exact h₁
  obtain ⟨a, ha⟩ := hφ
  have h₃ : f.ker ≤ (Spec.map φ ≫ hW.fromSpec).ker := by
    rw [← ha, ← Scheme.IdealSheafData.ker_subschemeι f.ker]
    exact Scheme.Hom.le_ker_comp _ _
  have h₄ := Scheme.Hom.ideal_ker_le _ _ (h₃ _ h₂)
  rw [RingHom.mem_ker] at h₄
  have h₅ : ((Spec.map φ ≫ hW.fromSpec).appLE W ⊤ (by simp)).hom c = 0 := by
    rw [Scheme.Hom.appLE, CommRingCat.comp_apply]
    exact (congrArg _ h₄).trans (map_zero _)
  rw [← Scheme.Hom.appLE_comp_appLE (Spec.map φ) hW.fromSpec W ⊤ ⊤ (by simp) le_rfl] at h₅
  have h₆ : hW.fromSpec.appLE W ⊤ (by simp) = (Scheme.ΓSpecIso Γ(X, W)).inv := by
    rw [Scheme.Hom.appLE, IsAffineOpen.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
    convert Category.comp_id _
    exact CategoryTheory.Functor.map_id _ _
  have h₇ : (Spec.map φ).appLE ⊤ ⊤ le_rfl = (Spec.map φ).appTop :=
    (Scheme.Hom.app_eq_appLE _).symm
  rw [h₆, h₇, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply] at h₅
  have := congrArg (Scheme.ΓSpecIso S).hom.hom h₅
  rwa [← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply, map_zero] at this

section Charts

set_option backward.isDefEq.respectTransparency false

open Geometry Geometry.MonomialChart Geometry.MonomialChart.Atlas Geometry.QuadraticChart

variable {k : Type u} [CommRing k] {n m l : ℕ}

private theorem familyToHilbert_natural {R R' : Type u} [CommRing R] [CommRing R'] [Algebra k R]
    [Algebra k R'] (F : AffineFamily PlaneVar R n) (a : R →ₐ[k] R') :
    familyToHilbert k (F.baseChange a.toRingHom) =
      Spec.map (CommRingCat.ofHom a.toRingHom) ≫ familyToHilbert k F :=
  congrArg Subtype.val <| congrArg (fun f ↦ f F) <|
    (hilbertFamilyNaturalIso k n).hom.naturality (CommAlgCat.ofHom a)

/-- The points of three families are compatible with a change of the base. -/
private theorem hilbertFamilyTriple_natural {R R' : Type u} [CommRing R] [CommRing R']
    [Algebra k R] [Algebra k R'] (F : AffineFamily PlaneVar R n)
    (G : AffineFamily PlaneVar R m) (H : AffineFamily PlaneVar R l) (a : R →ₐ[k] R') :
    hilbertFamilyTriple k (F.baseChange a.toRingHom) (G.baseChange a.toRingHom)
        (H.baseChange a.toRingHom) =
      Spec.map (CommRingCat.ofHom a.toRingHom) ≫ hilbertFamilyTriple k F G H := by
  apply pullback.hom_ext
  · rw [Category.assoc, hilbertFamilyTriple_fst, hilbertFamilyTriple_fst]
    apply pullback.hom_ext
    · rw [Category.assoc, hilbertFamilyPair_fst, hilbertFamilyPair_fst, familyToHilbert_natural]
    · rw [Category.assoc, hilbertFamilyPair_snd, hilbertFamilyPair_snd, familyToHilbert_natural]
  · rw [Category.assoc, hilbertFamilyTriple_snd, hilbertFamilyTriple_snd, familyToHilbert_natural]

/-- Three families are determined by their point. -/
private theorem hilbertFamilyTriple_inj {R : Type u} [CommRing R] [Algebra k R]
    {F F' : AffineFamily PlaneVar R n} {G G' : AffineFamily PlaneVar R m}
    {H H' : AffineFamily PlaneVar R l}
    (h : hilbertFamilyTriple k F G H = hilbertFamilyTriple k F' G' H') :
    F = F' ∧ G = G' ∧ H = H' := by
  have h₁ := congrArg (· ≫ pullback.fst _ _) h
  have h₂ := congrArg (· ≫ pullback.snd _ _) h
  simp only [hilbertFamilyTriple_fst, hilbertFamilyTriple_snd] at h₁ h₂
  have h₃ := congrArg (· ≫ pullback.fst _ _) h₁
  have h₄ := congrArg (· ≫ pullback.snd _ _) h₁
  simp only [hilbertFamilyPair_fst, hilbertFamilyPair_snd] at h₃ h₄
  exact ⟨familyToHilbert_injective k h₃, familyToHilbert_injective k h₄,
    familyToHilbert_injective k h₂⟩

private theorem hasMonomialBasis_of_isUnit {R R' : Type u} [CommRing R] [CommRing R'] {n : ℕ}
    (F : AffineFamily PlaneVar R n) {D : YoungDiagram} {r : R}
    (h : HasMonomialBasis (fun c : D.cells ↦ c.val.swap)
      (F.baseChange (algebraMap R (Localization.Away r))).ideal)
    (ρ : R →+* R') (hr : IsUnit (ρ r)) :
    HasMonomialBasis (fun c : D.cells ↦ c.val.swap) (F.baseChange ρ).ideal := by
  have hρ : ρ = (IsLocalization.Away.lift r hr).comp (algebraMap R (Localization.Away r)) :=
    (IsLocalization.lift_comp _).symm
  rw [hρ, ← AffineFamily.baseChange_comp]
  exact AffineFamily.hasMonomialBasis_baseChange _ _ _ h

/-- Every point of the triple product has an affine neighbourhood on which the three universal
families have Ferrers monomial bases. -/
theorem exists_ferrers_chart (y : hilbertTriple k n m l) :
    ∃ (W : (hilbertTriple k n m l).Opens) (hW : IsAffineOpen W), y ∈ W ∧
      ∃ (_ : Algebra k Γ(hilbertTriple k n m l, W)),
        Spec.algebraMap k Γ(hilbertTriple k n m l, W) = hW.fromSpec ≫ hilbertTripleToBase k n m l ∧
        ∃ (F : AffineFamily PlaneVar Γ(hilbertTriple k n m l, W) n)
          (G : AffineFamily PlaneVar Γ(hilbertTriple k n m l, W) m)
          (H : AffineFamily PlaneVar Γ(hilbertTriple k n m l, W) l) (D₁ D₂ D₃ : YoungDiagram),
          hilbertFamilyTriple k F G H = hW.fromSpec ∧ D₃.card = l ∧
          HasMonomialBasis (fun c : D₁.cells ↦ c.val.swap) F.ideal ∧
          HasMonomialBasis (fun c : D₂.cells ↦ c.val.swap) G.ideal ∧
          HasMonomialBasis (fun c : D₃.cells ↦ c.val.swap) H.ideal := by
  obtain ⟨_, ⟨W₀, hW₀, rfl⟩, hyW₀, -⟩ :=
    (hilbertTriple k n m l).isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y)
      isOpen_univ
  let X := hilbertTriple k n m l
  let R₀ := Γ(X, W₀)
  let a₀ : CommRingCat.of k ⟶ R₀ := Spec.preimage (hW₀.fromSpec ≫ hilbertTripleToBase k n m l)
  let _ : Algebra k R₀ := a₀.hom.toAlgebra
  have hbase₀ : Spec.algebraMap k R₀ = hW₀.fromSpec ≫ hilbertTripleToBase k n m l := by
    change Spec.map (CommRingCat.ofHom a₀.hom) = _
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  obtain ⟨F₀, G₀, H₀, hFGH₀⟩ := exists_hilbertFamilyTriple_eq k hW₀.fromSpec hbase₀.symm
  obtain ⟨q, hq⟩ : y ∈ Set.range hW₀.fromSpec := by rwa [hW₀.range_fromSpec]
  obtain ⟨D₁, -, r₁, hr₁, hb₁⟩ := F₀.exists_away_ferrers_basis q
  obtain ⟨D₂, -, r₂, hr₂, hb₂⟩ := G₀.exists_away_ferrers_basis q
  obtain ⟨D₃, hD₃, r₃, hr₃, hb₃⟩ := H₀.exists_away_ferrers_basis q
  set r : R₀ := r₁ * r₂ * r₃
  have hr : r ∉ q.asIdeal := q.isPrime.mul_notMem (q.isPrime.mul_notMem hr₁ hr₂) hr₃
  refine ⟨X.basicOpen r, hW₀.basicOpen r, ?_, ?_⟩
  · rw [← hq]
    change q ∈ hW₀.fromSpec ⁻¹ᵁ X.basicOpen r
    rw [hW₀.fromSpec_preimage_basicOpen]
    exact hr
  let ρ : R₀ ⟶ Γ(X, X.basicOpen r) := X.presheaf.map (homOfLE (X.basicOpen_le r)).op
  let _ : Algebra k Γ(X, X.basicOpen r) := (ρ.hom.comp (algebraMap k R₀)).toAlgebra
  let ρ' : R₀ →ₐ[k] Γ(X, X.basicOpen r) := { ρ.hom with commutes' := fun _ ↦ rfl }
  have hρ : Spec.map ρ ≫ hW₀.fromSpec = (hW₀.basicOpen r).fromSpec :=
    IsAffineOpen.map_fromSpec _ _ _
  have hu : IsUnit (ρ.hom r) := X.toRingedSpace.isUnit_res_basicOpen r
  rw [map_mul, map_mul] at hu
  refine ⟨inferInstance, ?_, F₀.baseChange ρ.hom, G₀.baseChange ρ.hom, H₀.baseChange ρ.hom,
    D₁, D₂, D₃, ?_, hD₃, hasMonomialBasis_of_isUnit F₀ hb₁ ρ.hom
      (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hu)),
    hasMonomialBasis_of_isUnit G₀ hb₂ ρ.hom
      (isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hu)),
    hasMonomialBasis_of_isUnit H₀ hb₃ ρ.hom (isUnit_of_mul_isUnit_right hu)⟩
  · change Spec.map (CommRingCat.ofHom (algebraMap k R₀) ≫ ρ) = _
    rw [Spec.map_comp, ← hρ, Category.assoc]
    congr 1
  · rw [← hρ, ← hFGH₀]
    exact hilbertFamilyTriple_natural F₀ G₀ H₀ ρ'

/-- Points of the schematic image of the union graph are stable under base change. -/
theorem image_point_baseChange {S S' : Type u} [CommRing S] [CommRing S'] [Algebra k S]
    [Algebra k S'] {F : AffineFamily PlaneVar S n} {G : AffineFamily PlaneVar S m}
    {H : AffineFamily PlaneVar S (n + m)}
    (hx : ∃ a : Spec (CommRingCat.of S) ⟶ (hilbertUnionGraphMap k n m).image,
      a ≫ (hilbertUnionGraphMap k n m).imageι = hilbertFamilyTriple k F G H)
    (ψ : S →ₐ[k] S') :
    ∃ a : Spec (CommRingCat.of S') ⟶ (hilbertUnionGraphMap k n m).image,
      a ≫ (hilbertUnionGraphMap k n m).imageι = hilbertFamilyTriple k
        (F.baseChange ψ.toRingHom) (G.baseChange ψ.toRingHom) (H.baseChange ψ.toRingHom) := by
  obtain ⟨a, ha⟩ := hx
  exact ⟨Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ a, by
    rw [Category.assoc, ha, hilbertFamilyTriple_natural]⟩

private theorem quasiCompact_graph [IsNoetherianRing k] (n m : ℕ) :
    QuasiCompact (hilbertUnionGraphMap k n m) := by
  let : IsNoetherian (hilbertInputPair k n m) :=
    { toIsLocallyNoetherian :=
        LocallyOfFiniteType.isLocallyNoetherian (hilbertInputPairToBase k n m)
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (hilbertInputPairToBase k n m) }
  let : NoetherianSpace (hilbertDisjointPairOpen k n m : Scheme) :=
    noetherianSpace_iff_isCompact.mpr (fun _ ↦
      (hilbertDisjointPairOpen k n m).ι.isOpenEmbedding.isEmbedding.isCompact_iff.mpr
        (NoetherianSpace.isCompact _))
  infer_instance

private theorem hilbertFamilyTriple_toBase {R : Type u} [CommRing R] [Algebra k R]
    (F : AffineFamily PlaneVar R n) (G : AffineFamily PlaneVar R m)
    (H : AffineFamily PlaneVar R l) :
    hilbertFamilyTriple k F G H ≫ hilbertTripleToBase k n m l = Spec.algebraMap k R := by
  simp only [hilbertTripleToBase, HamiltonianFlow.tripleProductToBase,
    hilbertFamilyTriple_fst_assoc]
  exact (hilbertFamilyPair_fst_assoc k F G _).trans (familyToHilbert_over_base k F)

/-- Near every point of an `S`-point of the schematic image of the union graph, the splitting
inclusion holds after a localization `S → S_s`. -/
theorem exists_away_splitDet_mem [IsNoetherianRing k] {S : Type u} [CommRing S] [Algebra k S]
    {F : AffineFamily PlaneVar S n} {G : AffineFamily PlaneVar S m}
    {H : AffineFamily PlaneVar S (n + m)}
    (hx : ∃ a : Spec (CommRingCat.of S) ⟶ (hilbertUnionGraphMap k n m).image,
      a ≫ (hilbertUnionGraphMap k n m).imageι = hilbertFamilyTriple k F G H)
    {N d : ℕ} (hN : n + m ≤ N) (p : PrimeSpectrum S) :
    ∃ s ∉ p.asIdeal, ∀ g : Fin (d + d) → Polynomial (Polynomial (Localization.Away s)),
      (∀ j, g j ∈ rowIdeal (H.baseChange (algebraMap S (Localization.Away s))).ideal) →
      (∀ j, (g j).degree < N) →
      splitDet N g ∈ wedgeIdeal d
        (rowIdeal (F.baseChange (algebraMap S (Localization.Away s))).ideal)
        (rowIdeal (G.baseChange (algebraMap S (Localization.Away s))).ideal) := by
  have := quasiCompact_graph (k := k) n m
  obtain ⟨a, ha⟩ := hx
  set x := hilbertFamilyTriple k F G H
  obtain ⟨W, hW, hyW, _, hbase, F', G', H', D₁, D₂, D₃, hFGH', hcard, hb₁, hb₂, hb₃⟩ :=
    exists_ferrers_chart (k := k) (n := n) (m := m) (l := n + m) (x (p : Spec (CommRingCat.of S)))
  have hD₃ : D₃.colLen 0 ≤ N := by
    refine le_trans ?_ (hcard.trans_le hN)
    rw [YoungDiagram.colLen_eq_card, YoungDiagram.card, YoungDiagram.col]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  obtain ⟨C, hC₁, hC₂⟩ := exists_chartCoeffs.{u, u} (d := d) F' G' H' hb₁ hb₂ hb₃ hD₃
  have hpW : (p : Spec (CommRingCat.of S)) ∈ x ⁻¹ᵁ W := hyW
  obtain ⟨_, ⟨s, rfl⟩, hps, hsW⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hpW (x ⁻¹ᵁ W).isOpen
  refine ⟨s, hps, ?_⟩
  let ι : Spec (CommRingCat.of (Localization.Away s)) ⟶ Spec (CommRingCat.of S) :=
    Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away s)))
  have hrange : Set.range (ι ≫ x).base ⊆ Set.range hW.fromSpec.base := by
    rw [hW.range_fromSpec]
    rintro _ ⟨z, rfl⟩
    apply hsW
    change PrimeSpectrum.comap (algebraMap S (Localization.Away s)) z ∈
      (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum S))
    rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away s) s]
    exact ⟨z, rfl⟩
  let g := IsOpenImmersion.lift hW.fromSpec (ι ≫ x) hrange
  have hg : g ≫ hW.fromSpec = ι ≫ x := IsOpenImmersion.lift_fac _ _ _
  let φ : Γ(hilbertTriple k n m (n + m), W) ⟶ CommRingCat.of (Localization.Away s) :=
    Spec.preimage g
  have hφ : Spec.map φ = g := Spec.map_preimage g
  have hφk : CommRingCat.ofHom (algebraMap k _) ≫ φ =
      CommRingCat.ofHom (algebraMap k (Localization.Away s)) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hφ]
    change g ≫ Spec.algebraMap k _ = _
    rw [hbase, ← Category.assoc, hg, Category.assoc, hilbertFamilyTriple_toBase]
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, IsScalarTower.algebraMap_eq k S
      (Localization.Away s)]
  let φ' : Γ(hilbertTriple k n m (n + m), W) →ₐ[k] Localization.Away s :=
    { φ.hom with commutes' := fun r ↦ congrArg (fun f ↦ f.hom r) hφk }
  have hfam : hilbertFamilyTriple k (F'.baseChange φ.hom) (G'.baseChange φ.hom)
      (H'.baseChange φ.hom) = hilbertFamilyTriple k
        (F.baseChange (algebraMap S (Localization.Away s)))
        (G.baseChange (algebraMap S (Localization.Away s)))
        (H.baseChange (algebraMap S (Localization.Away s))) := by
    rw [show φ.hom = φ'.toRingHom from rfl, hilbertFamilyTriple_natural F' G' H' φ',
      show algebraMap S (Localization.Away s) =
        (IsScalarTower.toAlgHom k S (Localization.Away s)).toRingHom from rfl,
      hilbertFamilyTriple_natural F G H, hFGH']
    change Spec.map φ ≫ _ = ι ≫ x
    rw [hφ, hg]
  obtain ⟨hF, hG, hH⟩ := hilbertFamilyTriple_inj hfam
  intro g' hg' hdeg
  rw [← hF, ← hG]
  rw [← hH] at hg'
  refine hC₂ (Localization.Away s) φ.hom (fun c hc ↦ ?_) g' hg' hdeg
  refine image_point_eq_zero (hilbertUnionGraphMap k n m) hW c ?_ φ
    ⟨ι ≫ a, by rw [Category.assoc, ha, hφ, hg]⟩
  intro T v ψ hv
  let _ : Algebra k T := (ψ.hom.comp (algebraMap k _)).toAlgebra
  let ψ' : Γ(hilbertTriple k n m (n + m), W) →ₐ[k] T := { ψ.hom with commutes' := fun _ ↦ rfl }
  have hfac : v ≫ hilbertUnionGraphMap k n m = hilbertFamilyTriple k (F'.baseChange ψ.hom)
      (G'.baseChange ψ.hom) (H'.baseChange ψ.hom) := by
    rw [hv, ← hFGH', show ψ.hom = ψ'.toRingHom from rfl, hilbertFamilyTriple_natural F' G' H' ψ']
    rfl
  obtain ⟨hc', hinf⟩ := (hilbertUnionGraph_factor_iff k _ _ _).mp ⟨v, hfac⟩
  exact hC₁ T ψ.hom hc' hinf c hc

end Charts

section Minors

variable {B : Type*} [CommRing B] {N : ℕ}

/-- The matrix `⋀^r Ψ` of the `r × r` minors of a square matrix, in the bases `e_K`. -/
def minors (r : ℕ) (Ψ : Matrix (Fin N) (Fin N) B) : Matrix (RowSet N r) (RowSet N r) B :=
  Matrix.of fun K K' ↦ (Ψ.submatrix (RowSet.row K) (RowSet.row K')).det

/-- The column `c` of a matrix in the basis `y^i`, as a polynomial in `y`. -/
def columnPoly (Ψ : Matrix (Fin N) (Fin N) B) (c : Fin N) : Polynomial B :=
  ∑ i : Fin N, Polynomial.monomial i (Ψ i c)

/-- The coefficients of a column polynomial are the entries of the column. -/
theorem coeff_columnPoly (Ψ : Matrix (Fin N) (Fin N) B) (c i : Fin N) :
    (columnPoly Ψ c).coeff i = Ψ i c := by
  rw [columnPoly, Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
  · exact Polynomial.coeff_monomial_same _ _
  · intro j _ hj
    rw [Polynomial.coeff_monomial, ite_eq_right fun h ↦ hj (Fin.ext h)]
  · simp

/-- Column polynomials of an `N × N` block have degree below `N`. -/
theorem degree_columnPoly_lt (Ψ : Matrix (Fin N) (Fin N) B) (c : Fin N) :
    (columnPoly Ψ c).degree < N := by
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe N)).mpr fun i _ ↦ ?_
  exact (Polynomial.degree_monomial_le _ _).trans_lt (WithBot.coe_lt_coe.mpr i.isLt)

/-- The coordinates of a wedge product of columns are minors. -/
theorem wedgeVec_columnPoly {r : ℕ} (Ψ : Matrix (Fin N) (Fin N) B) (K K' : RowSet N r) :
    wedgeVec N (fun j ↦ columnPoly Ψ (RowSet.row K j)) K' = minors r Ψ K' K := by
  simp [wedgeVec, minors, coeff_columnPoly, Matrix.submatrix]

/-- Cauchy–Binet: `⋀^r (Ψ Ψ') = ⋀^r Ψ ⋀^r Ψ'`. -/
theorem minors_mul {r : ℕ} (Ψ Ψ' : Matrix (Fin N) (Fin N) B) :
    minors r (Ψ * Ψ') = minors r Ψ * minors r Ψ' := by
  ext K K'
  rw [minors, Matrix.of_apply, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    LR.Horn.det_rectangular_mul_eq_sum_minors, Matrix.mul_apply]
  rfl

private theorem exists_notMem_of_ne {r : ℕ} {K K' : RowSet N r} (h : K ≠ K') :
    ∃ a, ∀ b, RowSet.row K a ≠ RowSet.row K' b := by
  have hsub : ¬ (K : Finset (Fin N)) ⊆ K' := fun hs ↦ h (Subtype.ext
    (Finset.eq_of_subset_of_card_le hs (by rw [K.2, K'.2])))
  obtain ⟨x, hxK, hxK'⟩ := Finset.not_subset.mp hsub
  obtain ⟨a, rfl⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem K x).mpr hxK
  refine ⟨a, fun b hb ↦ hxK' ?_⟩
  change RowSet.row K a ∈ (K' : Finset (Fin N))
  rw [hb]
  exact (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem K' _).mp ⟨b, rfl⟩

/-- `⋀^r 1 = 1`. -/
theorem minors_one {r : ℕ} : minors r (1 : Matrix (Fin N) (Fin N) B) = 1 := by
  ext K K'
  rw [minors, Matrix.of_apply, Matrix.one_apply]
  split_ifs with h
  · subst h
    rw [Matrix.submatrix_one _ (RowSet.row K).injective, Matrix.det_one]
  · obtain ⟨a, ha⟩ := exists_notMem_of_ne h
    exact Matrix.det_eq_zero_of_row_eq_zero a fun b ↦ Matrix.one_apply_ne (ha b)

/-- Minors commute with ring homomorphisms. -/
theorem minors_map {B' : Type*} [CommRing B'] {r : ℕ} (f : B →+* B')
    (Ψ : Matrix (Fin N) (Fin N) B) : minors r (Ψ.map f) = (minors r Ψ).map f := by
  ext K K'
  simp [minors, RingHom.map_det, Matrix.submatrix_map]

private theorem wedgeVec_eq_mulVec {d : ℕ} {Ψ : Matrix (Fin N) (Fin N) B}
    {a : Fin d → Polynomial B} {V : Matrix (Fin N) (Fin d) B}
    (h : ∀ i (k : Fin N), (a i).coeff k = (Ψ * V) k i) :
    wedgeVec N a = minors d Ψ *ᵥ fun I ↦ (V.submatrix (RowSet.row I) id).det := by
  ext I
  have hM : (Matrix.of fun a' b ↦ (a b).coeff (RowSet.row I a')) =
      Ψ.submatrix (RowSet.row I) id * V := by
    ext a' b
    rw [Matrix.of_apply, h, Matrix.mul_apply, Matrix.mul_apply]
    rfl
  rw [wedgeVec, hM, LR.Horn.det_rectangular_mul_eq_sum_minors, Matrix.mulVec, dotProduct]
  rfl

private theorem kronecker_mulVec_tensor {ι κ ι' κ' : Type*} [Fintype ι'] [Fintype κ']
    (A : Matrix ι ι' B) (A' : Matrix κ κ' B) (u : ι' → B) (v : κ' → B) :
    (A ⊗ₖ A') *ᵥ (fun p ↦ u p.1 * v p.2) = fun p ↦ (A *ᵥ u) p.1 * (A' *ᵥ v) p.2 := by
  ext p
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.kroneckerMap_apply]
  ring

end Minors

section Main

open Geometry Geometry.MonomialChart.Atlas Geometry.QuadraticChart

variable {k : Type u} [CommRing k] [IsNoetherianRing k] {n m : ℕ}

/-- **Splitting inclusion**, in polynomial form. For an `S`-point of the schematic image of the
union graph and `g_0, …, g_{2d-1}` in the output ideal, the quotient of `det (g_j(y_i))` by
`∏ (y''_j - y'_i)` lies in `∏_i I₁(y'_i) ∏_j I₂(y''_j)`. -/
theorem splitDet_mem_wedgeIdeal_of_image {S : Type u} [CommRing S] [Algebra k S]
    {F : AffineFamily PlaneVar S n} {G : AffineFamily PlaneVar S m}
    {H : AffineFamily PlaneVar S (n + m)}
    (hx : ∃ a : Spec (CommRingCat.of S) ⟶ (hilbertUnionGraphMap k n m).image,
      a ≫ (hilbertUnionGraphMap k n m).imageι = hilbertFamilyTriple k F G H)
    {N d : ℕ} {g : Fin (d + d) → Polynomial (Polynomial S)} (hg : ∀ j, g j ∈ rowIdeal H.ideal)
    (hdeg : ∀ j, (g j).degree < N) :
    splitDet N g ∈ wedgeIdeal d (rowIdeal F.ideal) (rowIdeal G.ideal) := by
  have hdeg' : ∀ j, (g j).degree < (max N (n + m) : ℕ) := fun j ↦
    (hdeg j).trans_le (by exact_mod_cast le_max_left _ _)
  rw [splitDet_eq_of_degree_lt hdeg hdeg']
  refine mem_of_forall_away fun p ↦ ?_
  obtain ⟨s, hs, h⟩ := exists_away_splitDet_mem (d := d) hx (le_max_right N (n + m)) p
  refine ⟨s, hs, ?_⟩
  have := h (fun j ↦ mapRows (algebraMap S (Localization.Away s)) (g j))
    (fun j ↦ map_mem_rowIdeal _ (hg j)) (fun j ↦ Polynomial.degree_map_le.trans_lt (hdeg' j))
  rwa [AffineFamily.baseChange_ideal, AffineFamily.baseChange_ideal, wedgeIdeal_map,
    ← map_splitDet] at this

/-- **Splitting inclusion.** For an `S`-point of the schematic image of the union
graph over a `ℚ`-algebra `k` and `g_0, …, g_{2d-1}` in the output ideal of degree below `N` in
`y`, the vector `Δ (g_0 ∧ ⋯ ∧ g_{2d-1})` of the coordinates in the basis `e_I ⊗ e_J` lies in the
`S[x]`-span of the vectors `(a_0 ∧ ⋯ ∧ a_{d-1}) ⊗ (b_0 ∧ ⋯ ∧ b_{d-1})` with all `a_i` in the
first input ideal and all `b_i` in the second. -/
theorem mulVec_mem_wedgeSpan_of_image [Algebra ℚ k] {S : Type u} [CommRing S] [Algebra k S]
    {F : AffineFamily PlaneVar S n} {G : AffineFamily PlaneVar S m}
    {H : AffineFamily PlaneVar S (n + m)}
    (hx : ∃ a : Spec (CommRingCat.of S) ⟶ (hilbertUnionGraphMap k n m).image,
      a ≫ (hilbertUnionGraphMap k n m).imageι = hilbertFamilyTriple k F G H)
    {N d : ℕ} {g : Fin (d + d) → Polynomial (Polynomial S)} (hg : ∀ j, g j ∈ rowIdeal H.ideal)
    (hdeg : ∀ j, (g j).degree < N) :
    splitMatrix (Polynomial S) d N *ᵥ wedgeVec N g ∈
      wedgeSpan N d (rowIdeal F.ideal) (rowIdeal G.ideal) := by
  let _ : Algebra ℚ (Polynomial S) :=
    ((algebraMap k (Polynomial S)).comp (algebraMap ℚ k)).toAlgebra
  exact mulVec_mem_wedgeSpan (splitDet_mem_wedgeIdeal_of_image hx hg hdeg)

/-- **Factorization of the minors.** Let `Ψ₁, Ψ₂, Ψ₃` (for `λ, μ, ν`) be `N × N` blocks
over `S[x]` in the basis `y^i`. If the columns of `Ψ₃` lie in the output ideal and every element
of each input ideal agrees below `y^N` with an `S[x]`-combination of the columns of `Ψ₁`,
respectively `Ψ₂`, then `Δ ⋀^{2d} Ψ₃ = (⋀^d Ψ₁ ⊗ ⋀^d Ψ₂) P` for a matrix `P` over `S[x]`. -/
theorem exists_splitMatrix_mul_minors [Algebra ℚ k] {S : Type u} [CommRing S] [Algebra k S]
    {F : AffineFamily PlaneVar S n} {G : AffineFamily PlaneVar S m}
    {H : AffineFamily PlaneVar S (n + m)}
    (hx : ∃ a : Spec (CommRingCat.of S) ⟶ (hilbertUnionGraphMap k n m).image,
      a ≫ (hilbertUnionGraphMap k n m).imageι = hilbertFamilyTriple k F G H)
    {N d : ℕ} {Ψ₁ Ψ₂ Ψ₃ : Matrix (Fin N) (Fin N) (Polynomial S)}
    (h₃ : ∀ c, columnPoly Ψ₃ c ∈ rowIdeal H.ideal)
    (h₁ : ∀ f ∈ rowIdeal F.ideal, ∃ v : Fin N → Polynomial S, ∀ i : Fin N,
      f.coeff i = (Ψ₁ *ᵥ v) i)
    (h₂ : ∀ f ∈ rowIdeal G.ideal, ∃ v : Fin N → Polynomial S, ∀ i : Fin N,
      f.coeff i = (Ψ₂ *ᵥ v) i) :
    ∃ P : Matrix (RowSet N d × RowSet N d) (RowSet N (d + d)) (Polynomial S),
      splitMatrix (Polynomial S) d N * minors (d + d) Ψ₃ = (minors d Ψ₁ ⊗ₖ minors d Ψ₂) * P := by
  have hcol (I : Ideal (Polynomial (Polynomial S))) (Ψ : Matrix (Fin N) (Fin N) (Polynomial S))
      (h : ∀ f ∈ I, ∃ v : Fin N → Polynomial S, ∀ i : Fin N, f.coeff i = (Ψ *ᵥ v) i)
      {a : Fin d → Polynomial (Polynomial S)} (ha : ∀ i, a i ∈ I) :
      ∃ u, wedgeVec N a = minors d Ψ *ᵥ u := by
    choose v hv using fun i ↦ h _ (ha i)
    refine ⟨_, wedgeVec_eq_mulVec (V := Matrix.of fun c i ↦ v i c) fun i k ↦ ?_⟩
    rw [hv i k]
    rfl
  have hspan : wedgeSpan N d (rowIdeal F.ideal) (rowIdeal G.ideal) ≤
      LinearMap.range (minors d Ψ₁ ⊗ₖ minors d Ψ₂).mulVecLin := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, b, ha, hb, rfl⟩
    obtain ⟨u, hu⟩ := hcol _ Ψ₁ h₁ ha
    obtain ⟨u', hu'⟩ := hcol _ Ψ₂ h₂ hb
    refine ⟨fun p ↦ u p.1 * u' p.2, ?_⟩
    rw [Matrix.mulVecLin_apply, kronecker_mulVec_tensor, ← hu, ← hu']
  choose P hP using fun K : RowSet N (d + d) ↦ hspan (mulVec_mem_wedgeSpan_of_image hx
    (g := fun j ↦ columnPoly Ψ₃ (RowSet.row K j)) (fun j ↦ h₃ _)
    (fun j ↦ degree_columnPoly_lt _ _))
  refine ⟨Matrix.of fun p K ↦ P K p, Matrix.ext fun p K ↦ ?_⟩
  have h := congrFun (hP K) p
  simp only [Matrix.mulVecLin_apply] at h
  rw [Matrix.mul_apply, Matrix.mul_apply]
  change (_ *ᵥ fun K' ↦ minors (d + d) Ψ₃ K' K) p = _
  rw [← funext (wedgeVec_columnPoly Ψ₃ K), ← h]
  rfl

/-- **Polynomial entries.** In the situation of `exists_splitMatrix_mul_minors`,
if the blocks become invertible over an `S[x]`-algebra `L`, for instance the Laurent polynomials,
then `(⋀^d Ψ₁^{-1} ⊗ ⋀^d Ψ₂^{-1}) Δ ⋀^{2d} Ψ₃` is the image of a matrix over `S[x]`. -/
theorem exists_minors_inv_mul_splitMatrix_mul_minors [Algebra ℚ k] {S : Type u} [CommRing S]
    [Algebra k S] {F : AffineFamily PlaneVar S n} {G : AffineFamily PlaneVar S m}
    {H : AffineFamily PlaneVar S (n + m)}
    (hx : ∃ a : Spec (CommRingCat.of S) ⟶ (hilbertUnionGraphMap k n m).image,
      a ≫ (hilbertUnionGraphMap k n m).imageι = hilbertFamilyTriple k F G H)
    {N d : ℕ} {Ψ₁ Ψ₂ Ψ₃ : Matrix (Fin N) (Fin N) (Polynomial S)}
    (h₃ : ∀ c, columnPoly Ψ₃ c ∈ rowIdeal H.ideal)
    (h₁ : ∀ f ∈ rowIdeal F.ideal, ∃ v : Fin N → Polynomial S, ∀ i : Fin N,
      f.coeff i = (Ψ₁ *ᵥ v) i)
    (h₂ : ∀ f ∈ rowIdeal G.ideal, ∃ v : Fin N → Polynomial S, ∀ i : Fin N,
      f.coeff i = (Ψ₂ *ᵥ v) i)
    {L : Type*} [CommRing L] (ι : Polynomial S →+* L) {Ψ₁' Ψ₂' : Matrix (Fin N) (Fin N) L}
    (h₁' : Ψ₁' * Ψ₁.map ι = 1) (h₂' : Ψ₂' * Ψ₂.map ι = 1) :
    ∃ P : Matrix (RowSet N d × RowSet N d) (RowSet N (d + d)) (Polynomial S),
      (minors d Ψ₁' ⊗ₖ minors d Ψ₂') * splitMatrix L d N * minors (d + d) (Ψ₃.map ι) =
        P.map ι := by
  obtain ⟨P, hP⟩ := exists_splitMatrix_mul_minors (d := d) hx h₃ h₁ h₂
  refine ⟨P, ?_⟩
  have hΔ : splitMatrix L d N = (splitMatrix (Polynomial S) d N).map ι := by
    ext p K
    simp [splitMatrix]
  have hk : (minors d Ψ₁ ⊗ₖ minors d Ψ₂).map ι = (minors d Ψ₁).map ι ⊗ₖ (minors d Ψ₂).map ι :=
    Matrix.ext fun _ _ ↦ by simp [Matrix.kroneckerMap_apply]
  rw [Matrix.mul_assoc, hΔ, minors_map, ← Matrix.map_mul, hP, Matrix.map_mul, hk,
    ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← minors_map, ← minors_map, ← minors_mul,
    ← minors_mul, h₁', h₂', minors_one, Matrix.one_kronecker_one, Matrix.one_mul]

end Main

end QtSelection.ContentRule
