import QtSelection.Geometry.HamiltonianFlow.HilbertUnionEmptySmoothness
import QtSelection.Geometry.Replication.NamedChartDerivation
import QtSelection.Macdonald.EmptyInput
import QtSelection.LR.Horn.IndexSets.Elementary

/-!
# Graph support and smoothness with an empty input
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.Replication

open MonomialChart.Atlas MonomialTangent QuadraticChart RowPolynomials QtSelection.Macdonald YoungDiagram


/-- An affine triple with an empty input lies on the union graph closure
precisely when its output ideal is the intersection of its input ideals. -/
theorem hilbertUnionGraphClosure_factor_iff_of_empty {K R : Type} [Field K] [CommRing R]
    [Algebra K R] {n m : ℕ} (hempty : n = 0 ∨ m = 0)
    (F : AffineFamily PlaneVar R n) (G : AffineFamily PlaneVar R m)
    (H : AffineFamily PlaneVar R (n + m)) :
    (∃ a : Spec (CommRingCat.of R) ⟶ (hilbertUnionGraphMap K n m).image,
      a ≫ (hilbertUnionGraphMap K n m).imageι = hilbertFamilyTriple K F G H) ↔
      H.ideal = F.ideal ⊓ G.ideal := by
  let f := hilbertUnionGraphMap K n m
  let : IsClosedImmersion f := isClosedImmersion_hilbertUnionGraph_of_empty K n m hempty
  have hCoprime : IsCoprime F.ideal G.ideal := by
    apply Ideal.isCoprime_iff_sup_eq.mpr
    rcases hempty with h | h
    · subst n
      rw [F.ideal_eq_top_of_length_zero, top_sup_eq]
    · subst m
      rw [G.ideal_eq_top_of_length_zero, sup_top_eq]
  rw [← (show (IsCoprime F.ideal G.ideal ∧ H.ideal = F.ideal ⊓ G.ideal) ↔
    H.ideal = F.ideal ⊓ G.ideal from and_iff_right hCoprime), ← hilbertUnionGraph_factor_iff K F G H]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a ≫ inv f.toImage, ?_⟩
    rw [Category.assoc]
    have hFac : inv f.toImage ≫ f = f.imageι :=
      (congrArg (inv f.toImage ≫ ·) (Scheme.Hom.toImage_imageι f)).symm.trans
        (IsIso.inv_hom_id_assoc _ _)
    exact (congrArg (a ≫ ·) hFac).trans ha
  · rintro ⟨a, ha⟩
    refine ⟨a ≫ f.toImage, ?_⟩
    rw [Category.assoc, Scheme.Hom.toImage_imageι]
    exact ha

private theorem closedPoint_mem_range_iff_factor {K : Type} [Field K]
    {X Y : Scheme} (j : X ⟶ Y) [IsClosedImmersion j] (p : Spec (CommRingCat.of K) ⟶ Y) :
    p (IsLocalRing.closedPoint K) ∈ Set.range j ↔
      ∃ a : Spec (CommRingCat.of K) ⟶ X, a ≫ j = p := by
  constructor
  · intro hp
    let : Surjective (pullback.fst p j) := ⟨by
      intro x
      change x ∈ Set.range (pullback.fst p j)
      rw [Scheme.Pullback.range_fst]
      change p x ∈ Set.range j
      simpa only [Subsingleton.elim x (IsLocalRing.closedPoint K)] using hp⟩
    let : IsIso (pullback.fst p j) := isIso_of_isClosedImmersion_of_surjective _
    refine ⟨inv (pullback.fst p j) ≫ pullback.snd p j, ?_⟩
    rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]
  · rintro ⟨a, rfl⟩
    exact ⟨a (IsLocalRing.closedPoint K), rfl⟩

private theorem diagramIdeal_injective (K : Type) [Field K] :
    Function.Injective (diagramIdeal K) := by
  intro D E heq
  ext c
  let e : Exponent := Finsupp.single 0 c.2 + Finsupp.single 1 c.1
  have he : (e 1, e 0) = c := by
    simp [e]
  have hm (L : YoungDiagram) :
      MvPolynomial.monomial e (1 : K) ∈ diagramIdeal K L ↔ c ∉ L := by
    rw [← he]
    constructor
    · intro h hc
      have hZero := (mem_diagramIdeal_iff K L _).mp h e hc
      simp at hZero
    · intro h
      exact monomial_mem_planeMonomialIdeal h
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, ← not_iff_not, ← hm D, heq, hm E]

private theorem namedDiagramIdeals_eq_iff {K : Type} [Field K] (D E : YoungDiagram) :
    (namedDiagramAffineFamily K D).ideal = (namedDiagramAffineFamily K E).ideal ↔ D = E := by
  rw [namedDiagramAffineFamily_ideal, namedDiagramAffineFamily_ideal]
  constructor
  · intro h
    apply diagramIdeal_injective K
    let e := (namedPlaneEquiv K).toRingEquiv
    have H := congrArg (Ideal.map e.symm.toRingHom) h
    change ((diagramIdeal K D).map e.toRingHom).map e.symm.toRingHom =
      ((diagramIdeal K E).map e.toRingHom).map e.symm.toRingHom at H
    have hMap (I : Ideal (MvPolynomial (Fin 2) K)) :
        (I.map e.toRingHom).map e.symm.toRingHom = I := Ideal.map_of_equiv e
    rw [hMap, hMap] at H
    exact H
  · rintro rfl
    rfl

/-- The monomial point of the full Hilbert product, including length zero. -/
def hilbertDiagramTriplePoint (T : DiagramTriple) (hSize : T.output.card = T.left.card + T.right.card) :
    Spec (CommRingCat.of ℂ) ⟶ hilbertTriple ℂ T.left.card T.right.card (T.left.card + T.right.card) :=
  hilbertFamilyTriple ℂ (namedDiagramAffineFamily ℂ T.left) (namedDiagramAffineFamily ℂ T.right)
    (hSize ▸ namedDiagramAffineFamily ℂ T.output)

open scoped Classical in
private theorem emptyInput_coefficients {D L : YoungDiagram} {c : ℕ} {f : CoefficientField}
    (hLR : c = if L = D then 1 else 0) (hCoeff : f = if D = L then 1 else 0) :
    (L = D ↔ 0 < c) ∧ (L = D ↔ f ≠ 0) ∧ (L = D ↔ c = 1) := by
  rw [hLR, hCoeff]
  by_cases h : L = D
  · subst L
    simp
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    simp [h]

/-- For an empty input, graph membership, smoothness, and the two coefficient
criteria all reduce to equality with the other input diagram. -/
theorem emptyInput_monomialGraph_geometry (T : DiagramTriple)
    (hSize : T.output.card = T.left.card + T.right.card) (hEmpty : T.left = ⊥ ∨ T.right = ⊥) :
    let f := hilbertUnionGraphMap ℂ T.left.card T.right.card
    let p := hilbertDiagramTriplePoint T hSize
    let q := p (IsLocalRing.closedPoint ℂ)
    let smooth := ∃ a : Spec (CommRingCat.of ℂ) ⟶ f.image,
      a ≫ f.imageι = p ∧
        a (IsLocalRing.closedPoint ℂ) ∈ (hilbertUnionGraphClosureToBase ℂ T.left.card T.right.card).smoothLocus
    (q ∈ closure (Set.range f) ↔ 0 < LR.coefficient T.left T.right T.output) ∧
    (q ∈ closure (Set.range f) ↔ stableStructureCoeff T.left T.right T.output ≠ 0) ∧
    (smooth ↔ LR.coefficient T.left T.right T.output = 1) := by
  intro f p q smooth
  have hZero : T.left.card = 0 ∨ T.right.card = 0 := by
    rcases hEmpty with h | h
    · exact Or.inl (by simp [h])
    · exact Or.inr (by simp [h])
  let : IsClosedImmersion f := isClosedImmersion_hilbertUnionGraph_of_empty ℂ _ _ hZero
  let : Smooth (hilbertUnionGraphClosureToBase ℂ T.left.card T.right.card) :=
    smooth_hilbertUnionGraph_of_empty ℂ _ _ hZero
  have hClose : q ∈ closure (Set.range f) ↔
      ∃ a : Spec (CommRingCat.of ℂ) ⟶ f.image, a ≫ f.imageι = p := by
    rw [← Scheme.Hom.support_ker, ← Scheme.IdealSheafData.range_subschemeι]
    exact closedPoint_mem_range_iff_factor f.imageι p
  have hSmooth : smooth ↔ q ∈ closure (Set.range f) := by
    rw [hClose]
    refine ⟨fun ⟨a, ha, _⟩ ↦ ⟨a, ha⟩, fun ⟨a, ha⟩ ↦ ⟨a, ha, ?_⟩⟩
    rw [Scheme.Hom.smoothLocus_eq_top]
    exact TopologicalSpace.Opens.mem_top _
  have hIdeal := hClose.trans (hilbertUnionGraphClosure_factor_iff_of_empty (K := ℂ) hZero
    (namedDiagramAffineFamily ℂ T.left) (namedDiagramAffineFamily ℂ T.right)
    (hSize ▸ namedDiagramAffineFamily ℂ T.output))
  rw [AffineFamily.cast_ideal] at hIdeal
  rcases T with ⟨D, E, L⟩
  rcases hEmpty with he | he
  · change D = ⊥ at he
    subst D
    rw [(namedDiagramAffineFamily ℂ (⊥ : YoungDiagram)).ideal_eq_top_of_length_zero,
      top_inf_eq, namedDiagramIdeals_eq_iff] at hIdeal
    obtain ⟨hLR, hCoeff, hOne⟩ :=
      emptyInput_coefficients (LR.coefficient_bot_left E L) (stableStructureCoeff_bot_left E L)
    exact ⟨hIdeal.trans hLR, hIdeal.trans hCoeff, hSmooth.trans (hIdeal.trans hOne)⟩
  · change E = ⊥ at he
    subst E
    rw [(namedDiagramAffineFamily ℂ (⊥ : YoungDiagram)).ideal_eq_top_of_length_zero,
      inf_top_eq, namedDiagramIdeals_eq_iff] at hIdeal
    obtain ⟨hLR, hCoeff, hOne⟩ :=
      emptyInput_coefficients (LR.coefficient_bot_right D L) (stableStructureCoeff_bot_right D L)
    exact ⟨hIdeal.trans hLR, hIdeal.trans hCoeff, hSmooth.trans (hIdeal.trans hOne)⟩

local notation "tangentAt" D =>
  (diagramIdeal ℂ D →ₗ[MvPolynomial (Fin 2) ℂ] MvPolynomial (Fin 2) ℂ ⧸ diagramIdeal ℂ D)

private theorem cast_namedTangentIdeals_eq_iff (D : YoungDiagram) (x y : tangentAt D)
    {n : ℕ} (h : D.card = n) :
    (h ▸ namedTangentAffineFamily ℂ D x : AffineFamily PlaneVar (DualNumber ℂ) n).ideal =
      (namedTangentAffineFamily ℂ D y).ideal ↔ x = y := by
  rw [AffineFamily.cast_ideal]
  exact ⟨fun he ↦ namedTangentAffineFamily_injective_at_diagram D (AffineFamily.ext he),
    fun he ↦ congrArg (fun φ ↦ (namedTangentAffineFamily ℂ D φ).ideal) he⟩

/-- With an empty left input, the two surviving tangents are equal precisely
when the dual-number point lifts to the actual graph. -/
theorem emptyLeft_monomialTangent_lift_iff (D : YoungDiagram) (x y : tangentAt D) :
    let f := hilbertUnionGraphMap ℂ 0 D.card
    let F := AffineFamily.empty (σ := PlaneVar) (R := DualNumber ℂ)
    let G := namedTangentAffineFamily ℂ D x
    let H := (Nat.zero_add D.card).symm ▸ namedTangentAffineFamily ℂ D y
    (∃ a : Spec (CommRingCat.of (DualNumber ℂ)) ⟶ f.image,
      a ≫ f.imageι = hilbertFamilyTriple ℂ F G H) ↔ y = x := by
  intro f F G H
  rw [hilbertUnionGraphClosure_factor_iff_of_empty (Or.inl rfl),
    F.ideal_eq_top_of_length_zero, top_inf_eq]
  exact cast_namedTangentIdeals_eq_iff D y x (Nat.zero_add D.card).symm

/-- With an empty right input, the graph likewise identifies the two
surviving dual-number tangents. -/
theorem emptyRight_monomialTangent_lift_iff (D : YoungDiagram) (x y : tangentAt D) :
    let f := hilbertUnionGraphMap ℂ D.card 0
    let F := namedTangentAffineFamily ℂ D x
    let G := AffineFamily.empty (σ := PlaneVar) (R := DualNumber ℂ)
    let H := namedTangentAffineFamily ℂ D y
    (∃ a : Spec (CommRingCat.of (DualNumber ℂ)) ⟶ f.image,
      a ≫ f.imageι = hilbertFamilyTriple ℂ F G H) ↔ y = x := by
  intro f F G H
  rw [hilbertUnionGraphClosure_factor_iff_of_empty (Or.inr rfl),
    G.ideal_eq_top_of_length_zero, inf_top_eq]
  exact cast_namedTangentIdeals_eq_iff D y x rfl

/-- The lower hook sector for an empty input has the surviving hook multiplicity. -/
theorem emptyInput_homogeneousSector_rank (D : YoungDiagram) (β : Hook →₀ ℤ)
    (hβ : stableStructureCoeff ⊥ D D = hookProduct β) (a l : ℕ) :
    (Module.finrank ℂ (homogeneousSector ℂ D (-((a + 1 : ℕ) : ℤ)) (l : ℤ)) : ℤ) =
      β (a, l) + hookMultiplicity D a l := by
  rw [stableStructureCoeff_bot_left_self] at hβ
  rw [hookProduct_eq_one_imp_eq_zero β hβ.symm, Finsupp.zero_apply, zero_add]
  have hRank := finrank_homogeneousSector_lower ℂ D (a + 1) l (Nat.zero_lt_succ a)
  rw [Nat.add_sub_cancel] at hRank
  exact_mod_cast hRank

/-- In the diagonal tangent sector of an empty-input graph, the rank is the
surviving hook multiplicity, and the corresponding exponent is zero. -/
theorem emptyInput_monomialTangent_rank (D : YoungDiagram)
    (β : Hook →₀ ℤ) (hβ : stableStructureCoeff ⊥ D D = hookProduct β) (a l : ℕ) :
    let W := homogeneousSector ℂ D (-((a + 1 : ℕ) : ℤ)) (l : ℤ)
    (Module.finrank ℂ ((LinearMap.id : W →ₗ[ℂ] W).graph) : ℤ) =
      β (a, l) + hookMultiplicity D a l := by
  intro W
  rw [LinearMap.graph_eq_range_prod]
  have hInj : Function.Injective ((LinearMap.id : W →ₗ[ℂ] W).prod LinearMap.id) :=
    fun _ _ h ↦ congrArg Prod.fst h
  rw [LinearMap.finrank_range_of_inj hInj]
  exact emptyInput_homogeneousSector_rank D β hβ a l

end QtSelection.Geometry.Replication
