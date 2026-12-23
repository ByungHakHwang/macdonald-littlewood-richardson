import QtSelection.ContentRule.GraphTangentForm
import QtSelection.MainResults

/-!
# The tangent space of the union graph at an LR-one triple

Let `T` be a triple of diagrams with Littlewood–Richardson coefficient one. The tangent
vectors of the union graph at the monomial point of `T` form a linear space, which is
its own orthogonal for the signed trace form and is stable under multiplication of its
homogeneous elements by `x`. The parts of complementary bidegrees are the annihilators
of each other, and the dimensions of the graded parts give the hook product of the
Macdonald structure constant. If an input is empty, then the output is the other
input and the tangent space is the diagonal. Transposition of the three diagrams
identifies the tangent spaces for every triple.
-/

noncomputable section

namespace QtSelection.ContentRule

open MvPolynomial Geometry Geometry.MonomialTangent Geometry.MonomialChart.Atlas
  Geometry.Character Geometry.Replication RowPolynomials _root_.QtSelection.Macdonald

local notation "tangentAt" D => diagramIdeal ℂ D →ₗ[Plane ℂ] Plane ℂ ⧸ diagramIdeal ℂ D

/-! ### Tangent vectors with an empty input -/

private theorem diagramIdeal_injective : Function.Injective (diagramIdeal ℂ) := by
  intro D E heq
  ext ⟨i, j⟩
  have hm (L : YoungDiagram) : monomial (Finsupp.single 0 j + Finsupp.single 1 i) (1 : ℂ) ∈
      diagramIdeal ℂ L ↔ (i, j) ∉ L := by
    refine ⟨fun h hc ↦ ?_, fun h ↦ monomial_mem_planeMonomialIdeal (by simpa using h)⟩
    have h0 := (mem_diagramIdeal_iff ℂ L _).mp h (.single 0 j + .single 1 i) (by simpa using hc)
    simp at h0
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, ← not_iff_not, ← hm D, heq, hm E]

private theorem map_namedPlane_injective : Function.Injective
    fun I : Ideal (Plane ℂ) ↦ I.map (namedPlaneEquiv ℂ).toRingHom := fun I J h ↦ by
  let e := (namedPlaneEquiv ℂ).toRingEquiv
  have hMap (I : Ideal (Plane ℂ)) : (I.map e.toRingHom).map e.symm.toRingHom = I :=
    Ideal.map_of_equiv e
  exact (hMap I).symm.trans ((congrArg (Ideal.map e.symm.toRingHom) h).trans (hMap J))

private theorem namedTangent_ideal_eq_iff {D E : YoungDiagram} (x : tangentAt D)
    (y : tangentAt E) :
    (namedTangentAffineFamily ℂ D x).ideal = (namedTangentAffineFamily ℂ E y).ideal ↔
      D = E ∧ x ≍ y := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hfib (L : YoungDiagram) (z : tangentAt L) :
        (namedTangentAffineFamily ℂ L z).ideal.map (MvPolynomial.map
          (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom) =
            (diagramIdeal ℂ L).map (namedPlaneEquiv ℂ).toRingHom := by
      rw [← AffineFamily.baseChange_ideal, namedTangentAffineFamily_specialFiber,
        namedDiagramAffineFamily_ideal]
    have hDE : D = E := diagramIdeal_injective <|
      map_namedPlane_injective <| (hfib D x).symm.trans ((congrArg _ h).trans (hfib E y))
    subst hDE
    exact ⟨rfl, heq_of_eq (namedTangentAffineFamily_injective_at_diagram D (AffineFamily.ext h))⟩
  · rintro ⟨rfl, h⟩
    rw [eq_of_heq h]

variable {T : DiagramTriple}

private theorem graphTangent_iff_of_left_empty (h : T.left.card = 0) {φ} :
    GraphTangent T φ ↔ T.output = T.right ∧ φ .output ≍ φ .right := by
  have key (hs : T.output.card = T.left.card + T.right.card) :
      HilbertGraphTangentLifts T hs φ ↔ T.output = T.right ∧ φ .output ≍ φ .right := by
    refine (hilbertUnionGraphClosure_factor_iff_of_empty (Or.inl h) _ _ _).trans ?_
    have htop : (namedTangentAffineFamily ℂ T.left (φ .left)).ideal = ⊤ := by
      rw [← AffineFamily.cast_ideal h, AffineFamily.ideal_eq_top_of_length_zero]
    rw [AffineFamily.cast_ideal, htop, top_inf_eq]
    exact namedTangent_ideal_eq_iff _ _
  exact ⟨fun ⟨hs, hφ⟩ ↦ (key hs).mp hφ, fun hφ ↦
    ⟨by rw [h, hφ.1, zero_add], (key _).mpr hφ⟩⟩

private theorem graphTangent_iff_of_right_empty (h : T.right.card = 0) {φ} :
    GraphTangent T φ ↔ T.output = T.left ∧ φ .output ≍ φ .left := by
  have key (hs : T.output.card = T.left.card + T.right.card) :
      HilbertGraphTangentLifts T hs φ ↔ T.output = T.left ∧ φ .output ≍ φ .left := by
    refine (hilbertUnionGraphClosure_factor_iff_of_empty (Or.inr h) _ _ _).trans ?_
    have htop : (namedTangentAffineFamily ℂ T.right (φ .right)).ideal = ⊤ := by
      rw [← AffineFamily.cast_ideal h, AffineFamily.ideal_eq_top_of_length_zero]
    rw [AffineFamily.cast_ideal, htop, inf_top_eq]
    exact namedTangent_ideal_eq_iff _ _
  exact ⟨fun ⟨hs, hφ⟩ ↦ (key hs).mp hφ, fun hφ ↦
    ⟨by rw [h, hφ.1, add_zero], (key _).mpr hφ⟩⟩

/-! ### Transposition -/

private theorem transposeTangent_heq_iff {D E : YoungDiagram} (x : tangentAt D)
    (y : tangentAt E) :
    (D.transpose = E.transpose ∧ transposeTangent ℂ D x ≍ transposeTangent ℂ E y) ↔
      D = E ∧ x ≍ y := by
  rw [YoungDiagram.transpose_eq_iff]
  refine and_congr_right fun h ↦ ?_
  subst h
  simp

private theorem globalGraphTangentLifts_lengths {D : Role → YoungDiagram} {n m n' m' : ℕ}
    (hn : 0 < n) (hm : 0 < m) (h : GraphDiagramSizes D n m) (hn' : 0 < n') (hm' : 0 < m')
    (h' : GraphDiagramSizes D n' m') {φ} : GlobalGraphTangentLifts ℂ D hn hm h φ ↔
      GlobalGraphTangentLifts ℂ D hn' hm' h' φ := by
  obtain rfl := h.1.symm.trans h'.1
  obtain rfl := h.2.1.symm.trans h'.2.1
  rfl

/-- For nonempty inputs, tangency to the union graph is the lifting of the tangent vector
to the Ferrers graph closure. -/
theorem graphTangent_iff_global (hn : 0 < T.left.card) (hm : 0 < T.right.card)
    (h : T.output.card = T.left.card + T.right.card) {φ} : GraphTangent T φ ↔
      GlobalGraphTangentLifts ℂ T.diagram hn hm ⟨rfl, rfl, h⟩ φ :=
  ⟨fun ⟨_, hφ⟩ ↦ (hilbertGraphTangentLifts_iff_global T hn hm h φ).mp hφ,
    fun hφ ↦ ⟨h, (hilbertGraphTangentLifts_iff_global T hn hm h φ).mpr hφ⟩⟩

/-- Transposition preserves and reflects tangency to the union graph, for every triple. -/
theorem graphTangent_transpose_iff {φ} :
    GraphTangent T.transpose (transposeFamily ℂ T φ) ↔ GraphTangent T φ := by
  have hcard (D : YoungDiagram) : D.transpose.card = D.card := YoungDiagram.card_transpose D
  by_cases hl : T.left.card = 0
  · rw [graphTangent_iff_of_left_empty hl,
      graphTangent_iff_of_left_empty ((hcard T.left).trans hl)]
    exact transposeTangent_heq_iff _ _
  by_cases hr : T.right.card = 0
  · rw [graphTangent_iff_of_right_empty hr,
      graphTangent_iff_of_right_empty ((hcard T.right).trans hr)]
    exact transposeTangent_heq_iff _ _
  by_cases h : T.output.card = T.left.card + T.right.card
  · have hn := Nat.pos_of_ne_zero hl
    have hm := Nat.pos_of_ne_zero hr
    have hn' : 0 < T.transpose.left.card := hn.trans_eq (hcard _).symm
    have hm' : 0 < T.transpose.right.card := hm.trans_eq (hcard _).symm
    have h' : T.transpose.output.card = T.transpose.left.card + T.transpose.right.card :=
      (hcard _).trans (h.trans (congrArg₂ _ (hcard _).symm (hcard _).symm))
    have hs : GraphDiagramSizes T.transpose.diagram T.left.card T.right.card :=
      ⟨hcard _, hcard _, (hcard _).trans h⟩
    exact (graphTangent_iff_global hn' hm' h').trans <|
      (globalGraphTangentLifts_lengths hn' hm' _ hn hm hs).trans <|
      (transposeTangentFamily_lifts_iff ℂ T.diagram hn hm ⟨rfl, rfl, h⟩ φ).trans
        (graphTangent_iff_global hn hm h).symm
  · exact iff_of_false (fun ⟨h', _⟩ ↦ h (((hcard _).symm.trans h').trans
      (congrArg₂ _ (hcard _) (hcard _)))) fun ⟨h', _⟩ ↦ h h'

/-- Transposition identifies the tangent spaces of a triple and of its transpose. -/
theorem transposeFamily_mem_iff {φ} :
    transposeFamily ℂ T φ ∈ graphTangentSpace T.transpose ↔ φ ∈ graphTangentSpace T := by
  have h : graphTangentSpace T.transpose =
      (graphTangentSpace T).map (transposeFamily ℂ T).toLinearMap := by
    rw [graphTangentSpace, graphTangentSpace, Submodule.map_span]
    congr 1
    ext ψ
    obtain ⟨φ, rfl⟩ := (transposeFamily ℂ T).surjective ψ
    simp [graphTangent_transpose_iff]
  rw [h]
  exact (transposeFamily ℂ T).injective.mem_set_image

/-! ### The tangent space at an LR-one triple -/

variable (hOne : LR.coefficient T.left T.right T.output = 1)
include hOne

private theorem card_output : T.output.card = T.left.card + T.right.card := by
  by_contra hd
  exact one_ne_zero (hOne.symm.trans (LR.coefficient_eq_zero_of_card_ne hd))

private theorem hilbertRanks : HilbertMonomialTangentRanks T (card_output hOne) :=
  have h := (MainResults.monomialUnionGraphGeometry T (card_output hOne)).2.2
  h.2 (h.1.mpr hOne)

private theorem exists_tangentSubmodule : ∃ V : Submodule ℂ (DiagramTangentFamily ℂ T.diagram),
    graphTangentSpace T = V ∧ (∀ φ, φ ∈ V ↔ GraphTangent T φ) ∧
      ∀ β : Hook →₀ ℤ, stableStructureCoeff T.left T.right T.output = hookProduct β → ∀ a l,
        (lowerHookSectorRank ℂ T.diagram V a l : ℤ) =
          β (a, l) + hookMultiplicity T.left a l + hookMultiplicity T.right a l := by
  obtain ⟨V, hV, hRank⟩ := hilbertRanks hOne
  have hV' (φ) : φ ∈ V ↔ GraphTangent T φ :=
    (hV φ).trans ⟨fun h ↦ ⟨card_output hOne, h⟩, fun ⟨_, h⟩ ↦ h⟩
  refine ⟨V, ?_, hV', hRank⟩
  rw [graphTangentSpace, ← Submodule.span_eq V]
  exact congrArg _ (Set.ext fun φ ↦ (hV' φ).symm)

/-- At an LR-one triple the tangent vectors of the union graph form a linear space. -/
theorem mem_graphTangentSpace {φ} : φ ∈ graphTangentSpace T ↔ GraphTangent T φ := by
  obtain ⟨V, h, hV, -⟩ := exists_tangentSubmodule hOne
  rw [h, hV]

/-- Either both inputs are nonempty, or one input is empty and the tangent space is the
diagonal of the other two factors. -/
private theorem graphTangentSpace_cases :
    (∃ (hn : 0 < T.left.card) (hm : 0 < T.right.card), ∀ φ, φ ∈ graphTangentSpace T ↔
      GlobalGraphTangentLifts ℂ T.diagram hn hm ⟨rfl, rfl, card_output hOne⟩ φ) ∨
    ∃ r s : Role, (r = .left ∧ s = .right ∨ r = .right ∧ s = .left) ∧ T.diagram r = ⊥ ∧
      T.diagram s = T.diagram .output ∧ ∀ φ, φ ∈ graphTangentSpace T ↔ φ .output ≍ φ s := by
  obtain hl | hn := Nat.eq_zero_or_pos T.left.card
  · have hT : T.left = ⊥ := eq_bot_of_card_eq_zero hl
    have hO : T.output = T.right := LR.output_eq_of_coefficient_bot_left_eq_one (hT ▸ hOne)
    exact .inr ⟨.left, .right, .inl ⟨rfl, rfl⟩, hT, hO.symm, fun φ ↦
      (mem_graphTangentSpace hOne).trans
        ((graphTangent_iff_of_left_empty hl).trans (and_iff_right hO))⟩
  obtain hr | hm := Nat.eq_zero_or_pos T.right.card
  · have hT : T.right = ⊥ := eq_bot_of_card_eq_zero hr
    have hO : T.output = T.left := LR.output_eq_of_coefficient_bot_right_eq_one (hT ▸ hOne)
    exact .inr ⟨.right, .left, .inr ⟨rfl, rfl⟩, hT, hO.symm, fun φ ↦
      (mem_graphTangentSpace hOne).trans
        ((graphTangent_iff_of_right_empty hr).trans (and_iff_right hO))⟩
  · exact .inl ⟨hn, hm, fun φ ↦ (mem_graphTangentSpace hOne).trans
      (graphTangent_iff_global hn hm (card_output hOne))⟩

/-- The tangent space at an LR-one triple is Lagrangian for the signed trace form. -/
theorem graphTangentSpace_eq_orthogonal : graphTangentSpace T =
    (familyTraceForm ℂ T.diagram (roleTraceSign ℂ)).orthogonal (graphTangentSpace T) := by
  obtain ⟨hn, hm, hV⟩ | ⟨r, s, hr, h₀, h, hV⟩ := graphTangentSpace_cases hOne
  · obtain ⟨hFlat, hSocle⟩ := isospectralFlat_and_punctualSocle ℂ
    obtain ⟨z, hz, hs⟩ := (monomialGraph_geometry_of_hypotheses hFlat hSocle
      LR.Horn.ressayreSufficiency T hn hm (card_output hOne)).2.2.1.mpr hOne
    obtain ⟨W, hW, -, hLag⟩ := exists_lagrangian_globalGraphTangentSubmodule_of_smooth
      ℂ T.diagram hn hm _ z hz hs
    rwa [Submodule.ext fun φ ↦ (hV φ).trans (hW φ).symm]
  · exact lagrangian_of_empty hr h h₀ hV

omit hOne in
private theorem heq_congr {D E : YoungDiagram} (h : D = E) {x : tangentAt D} {y : tangentAt E}
    (hxy : y ≍ x) (f : ∀ L : YoungDiagram, (tangentAt L) → tangentAt L) : f E y ≍ f D x := by
  subst h
  rw [eq_of_heq hxy]

/-- Multiplication by `x` preserves the homogeneous tangent vectors at an LR-one triple. -/
theorem X_smul_mem_graphTangentSpace {u v : ℤ} {φ}
    (hφ : φ ∈ graphTangentSpace T ⊓ tangentFamilySector ℂ T.diagram u v) :
    (X 0 : Plane ℂ) • φ ∈ graphTangentSpace T := by
  obtain ⟨hn, hm, hV⟩ | ⟨r, s, -, -, h, hV⟩ := graphTangentSpace_cases hOne
  · have := GlobalGraphTangentLifts.horizontalMultiple ℂ T.diagram hn hm _ 1 u v
      ((hV φ).mp hφ.1) ((mem_tangentFamilySector ℂ _ u v φ).mp hφ.2)
    rw [pow_one] at this
    exact (hV _).mpr this
  · exact (hV _).mpr (heq_congr h ((hV φ).mp hφ.1) fun _ x ↦ (X 0 : Plane ℂ) • x)

/-- The homogeneous components of a tangent vector at an LR-one triple are tangent. -/
theorem degreeProject_mem_graphTangentSpace (d : ℤ × ℤ) {φ} (hφ : φ ∈ graphTangentSpace T) :
    tangentFamilyDegreeProject ℂ T.diagram d φ ∈ graphTangentSpace T := by
  obtain ⟨hn, hm, hV⟩ | ⟨r, s, -, -, h, hV⟩ := graphTangentSpace_cases hOne
  · exact (hV _).mpr (GlobalGraphTangentLifts.degreeProject_of_mem_iff ℂ hn hm _ _ _ hV d
      ((hV φ).mp hφ))
  · exact (hV _).mpr (heq_congr h ((hV φ).mp hφ) fun L x ↦ (degreeProject ℂ L d.1 d.2 x).val)

/-- The part of the tangent space in an upper bidegree is the annihilator of the part in
the complementary lower bidegree. -/
theorem mem_graphTangentSpace_upper_iff {a l : ℕ} {ψ}
    (hψ : ψ ∈ tangentFamilySector ℂ T.diagram a (-((l + 1 : ℕ) : ℤ))) :
    ψ ∈ graphTangentSpace T ↔
      ∀ φ ∈ graphTangentSpace T ⊓ tangentFamilySector ℂ T.diagram (-((a + 1 : ℕ) : ℤ)) l,
        familyTraceForm ℂ T.diagram (roleTraceSign ℂ) φ ψ = 0 :=
  mem_lagrangian_iff (d := (-((a + 1 : ℕ) : ℤ), (l : ℤ))) (e := ((a : ℤ), -((l + 1 : ℕ) : ℤ)))
    (graphTangentSpace_eq_orthogonal hOne) (fun d _ ↦ degreeProject_mem_graphTangentSpace hOne d)
    (by ext <;> simp) hψ

/-- The part of the tangent space in a lower bidegree is the annihilator of the part in
the complementary upper bidegree. -/
theorem mem_graphTangentSpace_lower_iff {a l : ℕ} {φ}
    (hφ : φ ∈ tangentFamilySector ℂ T.diagram (-((a + 1 : ℕ) : ℤ)) l) :
    φ ∈ graphTangentSpace T ↔
      ∀ ψ ∈ graphTangentSpace T ⊓ tangentFamilySector ℂ T.diagram a (-((l + 1 : ℕ) : ℤ)),
        familyTraceForm ℂ T.diagram (roleTraceSign ℂ) φ ψ = 0 := by
  refine (mem_lagrangian_iff (d := ((a : ℤ), -((l + 1 : ℕ) : ℤ)))
    (e := (-((a + 1 : ℕ) : ℤ), (l : ℤ))) (graphTangentSpace_eq_orthogonal hOne)
    (fun d _ ↦ degreeProject_mem_graphTangentSpace hOne d) (by ext <;> simp) hφ).trans
      (forall₂_congr fun ψ _ ↦ ?_)
  rw [← familyTraceForm_neg, neg_eq_zero]

/-- The dimensions of the graded parts of the tangent space give the hook product of the
Macdonald structure constant. -/
theorem stableStructureCoeff_eq_hookProduct_graphTangentSpace :
    stableStructureCoeff T.left T.right T.output =
      hookProduct (eulerHookTable ℂ T.diagram (graphTangentSpace T)) := by
  obtain ⟨β, -, hβ, -⟩ := MainResults.macdonaldHookFactorization T hOne
  obtain ⟨V, h, -, hRank⟩ := exists_tangentSubmodule hOne
  rw [h, hβ]
  congr 1
  ext ⟨a, l⟩
  rw [eulerHookTable_apply, eulerHookExponent, hRank β hβ a l, T.diagram_left, T.diagram_right]
  ring

end QtSelection.ContentRule
