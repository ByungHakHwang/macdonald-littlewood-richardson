import QtSelection.Geometry.Replication.GlobalMonomialGeometry
import QtSelection.Geometry.Replication.ConditionalGeometry

/-!
# Tangent ranks of the monomial union graph in all lengths

The dual-number lifts to the schematic image define the tangent subspace
inside the three ideal tangent spaces. At positive lengths the image is
the Ferrers graph closure. With an empty input the tangent subspace is
the diagonal in the two surviving equal-length factors.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.Replication

open Character HamiltonianFlow MonomialChart.Atlas MonomialTangent QtSelection.Macdonald
open QuadraticChart (PlaneVar)
open QtSelection.LR.Horn

set_option backward.isDefEq.respectTransparency false

local notation "tangentAt" D =>
  (diagramIdeal ℂ D →ₗ[MvPolynomial (Fin 2) ℂ] MvPolynomial (Fin 2) ℂ ⧸ diagramIdeal ℂ D)

/-- The ambient dual-number point of the three monomial ideal tangents in all lengths. -/
def hilbertDiagramTangentPoint (T : DiagramTriple) (h : T.output.card = T.left.card + T.right.card)
    (φ : DiagramTangentFamily ℂ T.diagram) :
    Spec (CommRingCat.of (DualNumber ℂ)) ⟶ hilbertTriple ℂ T.left.card T.right.card
      (T.left.card + T.right.card) :=
  hilbertFamilyTriple ℂ (namedTangentAffineFamily ℂ T.left (φ .left))
    (namedTangentAffineFamily ℂ T.right (φ .right))
    (h ▸ namedTangentAffineFamily ℂ T.output (φ .output))

/-- A tangent tuple lifts to the actual schematic union graph in the full Hilbert product. -/
def HilbertGraphTangentLifts (T : DiagramTriple) (h : T.output.card = T.left.card + T.right.card)
    (φ : DiagramTangentFamily ℂ T.diagram) : Prop :=
  let f := hilbertUnionGraphMap ℂ T.left.card T.right.card
  ∃ z : Spec (CommRingCat.of (DualNumber ℂ)) ⟶ f.image, z ≫ f.imageι = hilbertDiagramTangentPoint T h φ

private theorem hilbertFamilyTriple_comp_compare_ambient_dualNumber {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m)
    (F : AffineFamily PlaneVar (DualNumber ℂ) n) (G : AffineFamily PlaneVar (DualNumber ℂ) m)
    (H : AffineFamily PlaneVar (DualNumber ℂ) (n + m)) :
    hilbertFamilyTriple ℂ F G H ≫
        eqToHom (hilbertTriple_eq_unionGraphAmbient ℂ hn hm (Nat.add_pos_left hn m)) =
      familyTripleToFerrers (S := ℂ) hn hm F G H := by
  cases n with
  | zero => exact (Nat.not_lt_zero _ hn).elim
  | succ n =>
    cases m with
    | zero => exact (Nat.not_lt_zero _ hm).elim
    | succ m =>
      change hilbertFamilyTriple ℂ F G H ≫ 𝟙 _ = _
      rw [Category.comp_id]
      apply pullback.hom_ext
      · calc
          _ = hilbertFamilyPair ℂ F G := hilbertFamilyTriple_fst ℂ F G H
          _ = familyPairToFerrers hn hm F G := by
            apply pullback.hom_ext
            · exact (hilbertFamilyPair_fst ℂ F G).trans (familyPairToFerrers_fst hn hm F G).symm
            · exact (hilbertFamilyPair_snd ℂ F G).trans (familyPairToFerrers_snd hn hm F G).symm
          _ = _ := (familyTripleToFerrers_fst hn hm F G H).symm
      · exact (hilbertFamilyTriple_snd ℂ F G H).trans (familyTripleToFerrers_snd hn hm F G H).symm

private theorem lifts_iff_of_iso {P X Y A B : Scheme}
    (e : X ≅ Y) (b : A ≅ B) (a : X ⟶ A) (c : Y ⟶ B)
    (hAmbient : e.hom ≫ c = a ≫ b.hom) (p : P ⟶ A) (q : P ⟶ B) (hPoint : p ≫ b.hom = q) :
    (∃ z : P ⟶ X, z ≫ a = p) ↔ ∃ z : P ⟶ Y, z ≫ c = q := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z ≫ e.hom, ?_⟩
    rw [Category.assoc, hAmbient, ← Category.assoc, hz, hPoint]
  · rintro ⟨z, hz⟩
    let w := z ≫ e.inv
    have hw : w ≫ e.hom = z := by simp [w, Category.assoc]
    refine ⟨w, (cancel_mono b.hom).mp ?_⟩
    rw [Category.assoc, ← hAmbient, ← Category.assoc, hw, hz, hPoint]

/-- At positive lengths, tangent lifting in the full Hilbert product agrees
with tangent lifting in the Ferrers graph closure. -/
theorem hilbertGraphTangentLifts_iff_global (T : DiagramTriple)
    (hn : 0 < T.left.card) (hm : 0 < T.right.card) (h : T.output.card = T.left.card + T.right.card)
    (φ : DiagramTangentFamily ℂ T.diagram) :
    HilbertGraphTangentLifts T h φ ↔ GlobalGraphTangentLifts ℂ T.diagram hn hm ⟨rfl, rfl, h⟩ φ := by
  let hsum := Nat.add_pos_left hn T.right.card
  exact lifts_iff_of_iso
    (eqToIso (hilbertUnionGraphClosure_eq_global ℂ hn hm hsum))
    (eqToIso (hilbertTriple_eq_unionGraphAmbient ℂ hn hm hsum))
    (hilbertUnionGraphMap ℂ T.left.card T.right.card).imageι (globalUnionGraphMap ℂ hn hm hsum).imageι
    (hilbertUnionGraphClosure_compare_ambient ℂ hn hm hsum) (hilbertDiagramTangentPoint T h φ)
    (globalGraphTangentFamilyPoint ℂ T.diagram hn hm ⟨rfl, rfl, h⟩ φ)
    (hilbertFamilyTriple_comp_compare_ambient_dualNumber hn hm _ _ _)

private theorem namedTangentAffineFamily_bot (x : tangentAt (⊥ : YoungDiagram)) :
    namedTangentAffineFamily ℂ ⊥ x = AffineFamily.empty := by
  apply AffineFamily.ext
  rw [AffineFamily.ideal_eq_top_of_length_zero, AffineFamily.ideal_eq_top_of_length_zero]

private theorem tangent_bot_eq_zero (x : tangentAt (⊥ : YoungDiagram)) : x = 0 := by
  let _ := finiteDimensional_monomialTangent ℂ (⊥ : YoungDiagram)
  have hRank : Module.finrank ℂ (tangentAt (⊥ : YoungDiagram)) = 0 :=
    finrank_monomialTangent ℂ (⊥ : YoungDiagram)
  exact (Module.finrank_zero_iff.mp hRank).elim x 0

private def emptyLeftTangentEmbedding (D : YoungDiagram) :
    (tangentAt D) →ₗ[ℂ] DiagramTangentFamily ℂ (DiagramTriple.mk ⊥ D D).diagram :=
  LinearMap.pi (fun
    | .left => 0
    | .right => LinearMap.id
    | .output => LinearMap.id)

private def emptyRightTangentEmbedding (D : YoungDiagram) :
    (tangentAt D) →ₗ[ℂ] DiagramTangentFamily ℂ (DiagramTriple.mk D ⊥ D).diagram :=
  LinearMap.pi (fun
    | .left => LinearMap.id
    | .right => 0
    | .output => LinearMap.id)

private theorem mem_range_iff_of_output {A B D : YoungDiagram}
    (f : (tangentAt D) →ₗ[ℂ] DiagramTangentFamily ℂ (DiagramTriple.mk A B D).diagram)
    (hOutput : ∀ x, f x .output = x) (φ : DiagramTangentFamily ℂ (DiagramTriple.mk A B D).diagram) :
    φ ∈ LinearMap.range f ↔ f (φ .output) .left = φ .left ∧ f (φ .output) .right = φ .right := by
  constructor
  · rintro ⟨x, rfl⟩
    rw [hOutput]
    exact ⟨rfl, rfl⟩
  · rintro ⟨hLeft, hRight⟩
    refine ⟨φ .output, funext ?_⟩
    intro i
    cases i
    · exact hLeft
    · exact hRight
    · exact hOutput _

private theorem finrank_inf_range_of_embedding {M N : Type} [AddCommMonoid M] [Module ℂ M]
    [AddCommMonoid N] [Module ℂ N] (f : M →ₗ[ℂ] N) (hf : Function.Injective f)
    (U : Submodule ℂ M) (W : Submodule ℂ N) (hMem : ∀ x, f x ∈ W ↔ x ∈ U) :
    Module.finrank ℂ (LinearMap.range f ⊓ W : Submodule ℂ N) = Module.finrank ℂ U := by
  have hEq : LinearMap.range (f.comp U.subtype) = LinearMap.range f ⊓ W := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨⟨x.val, rfl⟩, (hMem x.val).mpr x.property⟩
    · rintro ⟨⟨x, rfl⟩, hx⟩
      exact ⟨⟨x, (hMem x).mp hx⟩, rfl⟩
  have hInj : Function.Injective (f.comp U.subtype) := by
    intro x y h
    exact Subtype.ext (hf h)
  rw [← hEq, LinearMap.finrank_range_of_inj hInj]

private theorem lowerHookSectorRank_range_of_output {A B D : YoungDiagram}
    (f : (tangentAt D) →ₗ[ℂ] DiagramTangentFamily ℂ (DiagramTriple.mk A B D).diagram)
    (hOutput : ∀ x, f x .output = x) (a l : ℕ)
    (hInputs : let u : ℤ := -((a + 1 : ℕ) : ℤ)
      ∀ x ∈ homogeneousSector ℂ D u (l : ℤ),
        f x .left ∈ homogeneousSector ℂ A u (l : ℤ) ∧
        f x .right ∈ homogeneousSector ℂ B u (l : ℤ)) :
    lowerHookSectorRank ℂ (DiagramTriple.mk A B D).diagram (LinearMap.range f) a l =
      Module.finrank ℂ (homogeneousSector ℂ D (-((a + 1 : ℕ) : ℤ)) (l : ℤ)) := by
  let u : ℤ := -((a + 1 : ℕ) : ℤ)
  let U := homogeneousSector ℂ D u (l : ℤ)
  let S := tangentFamilySector ℂ (DiagramTriple.mk A B D).diagram u (l : ℤ)
  have hInjective : Function.Injective f := fun x y h ↦
    (hOutput x).symm.trans ((congrFun h .output).trans (hOutput y))
  have hMem (x : tangentAt D) : f x ∈ S ↔ x ∈ U := by
    change f x ∈ tangentFamilySector ℂ (DiagramTriple.mk A B D).diagram u (l : ℤ) ↔ x ∈ U
    rw [mem_tangentFamilySector]
    constructor
    · intro hx
      have hSector : f x .output ∈ U := hx .output
      rwa [hOutput] at hSector
    · intro hx i
      obtain ⟨hLeft, hRight⟩ := hInputs x hx
      cases i
      · exact hLeft
      · exact hRight
      · rw [hOutput]
        exact hx
  change Module.finrank ℂ (LinearMap.range f ⊓ S : Submodule ℂ _) = Module.finrank ℂ U
  exact finrank_inf_range_of_embedding f hInjective U S hMem

/-- The submodule of actual Hilbert graph lifts has the prescribed lower hook ranks. -/
def HilbertMonomialTangentRanks (T : DiagramTriple) (h : T.output.card = T.left.card + T.right.card) : Prop :=
  ∃ V : Submodule ℂ (DiagramTangentFamily ℂ T.diagram),
    (∀ φ, φ ∈ V ↔ HilbertGraphTangentLifts T h φ) ∧
    ∀ β : Hook →₀ ℤ, stableStructureCoeff T.left T.right T.output = hookProduct β → ∀ a l : ℕ,
      (lowerHookSectorRank ℂ T.diagram V a l : ℤ) =
        β (a, l) + hookMultiplicity T.left a l + hookMultiplicity T.right a l

private theorem hookMultiplicity_bot (a l : ℕ) :
    hookMultiplicity (⊥ : YoungDiagram) a l = 0 := by
  simp [hookMultiplicity]

private theorem hilbertMonomialTangentRanks_emptyLeft (D : YoungDiagram)
    (h : D.card = (⊥ : YoungDiagram).card + D.card) : HilbertMonomialTangentRanks ⟨⊥, D, D⟩ h := by
  let T : DiagramTriple := ⟨⊥, D, D⟩
  let f := emptyLeftTangentEmbedding D
  refine ⟨LinearMap.range f, ?_, ?_⟩
  · intro φ
    have hLift : HilbertGraphTangentLifts T h φ ↔ φ .output = φ .right := by
      unfold HilbertGraphTangentLifts hilbertDiagramTangentPoint
      rw [namedTangentAffineFamily_bot]
      exact emptyLeft_monomialTangent_lift_iff D (φ .right) (φ .output)
    rw [hLift]
    refine (mem_range_iff_of_output (A := ⊥) (B := D) f (fun _ ↦ rfl) φ).trans ?_
    change (0 = φ .left ∧ φ .output = φ .right) ↔ _
    exact and_iff_right (tangent_bot_eq_zero (φ .left)).symm
  · intro β hβ a l
    have hRank := lowerHookSectorRank_range_of_output (A := ⊥) (B := D)
      f (fun _ ↦ rfl) a l (fun _ hx ↦ ⟨Submodule.zero_mem _, hx⟩)
    change (lowerHookSectorRank ℂ T.diagram (LinearMap.range f) a l : ℤ) =
      β (a, l) + hookMultiplicity (⊥ : YoungDiagram) a l + hookMultiplicity D a l
    rw [hRank, emptyInput_homogeneousSector_rank D β hβ, hookMultiplicity_bot,
      Nat.cast_zero, add_zero]

private theorem hilbertMonomialTangentRanks_emptyRight (D : YoungDiagram)
    (h : D.card = D.card + (⊥ : YoungDiagram).card) : HilbertMonomialTangentRanks ⟨D, ⊥, D⟩ h := by
  let T : DiagramTriple := ⟨D, ⊥, D⟩
  let f := emptyRightTangentEmbedding D
  refine ⟨LinearMap.range f, ?_, ?_⟩
  · intro φ
    have hLift : HilbertGraphTangentLifts T h φ ↔ φ .output = φ .left := by
      unfold HilbertGraphTangentLifts hilbertDiagramTangentPoint
      rw [namedTangentAffineFamily_bot]
      exact emptyRight_monomialTangent_lift_iff D (φ .left) (φ .output)
    rw [hLift]
    refine (mem_range_iff_of_output (A := D) (B := ⊥) f (fun _ ↦ rfl) φ).trans ?_
    change (φ .output = φ .left ∧ 0 = φ .right) ↔ _
    exact and_iff_left (tangent_bot_eq_zero (φ .right)).symm
  · intro β hβ a l
    have hRank := lowerHookSectorRank_range_of_output (A := D) (B := ⊥)
      f (fun _ ↦ rfl) a l (fun _ hx ↦ ⟨hx, Submodule.zero_mem _⟩)
    have hβ' : stableStructureCoeff ⊥ D D = hookProduct β :=
      (stableStructureCoeff_comm ⊥ D D).trans hβ
    change (lowerHookSectorRank ℂ T.diagram (LinearMap.range f) a l : ℤ) =
      β (a, l) + hookMultiplicity D a l + hookMultiplicity (⊥ : YoungDiagram) a l
    rw [hRank, emptyInput_homogeneousSector_rank D β hβ', hookMultiplicity_bot,
      Nat.cast_zero, add_zero]

/-- At a smooth monomial point of the full Hilbert union graph, the ranks
of its actual lower tangent sectors give the Macdonald hook exponents. -/
theorem hilbertMonomialTangentRanks_of_smooth
    (hFlat : ∀ (n : ℕ) (hn : 0 < n), Flat (isospectralToHilbert ℂ hn))
    (hSocle : punctualOrderedFiberSocleOne ℂ)
    (T : DiagramTriple) (h : T.output.card = T.left.card + T.right.card)
    (z : Spec (CommRingCat.of ℂ) ⟶ (hilbertUnionGraphMap ℂ T.left.card T.right.card).image)
    (hz : z ≫ (hilbertUnionGraphMap ℂ T.left.card T.right.card).imageι = hilbertDiagramTriplePoint T h)
    (hSmooth : z (IsLocalRing.closedPoint ℂ) ∈
      (hilbertUnionGraphClosureToBase ℂ T.left.card T.right.card).smoothLocus) :
    HilbertMonomialTangentRanks T h := by
  have hOne := (monomialUnionGraph_geometry_of_isospectralFlat_and_punctualSocle hFlat hSocle T h).2.2.mp
    ⟨z, hz, hSmooth⟩
  by_cases hn : 0 < T.left.card
  · by_cases hm : 0 < T.right.card
    · have hGeom := monomialGraph_geometry_of_hypotheses hFlat hSocle ressayreSufficiency T hn hm h
      obtain ⟨V, hMem, hRank⟩ := hGeom.2.2.2 (hGeom.2.2.1.mpr hOne)
      exact ⟨V, fun φ ↦ (hMem φ).trans (hilbertGraphTangentLifts_iff_global T hn hm h φ).symm, hRank⟩
    · obtain ⟨D, E, F⟩ := T
      have hE : E = ⊥ := eq_bot_of_card_eq_zero (Nat.eq_zero_of_not_pos hm)
      subst E
      have hF : F = D := LR.output_eq_of_coefficient_bot_right_eq_one hOne
      subst F
      exact hilbertMonomialTangentRanks_emptyRight D h
  · obtain ⟨D, E, F⟩ := T
    have hD : D = ⊥ := eq_bot_of_card_eq_zero (Nat.eq_zero_of_not_pos hn)
    subst D
    have hF : F = E := LR.output_eq_of_coefficient_bot_left_eq_one hOne
    subst F
    exact hilbertMonomialTangentRanks_emptyLeft E h

end QtSelection.Geometry.Replication
