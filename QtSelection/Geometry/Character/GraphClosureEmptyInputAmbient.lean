import QtSelection.Geometry.HamiltonianFlow.HilbertUnionEmptySmoothness
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.OrderedTriple
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.LengthZero

/-!
# The native graph ambient with an empty input

Removing the empty factor presents the Hilbert ambient as a pair. The ordered
matching is the self-pullback of the surviving ordered point map.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas

universe u

set_option backward.isDefEq.respectTransparency false

section Ambient

variable (S : Type u) [CommRing S] {n : ℕ} (hn : 0 < n)

/-- The nonempty input and output Hilbert schemes form the ambient pair. -/
abbrev emptyInputGraphAmbient : Scheme.{u} :=
  pullback (ferrersToBase S hn) (ferrersToBase S hn)

/-- The normalized graph inclusion is the diagonal of the surviving Hilbert scheme. -/
abbrev emptyInputGraphDiagonal : ferrersScheme S hn ⟶ emptyInputGraphAmbient S hn :=
  pullback.diagonal (ferrersToBase S hn)

instance : IsClosedImmersion (emptyInputGraphDiagonal S hn) := inferInstance

/-- The affine Ferrers open cover of the two surviving factors. -/
abbrev emptyInputGraphAmbientChartOpenCover : (emptyInputGraphAmbient S hn).OpenCover :=
  chartPairOpenCover S hn hn

local instance (D E : FerrersIndex.{u} n) : IsOpenImmersion (chartPairInclusion S D E hn hn) :=
  (chartPairOpenCover S hn hn).map_prop (D, E)

theorem exists_mem_emptyInputGraphAmbientChartRange (x : emptyInputGraphAmbient S hn) :
    ∃ i : FerrersIndex.{u} n × FerrersIndex.{u} n,
      x ∈ (chartPairInclusion S i.1 i.2 hn hn).opensRange := by
  obtain ⟨i, y, hy⟩ := (emptyInputGraphAmbientChartOpenCover S hn).exists_eq x
  exact ⟨i, Scheme.Hom.mem_opensRange.mpr ⟨y, hy⟩⟩

end Ambient

section Ordered

variable (S : Type u) [CommRing S] [Algebra ℚ S] {n : ℕ} (hn : 0 < n)

local notation "b" => ferrersToBase S hn
local notation "s" => isospectralToBase S hn
local notation "p" => isospectralToHilbert S hn
local notation "o" => isospectralToOrderedPoints S hn

/-- The ordered surviving input over the full ambient pair. -/
abbrev emptyInputOrderedInputs : Scheme.{u} := pullback s b

/-- Forget the order on the input Hilbert scheme. -/
def emptyInputOrderedInputsToAmbient : emptyInputOrderedInputs S hn ⟶ emptyInputGraphAmbient S hn :=
  pullback.map s b b b p (𝟙 _) (𝟙 _) (Category.comp_id _) (by simp)

@[reassoc (attr := simp)]
theorem emptyInputOrderedInputsToAmbient_fst :
    emptyInputOrderedInputsToAmbient S hn ≫ pullback.fst b b = pullback.fst s b ≫ p :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem emptyInputOrderedInputsToAmbient_snd :
    emptyInputOrderedInputsToAmbient S hn ≫ pullback.snd b b = pullback.snd s b := by
  simp only [emptyInputOrderedInputsToAmbient, pullback.map, pullback.lift_snd, Category.comp_id]

instance : IsFinite (emptyInputOrderedInputsToAmbient S hn) :=
  MorphismProperty.pullbackMap (P := @IsFinite) (f := s) (g := b) (f' := b) (g' := b)
    (inferInstance : IsFinite p) (inferInstance : IsFinite (𝟙 (ferrersScheme S hn)))
    rfl (Category.id_comp _).symm

/-- The native matching scheme of the surviving input and output ordered lists. -/
abbrev emptyInputOrderedMatching : Scheme.{u} := pullback o o

private theorem matching_over_base : pullback.fst o o ≫ s = pullback.snd o o ≫ s := by
  calc
    _ = (pullback.fst o o ≫ o) ≫ orderedPointToBase S n := by
      rw [Category.assoc, isospectralToOrderedPoints_comp_toBase]
    _ = (pullback.snd o o ≫ o) ≫ orderedPointToBase S n :=
      congrArg (fun f ↦ f ≫ orderedPointToBase S n) (pullback.condition (f := o) (g := o))
    _ = _ := by rw [Category.assoc, isospectralToOrderedPoints_comp_toBase]

/-- Keep the ordered input and forget the ordering of the matching output. -/
def emptyInputOrderedMatchingToInputs : emptyInputOrderedMatching S hn ⟶ emptyInputOrderedInputs S hn :=
  pullback.lift (pullback.fst o o) (pullback.snd o o ≫ p)
    (by simpa only [Category.assoc] using matching_over_base S hn)

@[reassoc (attr := simp)]
theorem emptyInputOrderedMatchingToInputs_fst :
    emptyInputOrderedMatchingToInputs S hn ≫ pullback.fst s b = pullback.fst o o :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem emptyInputOrderedMatchingToInputs_snd :
    emptyInputOrderedMatchingToInputs S hn ≫ pullback.snd s b = pullback.snd o o ≫ p :=
  pullback.lift_snd _ _ _

/-- The ordered matching projection to the Hilbert ambient pair. -/
def emptyInputOrderedMatchingToAmbient : emptyInputOrderedMatching S hn ⟶ emptyInputGraphAmbient S hn :=
  emptyInputOrderedMatchingToInputs S hn ≫ emptyInputOrderedInputsToAmbient S hn

@[reassoc (attr := simp)]
theorem emptyInputOrderedMatchingToAmbient_fst :
    emptyInputOrderedMatchingToAmbient S hn ≫ pullback.fst b b = pullback.fst o o ≫ p := by
  simp only [emptyInputOrderedMatchingToAmbient, Category.assoc,
    emptyInputOrderedInputsToAmbient_fst, emptyInputOrderedMatchingToInputs_fst_assoc]

@[reassoc (attr := simp)]
theorem emptyInputOrderedMatchingToAmbient_snd :
    emptyInputOrderedMatchingToAmbient S hn ≫ pullback.snd b b = pullback.snd o o ≫ p := by
  simp only [emptyInputOrderedMatchingToAmbient, Category.assoc,
    emptyInputOrderedInputsToAmbient_snd, emptyInputOrderedMatchingToInputs_snd]

private theorem matchingToInputs_factor :
    emptyInputOrderedMatchingToInputs S hn =
      (pullback.map o o (o ≫ orderedPointToBase S n) (o ≫ orderedPointToBase S n)
        (𝟙 _) (𝟙 _) (orderedPointToBase S n) (Category.id_comp _).symm (Category.id_comp _).symm) ≫
      (pullback.congrHom (isospectralToOrderedPoints_comp_toBase S hn)
        (isospectralToOrderedPoints_comp_toBase S hn)).hom ≫
      pullback.map s s s b (𝟙 _) p (𝟙 _) (by simp) (Category.comp_id _) := by
  apply pullback.hom_ext <;> simp [pullback.map, pullback.congrHom]

instance : IsFinite (emptyInputOrderedMatchingToInputs S hn) := by
  let toBase := orderedPointToBase S n
  have hc : IsClosedImmersion (pullback.diagonal toBase) := by
    let : IsSeparated toBase := by
      unfold toBase orderedPointToBase
      infer_instance
    infer_instance
  let _ := MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (pullback_map_diagonal_isPullback o o toBase) hc
  let _ := MorphismProperty.pullbackMap (P := @IsFinite) (f := s) (g := s) (f' := s) (g' := b)
    (inferInstance : IsFinite (𝟙 (isospectralHilbertScheme S hn))) (inferInstance : IsFinite p)
    (Category.id_comp _).symm rfl
  rw [matchingToInputs_factor]
  infer_instance

instance : IsFinite (emptyInputOrderedMatchingToAmbient S hn) :=
  inferInstanceAs (IsFinite (emptyInputOrderedMatchingToInputs S hn ≫ emptyInputOrderedInputsToAmbient S hn))

end Ordered

section HilbertComparison

variable (S : Type u) [CommRing S]

private theorem emptyLeftInputIso_over_base (n : ℕ) :
    (emptyLeftInputIso S n).hom ≫ hilbertToBase S n = hilbertInputPairToBase S 0 n :=
  (pullback.condition (f := hilbertToBase S 0) (g := hilbertToBase S n)).symm

/-- Remove the empty left Hilbert factor and identify the output length. -/
def emptyLeftHilbertAmbientIso (n : ℕ) :
    hilbertTriple S 0 n (0 + n) ≅ pullback (hilbertToBase S n) (hilbertToBase S n) :=
  asIso (pullback.map (hilbertInputPairToBase S 0 n) (hilbertToBase S (0 + n))
    (hilbertToBase S n) (hilbertToBase S n) (emptyLeftInputIso S n).hom
    (eqToHom (congrArg (hilbertScheme S) (Nat.zero_add n))) (𝟙 _)
    ((Category.comp_id _).trans (emptyLeftInputIso_over_base S n).symm)
    ((Category.comp_id _).trans (hilbertToBase_cast S (Nat.zero_add n)).symm))

/-- Remove the empty right Hilbert factor. -/
def emptyRightHilbertAmbientIso (n : ℕ) :
    hilbertTriple S n 0 n ≅ pullback (hilbertToBase S n) (hilbertToBase S n) :=
  asIso (pullback.map (hilbertInputPairToBase S n 0) (hilbertToBase S n)
    (hilbertToBase S n) (hilbertToBase S n) (emptyRightInputIso S n).hom (𝟙 _) (𝟙 _)
    (Category.comp_id _) (by simp))

@[reassoc (attr := simp)]
theorem emptyLeftHilbertAmbientIso_hom_fst (n : ℕ) :
    (emptyLeftHilbertAmbientIso S n).hom ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ (emptyLeftInputIso S n).hom :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem emptyLeftHilbertAmbientIso_hom_snd (n : ℕ) :
    (emptyLeftHilbertAmbientIso S n).hom ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ eqToHom (congrArg (hilbertScheme S) (Nat.zero_add n)) :=
  pullback.lift_snd _ _ _

@[reassoc (attr := simp)]
theorem emptyRightHilbertAmbientIso_hom_fst (n : ℕ) :
    (emptyRightHilbertAmbientIso S n).hom ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ (emptyRightInputIso S n).hom :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem emptyRightHilbertAmbientIso_hom_snd (n : ℕ) :
    (emptyRightHilbertAmbientIso S n).hom ≫ pullback.snd _ _ = pullback.snd _ _ := by
  exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)

/-- The native graph for an empty right input is carried to the diagonal. -/
theorem emptyRightHilbertGraph_to_diagonal (n : ℕ) :
    hilbertUnionGraphMap S n 0 ≫ (emptyRightHilbertAmbientIso S n).hom =
      (hilbertDisjointPairOpen S n 0).ι ≫ (emptyRightInputIso S n).hom ≫ emptyInputUnionGraph S n := by
  apply pullback.hom_ext
  · simp only [Category.assoc, emptyRightHilbertAmbientIso_hom_fst, pullback.diagonal_fst, Category.comp_id]
    exact hilbertUnionGraphMap_fst_assoc S n 0 (emptyRightInputIso S n).hom
  · simp only [Category.assoc, emptyRightHilbertAmbientIso_hom_snd, pullback.diagonal_snd, Category.comp_id]
    exact hilbertUnionGraphMap_snd S n 0

/-- The native graph for an empty left input is carried to the diagonal. -/
theorem emptyLeftHilbertGraph_to_diagonal (n : ℕ) :
    hilbertUnionGraphMap S 0 n ≫ (emptyLeftHilbertAmbientIso S n).hom =
      (hilbertDisjointPairOpen S 0 n).ι ≫ (emptyLeftInputIso S n).hom ≫ emptyInputUnionGraph S n := by
  apply pullback.hom_ext
  · simp only [Category.assoc, emptyLeftHilbertAmbientIso_hom_fst, pullback.diagonal_fst, Category.comp_id]
    exact hilbertUnionGraphMap_fst_assoc S 0 n (emptyLeftInputIso S n).hom
  · simp only [Category.assoc, emptyLeftHilbertAmbientIso_hom_snd, pullback.diagonal_snd, Category.comp_id]
    refine (hilbertUnionGraphMap_snd_assoc S 0 n _).trans ?_
    cases n with
    | zero =>
      have hp : pullback.fst (hilbertToBase S 0) (hilbertToBase S 0) = pullback.snd _ _ := by
        simpa only [hilbertToBase, Category.comp_id] using
          (pullback.condition (f := hilbertToBase S 0) (g := hilbertToBase S 0))
      change ((hilbertDisjointPairOpen S 0 0).ι ≫ pullback.fst (hilbertToBase S 0) (hilbertToBase S 0)) ≫
        𝟙 (hilbertScheme S 0) = (hilbertDisjointPairOpen S 0 0).ι ≫ pullback.snd _ _
      exact (Category.comp_id _).trans (congrArg ((hilbertDisjointPairOpen S 0 0).ι ≫ ·) hp)
    | succ n =>
      simp only [hilbertDisjointUnion, emptyLeftInputIso, asIso_hom, Category.assoc,
        eqToHom_trans, eqToHom_refl, Category.comp_id]

end HilbertComparison

section GraphImage

private def wholeOpenIso {X : Scheme.{u}} (U : X.Opens) (hU : U = ⊤) : (U : Scheme) ≅ X := by
  let : IsIso U.ι := isIso_of_isOpenImmersion_of_opensRange_eq_top U.ι (by
    rw [Scheme.Opens.opensRange_ι, hU])
  exact asIso U.ι

private theorem closedGraphImage_comp {U X H Y : Scheme.{u}} (g : U ⟶ X) [IsClosedImmersion g]
    (e : X ≅ Y) (i : U ≅ H) (d : H ⟶ Y) (h : g ≫ e.hom = i.hom ≫ d) :
    g.imageι ≫ e.hom = ((asIso g.toImage).symm ≪≫ i).hom ≫ d := by
  apply (cancel_epi g.toImage).mp
  rw [← Category.assoc g.toImage g.imageι, Scheme.Hom.toImage_imageι, h]
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_inv, Category.assoc, IsIso.hom_inv_id_assoc]

variable (K : Type u) [Field K]

private def emptyLeftGraphSourceIso (n : ℕ) :
    (hilbertDisjointPairOpen K 0 n : Scheme) ≅ hilbertScheme K n :=
  wholeOpenIso (hilbertDisjointPairOpen K 0 n) (by cases n <;> rfl) ≪≫ emptyLeftInputIso K n

private def emptyRightGraphSourceIso (n : ℕ) :
    (hilbertDisjointPairOpen K n 0 : Scheme) ≅ hilbertScheme K n :=
  wholeOpenIso (hilbertDisjointPairOpen K n 0) rfl ≪≫ emptyRightInputIso K n

/-- The schematic graph image with empty left input is its surviving Hilbert factor. -/
def emptyLeftHilbertGraphClosureIso (n : ℕ) :
    (hilbertUnionGraphMap K 0 n).image ≅ hilbertScheme K n := by
  let : IsClosedImmersion (hilbertUnionGraphMap K 0 n) :=
    isClosedImmersion_hilbertUnionGraph_of_empty K 0 n (Or.inl rfl)
  exact (asIso (hilbertUnionGraphMap K 0 n).toImage).symm ≪≫ emptyLeftGraphSourceIso K n

/-- The schematic graph image with empty right input is its surviving Hilbert factor. -/
def emptyRightHilbertGraphClosureIso (n : ℕ) :
    (hilbertUnionGraphMap K n 0).image ≅ hilbertScheme K n := by
  let : IsClosedImmersion (hilbertUnionGraphMap K n 0) :=
    isClosedImmersion_hilbertUnionGraph_of_empty K n 0 (Or.inr rfl)
  exact (asIso (hilbertUnionGraphMap K n 0).toImage).symm ≪≫ emptyRightGraphSourceIso K n

@[reassoc]
theorem emptyLeftHilbertGraphClosureIso_hom_diagonal (n : ℕ) :
    (hilbertUnionGraphMap K 0 n).imageι ≫ (emptyLeftHilbertAmbientIso K n).hom =
      (emptyLeftHilbertGraphClosureIso K n).hom ≫ emptyInputUnionGraph K n := by
  let : IsClosedImmersion (hilbertUnionGraphMap K 0 n) :=
    isClosedImmersion_hilbertUnionGraph_of_empty K 0 n (Or.inl rfl)
  exact closedGraphImage_comp _ _ _ _ (emptyLeftHilbertGraph_to_diagonal K n)

@[reassoc]
theorem emptyRightHilbertGraphClosureIso_hom_diagonal (n : ℕ) :
    (hilbertUnionGraphMap K n 0).imageι ≫ (emptyRightHilbertAmbientIso K n).hom =
      (emptyRightHilbertGraphClosureIso K n).hom ≫ emptyInputUnionGraph K n := by
  let : IsClosedImmersion (hilbertUnionGraphMap K n 0) :=
    isClosedImmersion_hilbertUnionGraph_of_empty K n 0 (Or.inr rfl)
  exact closedGraphImage_comp _ _ _ _ (emptyRightHilbertGraph_to_diagonal K n)

end GraphImage

end QtSelection.Geometry.Character
