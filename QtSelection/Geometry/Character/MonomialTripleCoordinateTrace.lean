import QtSelection.Geometry.Character.MonomialTripleChartActions
import QtSelection.Geometry.Character.OrderedTripleChartKoszulRelabel
import QtSelection.Geometry.Character.WeightedPermutationExteriorTrace

/-!
# Coordinate ordering for the actual weighted permutation trace
-/

noncomputable section

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas Koszul

set_option quotPrecheck false

private def twoAxes (A : Type) : A × Bool ≃ A ⊕ A where
  toFun x := if x.2 then Sum.inr x.1 else Sum.inl x.1
  invFun := Sum.elim (fun x ↦ (x, false)) (fun x ↦ (x, true))
  left_inv := by rintro ⟨x, b⟩; cases b <;> rfl
  right_inv := by intro x; cases x <;> rfl

variable {n m : ℕ} (D E : YoungDiagram) (hD : D.card = n) (hE : E.card = m)

local notation "L" => OrderedLabel.{0} D.card
local notation "M" => OrderedLabel.{0} E.card
local notation "G" => OrderedMatchingPerm.{0} n m

private abbrev inputLabelEquiv : OrderedLabel.{0} (n + m) ≃ L ⊕ M :=
  (orderedLabelConsecutiveEquiv n m).symm.trans
    ((monomialLabelOfCardEquiv D hD).sumCongr (monomialLabelOfCardEquiv E hE))

/-- Identify the actual common coordinate ordering with the two copies of
the consecutive input blocks. -/
def monomialTripleAxisLabelEquiv : KoszulFin.{0} (2 * (n + m)) ≃ (L ⊕ M) ⊕ (L ⊕ M) :=
  (Equiv.ulift.trans (orderedLabelCoordinateEquivFin (n + m)).symm).trans
    (((inputLabelEquiv D E hD hE).prodCongr (Equiv.refl Bool)).trans (twoAxes (L ⊕ M)))

/-- Relabel the first and second block using their native monomial labels. -/
def monomialTripleInputLabelPerm (g : G) : Equiv.Perm (L ⊕ M) :=
  Equiv.Perm.sumCongr ((monomialLabelOfCardEquiv D hD).permCongr g.1)
    ((monomialLabelOfCardEquiv E hE).permCongr g.2)

private theorem inputLabelEquiv_relabel (g : G) (i : OrderedLabel.{0} (n + m)) :
    inputLabelEquiv D E hD hE (orderedTripleLabelBlock g i) =
      monomialTripleInputLabelPerm D E hD hE g (inputLabelEquiv D E hD hE i) := by
  obtain ⟨j, rfl⟩ := (orderedLabelConsecutiveEquiv n m).surjective i
  have hBlock : orderedTripleLabelBlock g (orderedLabelConsecutiveEquiv n m j) =
      orderedLabelConsecutiveEquiv n m (Equiv.Perm.sumCongr g.1 g.2 j) := by
    simp only [orderedTripleLabelBlock, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rw [hBlock]
  simp only [inputLabelEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  cases j <;> simp [monomialTripleInputLabelPerm, Equiv.permCongr_apply]

private theorem axisLabelEquiv_relabel (g : G) (i : KoszulFin.{0} (2 * (n + m))) :
    monomialTripleAxisLabelEquiv D E hD hE (orderedTripleChartKoszulPerm g i) =
      Equiv.Perm.sumCongr (monomialTripleInputLabelPerm D E hD hE g) (monomialTripleInputLabelPerm D E hD hE g)
        (monomialTripleAxisLabelEquiv D E hD hE i) := by
  let e := (orderedLabelCoordinateEquivFin (n + m)).symm
  have hbase : e (orderedTripleChartKoszulPerm g i).down =
      (Equiv.prodCongr (orderedTripleLabelBlock g) (Equiv.refl Bool)) (e i.down) := by
    change (orderedLabelCoordinateEquivFin (n + m)).symm
      (orderedTripleEquationPerm g i.down) = _
    simp [orderedTripleEquationPerm, e, Equiv.permCongr_apply]
  unfold monomialTripleAxisLabelEquiv
  change twoAxes _ ((inputLabelEquiv D E hD hE).prodCongr (Equiv.refl Bool)
    (e (orderedTripleChartKoszulPerm g i).down)) =
    Equiv.Perm.sumCongr _ _ (twoAxes _ ((inputLabelEquiv D E hD hE).prodCongr (Equiv.refl Bool) (e i.down)))
  rw [hbase]
  rcases q : e i.down with ⟨j', b'⟩
  cases b' <;> simp [twoAxes] <;> exact inputLabelEquiv_relabel D E hD hE g j'

/-- Twice the native input permutation is the coordinate permutation after
reindexing by the actual label and axis bijection. -/
theorem monomialTripleAxisLabelEquiv_permCongr (g : G) :
    (monomialTripleAxisLabelEquiv D E hD hE).permCongr (orderedTripleChartKoszulPerm g) =
      Equiv.Perm.sumCongr (monomialTripleInputLabelPerm D E hD hE g) (monomialTripleInputLabelPerm D E hD hE g) := by
  ext j
  simpa only [Equiv.permCongr_apply, Equiv.apply_symm_apply] using
    axisLabelEquiv_relabel D E hD hE g ((monomialTripleAxisLabelEquiv D E hD hE).symm j)

variable (F : YoungDiagram) (hF : F.card = n + m)

/-- The output gets the block permutation conjugated by the same label
bijection that occurs in the Macdonald fibre character. -/
theorem monomialTripleConsecutiveLabelEquiv_permCongr (g : G) :
    (monomialTripleConsecutiveLabelEquiv D E F hD hE hF).permCongr (monomialTripleInputLabelPerm D E hD hE g) =
      (monomialLabelOfCardEquiv F hF).permCongr (orderedTripleLabelBlock g) := by
  let e := monomialLabelOfCardEquiv F hF
  apply Equiv.ext
  intro i
  obtain ⟨j, rfl⟩ := e.surjective i
  have h := inputLabelEquiv_relabel D E hD hE g j
  have hleft (x) : (monomialTripleConsecutiveLabelEquiv D E F hD hE hF).symm (e x) =
      inputLabelEquiv D E hD hE x := by
    simp [e, monomialTripleConsecutiveLabelEquiv, inputLabelEquiv]
  have hright (x) : monomialTripleConsecutiveLabelEquiv D E F hD hE hF (inputLabelEquiv D E hD hE x) = e x := by
    rw [← hleft x, Equiv.apply_symm_apply]
  change monomialTripleConsecutiveLabelEquiv D E F hD hE hF
    (monomialTripleInputLabelPerm D E hD hE g ((monomialTripleConsecutiveLabelEquiv D E F hD hE hF).symm (e j))) =
      e (orderedTripleLabelBlock g (e.symm (e j)))
  rw [hleft, Equiv.symm_apply_apply, ← h, hright]

section Weights

variable (K : Type) [CommRing K]

private abbrev orderedAxisWeight (s t : Kˣ) (i : KoszulFin.{0} (2 * (n + m))) : K :=
  CycleForm.pencilWeights (s : K) (t : K) (((orderedLabelCoordinateEquivFin.{0} (n + m)).symm i.down).2)

/-- The scalar matrix of torus weights in the actual coordinate ordering. -/
def monomialTripleFibreScaleMatrix (s t : Kˣ) : Matrix (KoszulFin.{0} (2 * (n + m))) (KoszulFin.{0} (2 * (n + m))) K :=
  Matrix.diagonal (orderedAxisWeight K s t)

local notation "indices" => KoszulFin (2 * (n + m))
local notation "basis[" i "]" => Pi.basisFun K i

private theorem monomialTripleAxisLabelEquiv_symm_weight_left (s t : Kˣ) (i : L ⊕ M) :
    orderedAxisWeight K s t ((monomialTripleAxisLabelEquiv D E hD hE).symm (.inl i)) = (s : K) := by
  simp [orderedAxisWeight, monomialTripleAxisLabelEquiv, twoAxes, CycleForm.pencilWeights]

private theorem monomialTripleAxisLabelEquiv_symm_weight_right (s t : Kˣ) (i : L ⊕ M) :
    orderedAxisWeight K s t ((monomialTripleAxisLabelEquiv D E hD hE).symm (.inr i)) = (t : K) := by
  simp [orderedAxisWeight, monomialTripleAxisLabelEquiv, twoAxes, CycleForm.pencilWeights]

/-- After identifying the actual equation indices with label blocks and
axes, the alternating exterior trace is the native weighted block trace. -/
theorem alternating_exteriorTrace_monomialTripleMatrix (s t : Kˣ) (g : G) :
    (∑ r ∈ Finset.range (2 * (n + m) + 1), (-1 : K) ^ r * LinearMap.trace K (⋀[K]^r (indices → K))
      (exteriorPower.map r (Matrix.toLin basis[indices] basis[indices]
        (monomialTripleFibreScaleMatrix K s t * ((orderedTripleChartKoszulPerm g)⁻¹).permMatrix K)))) =
    ∑ r ∈ Finset.range (Fintype.card ((L ⊕ M) ⊕ (L ⊕ M)) + 1),
      (-1 : K) ^ r * LinearMap.trace K (⋀[K]^r ((L ⊕ M) ⊕ (L ⊕ M) → K))
        (exteriorPower.map r (permutationCoordinateMap (monomialTripleInputLabelPerm D E hD hE g)⁻¹ (s : K) (t : K))) := by
  have h := alternating_exteriorTrace_weightedPermutation_reindex (monomialTripleAxisLabelEquiv D E hD hE)
    (orderedTripleChartKoszulPerm g) (monomialTripleInputLabelPerm D E hD hE g)
    (monomialTripleAxisLabelEquiv_permCongr D E hD hE g) (orderedAxisWeight K s t) (s : K) (t : K)
    (monomialTripleAxisLabelEquiv_symm_weight_left D E hD hE K s t)
    (monomialTripleAxisLabelEquiv_symm_weight_right D E hD hE K s t)
  simpa only [Fintype.card_ulift, Fintype.card_fin, monomialTripleFibreScaleMatrix] using h

end Weights

end QtSelection.Geometry.Character
