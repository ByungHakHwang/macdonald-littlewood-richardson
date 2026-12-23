import QtSelection.LR.Horn.Spectra.SchubertGenericEmptiness
import QtSelection.LR.Horn.Spectra.SchubertGenericRowPieri

/-!
# The generic plane count for horizontal Pieri

The separated intervals give one incident plane on a principal open
set. In the remaining cases the incidence fibre is generically empty.
These counts equal the tableau coefficient for a row input.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {n p q d : ℕ}

/-- For a top-degree row Pieri triple, the number of incident planes on
a nonempty principal open set of frame triples is its LR coefficient. -/
theorem exists_principal_open_card_row_pieri_incidence
    (eA eB eC : Fin p ⊕ Fin q ≃ Fin n) (hp : 0 < p) (hq : 0 < q)
    (hA : StrictMono fun i ↦ eA (.inl i)) (hB : StrictMono fun i ↦ eB (.inl i))
    (hC : StrictMono fun i ↦ eC (.inl i))
    (hRow : pi (selectedSpectralSlots eB) = rowShape d)
    (hDegree : (pi (selectedSpectralSlots eC)).card = (pi (selectedSpectralSlots eA)).card + d) :
    ∃ f : MvPolynomial (Fin 3 × Fin n × Fin n) ℂ, f ≠ 0 ∧ ∀ x, MvPolynomial.eval x f ≠ 0 →
      Nat.card {W : Submodule ℂ (Fin n → ℂ) // Module.finrank ℂ W = p ∧
        ∀ j i, splitCoordinateFlagDimensions p j i ≤ Module.finrank ℂ
          ↥(W ⊓ matrixFlagKernel (splitCoordinateFlagSteps eA eB eC j i) (schubertFrameMatrix x j))} =
        coefficient (pi (selectedSpectralSlots eA)) (pi (selectedSpectralSlots eB)) (pi (selectedSpectralSlots eC)) := by
  classical
  let I := selectedSpectralSlots eA
  let J := selectedSpectralSlots eB
  let K := selectedSpectralSlots eC
  have hI : I.card = p := card_selectedSpectralSlots eA
  have hJ : J.card = p := card_selectedSpectralSlots eB
  have hK : K.card = p := card_selectedSpectralSlots eC
  let Inc (x : Fin 3 × Fin n × Fin n → ℂ) (W : Submodule ℂ (Fin n → ℂ)) : Prop := Module.finrank ℂ W = p ∧
    ∀ j i, splitCoordinateFlagDimensions p j i ≤ Module.finrank ℂ
      ↥(W ⊓ matrixFlagKernel (splitCoordinateFlagSteps eA eB eC j i) (schubertFrameMatrix x j))
  change ∃ f : MvPolynomial (Fin 3 × Fin n × Fin n) ℂ, f ≠ 0 ∧ ∀ x, MvPolynomial.eval x f ≠ 0 →
    Nat.card {W // Inc x W} = coefficient (pi I) (pi J) (pi K)
  by_cases hStrip : HorizontalStrip (pi I) (pi K)
  · have hCoeff : coefficient (pi I) (pi J) (pi K) = 1 := by
      change pi J = rowShape d at hRow
      rw [hRow, (coefficient_rowShape_eq_one_iff _ _ _).mpr ⟨hStrip, hDegree⟩]
    obtain ⟨hPos, hDisjoint⟩ := (horizontalStrip_pi_iff_disjoint_intervals I K hI hK).mp hStrip
    have hSum := sum_sub_of_pi_card_add I K hI hK hPos hDegree
    have ha := split_inl_eq_orderEmb eA hA
    have hc := split_inl_eq_orderEmb eC hC
    change (fun i : Fin p ↦ eA (.inl i)) = I.orderEmbOfFin hI at ha
    change (fun i : Fin p ↦ eC (.inl i)) = K.orderEmbOfFin hK at hc
    rw [← ha, ← hc] at hPos hDisjoint hSum
    have hSlots (i : Fin p) : (eB (.inl i)).val = i.val + (if i.rev.val = 0 then d else 0) := by
      have hb : (fun i : Fin p ↦ eB (.inl i)) = J.orderEmbOfFin hJ := split_inl_eq_orderEmb eB hB
      rw [show eB (.inl i) = J.orderEmbOfFin hJ i from congrFun hb i]
      exact row_slots_of_pi_eq_rowShape J hJ hRow i
    obtain ⟨f, hf, hOne⟩ := exists_principal_open_unique_row_pieri_incidence eA eB eC hp
      hA.monotone hC.monotone hSlots hPos hDisjoint hSum
    refine ⟨f, hf, fun x hx ↦ ?_⟩
    obtain ⟨W, hW, hUnique⟩ := hOne x hx
    let : Unique {W // Inc x W} := ⟨⟨⟨W, hW⟩⟩, fun V ↦ Subtype.ext (hUnique V.val V.property)⟩
    rw [hCoeff]
    exact Nat.card_unique
  · have hCoeff : coefficient (pi I) (pi J) (pi K) = 0 := by
      change pi J = rowShape d at hRow
      rw [hRow, (coefficient_rowShape_eq_zero_iff _ _ _).mpr (fun h ↦ hStrip h.1)]
    have hNoGeom : ¬ GeometricHornIndices I J K := by
      intro h
      have hPos := coefficient_pos_of_geometricHornIndices_of_pi_row h hRow hDegree
      rw [hCoeff] at hPos
      exact (Nat.lt_irrefl 0) hPos
    obtain ⟨f, hf, hNone⟩ := exists_principal_open_empty_geometricHornIndices eA eB eC hp hq hA hB hC hNoGeom
    refine ⟨f, hf, fun x hx ↦ ?_⟩
    let : IsEmpty {W // Inc x W} := ⟨fun W ↦ hNone x hx ⟨W.val, W.property⟩⟩
    rw [hCoeff]
    exact Nat.card_of_isEmpty

end QtSelection.LR.Horn
