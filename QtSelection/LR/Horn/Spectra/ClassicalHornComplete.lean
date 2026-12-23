import QtSelection.LR.Horn.Spectra.ClassicalBoundaryCrossing
import QtSelection.LR.Horn.Spectra.ClassicalDegreeWall
import QtSelection.LR.Horn.Spectra.ClassicalStrictDomain
import QtSelection.LR.Horn.Spectra.HermitianTraceGluing
import QtSelection.LR.Horn.Spectra.TwoBlockHornComplete

/-!
# The classical Horn criterion

Actual common reducing splits of simple signed spectra either lie on a
top-degree Schubert inequality or admit realizations on both sides of the
corresponding partial-trace wall. Gluing from a strict seed proves
sufficiency for simple spectra; closedness gives the weak criterion.
-/

noncomputable section

open Filter Set
open scoped Topology

namespace QtSelection.LR.Horn

private theorem classical_crossing_of_topDegreeSchubertLR {n : ℕ}
    (hLR : TopDegreeSchubertLR (n + 1)) {α β γ : Fin (n + 1) → ℝ}
    (hα : StrictAnti α) (hβ : StrictAnti β) (hγ : StrictAnti γ)
    (hTests : StrictClassicalInequalities α β γ) (hReal : HermitianSpectra α β γ)
    (hLocal : ¬ ∀ᶠ g in 𝓝[{s | TraceCondition α β s}] γ,
      Antitone g → HermitianSpectra α β g) :
    ∃ I J K : Finset (Fin (n + 1)), 0 < K.card ∧ K.card < n + 1 ∧
      I.card = K.card ∧ J.card = K.card ∧
      (∑ k ∈ K, γ k) = (∑ i ∈ I, α i) + ∑ j ∈ J, β j ∧
      ∀ V ∈ 𝓝 γ,
        (∃ g ∈ V, (∑ k ∈ K, γ k) < (∑ k ∈ K, g k) ∧ HermitianSpectra α β g) ∧
        (∃ g ∈ V, (∑ k ∈ K, g k) < (∑ k ∈ K, γ k) ∧ HermitianSpectra α β g) := by
  obtain ⟨A, B, hA, hB, hAS, hBS, hCS⟩ := hReal
  have hComm : ∃ S : tracelessHermitian (n + 1), S ≠ 0 ∧ Commute S.val A ∧ Commute S.val B := by
    by_contra! hNo
    apply hLocal
    rw [← hAS, ← hBS, ← hCS]
    exact eventually_hermitianSpectra_of_traceless_commutant hA hB
      (fun S hSA hSB ↦ by_contra fun hS ↦ hNo S hS hSA hSB)
  obtain ⟨S, hS, hSA, hSB⟩ := hComm
  obtain ⟨D, heA, heB, heC⟩ := exists_hermitianCommonSpectralNormalForm_of_traceless_commutant
    hA hB hS hSA hSB
  rw [hAS] at heA
  rw [hBS] at heB
  rw [hCS] at heC
  obtain ⟨eA⟩ := heA
  obtain ⟨eB⟩ := heB
  obtain ⟨eC⟩ := heC
  obtain ⟨hPos, hProper, hI, hJ, hEq, hCases⟩ :=
    D.classical_partialTrace_degree_or_cross hA hB hAS hBS hCS hα hβ hγ eA eB eC
  let I := selectedSpectralSlots eA.index
  let J := selectedSpectralSlots eB.index
  let K := selectedSpectralSlots eC.index
  change I.card = K.card at hI
  change J.card = K.card at hJ
  change 0 < K.card at hPos
  change K.card < n + 1 at hProper
  change (∑ k ∈ K, γ k) = (∑ i ∈ I, α i) + ∑ j ∈ J, β j at hEq
  rcases hCases with hDegree | hDegree | hCross
  · have hGeom := geometricHornIndices_of_selected_degree_simple_split D.p_pos D.q_pos
      (D.leftA_isHermitian hA) (D.leftB_isHermitian hB) (D.rightA_isHermitian hA)
      (D.rightB_isHermitian hB) hα hβ hγ eA eB eC hDegree
    have hPosLR := (hLR I J K hI hJ hPos hProper hDegree).mp hGeom
    exact ((hTests I J K hI hJ hPos hProper hPosLR).ne hEq).elim
  · have hGeom := geometricHornIndices_of_compl_degree_simple_split D.p_pos D.q_pos
      (D.leftA_isHermitian hA) (D.leftB_isHermitian hB) (D.rightA_isHermitian hA)
      (D.rightB_isHermitian hB) hα hβ hγ eA eB eC hDegree
    have hCard (S : Finset (Fin (n + 1))) : Sᶜ.card = n + 1 - S.card := by
      simp only [Finset.card_compl, Fintype.card_fin]
    have hI' : Iᶜ.card = Kᶜ.card := by rw [hCard, hCard, hI]
    have hJ' : Jᶜ.card = Kᶜ.card := by rw [hCard, hCard, hJ]
    have hPos' : 0 < Kᶜ.card := by rw [hCard]; omega
    have hProper' : Kᶜ.card < n + 1 := by rw [hCard]; omega
    have hPosLR := (hLR Iᶜ Jᶜ Kᶜ hI' hJ' hPos' hProper' hDegree).mp hGeom
    have hEq' := compl_selectedSpectralSlots_sum_eq_of_split (D.leftA_isHermitian hA)
      (D.leftB_isHermitian hB) (D.rightA_isHermitian hA) (D.rightB_isHermitian hB) eA eB eC
    exact ((hTests Iᶜ Jᶜ Kᶜ hI' hJ' hPos' hProper' hPosLR).ne hEq').elim
  · exact ⟨I, J, K, hPos, hProper, hI, hJ, hEq, hCross⟩

private theorem hermitianSpectra_of_strictClassicalInequalities {n : ℕ}
    (hLR : TopDegreeSchubertLR (n + 1)) {α β γ : Fin (n + 1) → ℝ}
    (hα : StrictAnti α) (hβ : StrictAnti β) (hγ : StrictAnti γ)
    (hTrace : TraceCondition α β γ) (hTests : StrictClassicalInequalities α β γ) :
    HermitianSpectra α β γ := by
  let t := (∑ i, α i) + ∑ j, β j
  let z := hornTraceProjection γ
  have hChart : hornTraceChart t z = γ := hornTraceChart_projection hTrace.symm
  have hz : z ∈ classicalStrictDomain α β t := by
    change StrictAnti (hornTraceChart t z) ∧ StrictClassicalInequalities α β (hornTraceChart t z)
    rw [hChart]
    exact ⟨hγ, hTests⟩
  obtain ⟨g₀, hg₀, hReal₀, hTests₀, hLocal₀⟩ :=
    exists_hermitianSpectra_strictClassicalInequalities (Nat.succ_pos n) hα hβ
  let z₀ := hornTraceProjection g₀
  have hChart₀ : hornTraceChart t z₀ = g₀ :=
    hornTraceChart_projection (hermitianSpectra_trace hReal₀).symm
  have hz₀ : z₀ ∈ classicalStrictDomain α β t := by
    change StrictAnti (hornTraceChart t z₀) ∧ StrictClassicalInequalities α β (hornTraceChart t z₀)
    rw [hChart₀]
    exact ⟨hg₀, hTests₀⟩
  have hOpen := isOpen_classicalStrictDomain α β t
  have hConv := convex_classicalStrictDomain α β t
  have hOrd (x) (hx : x ∈ classicalStrictDomain α β t) : Antitone (hornTraceChart t x) :=
    hx.1.antitone
  have hSeed : ∃ x ∈ classicalStrictDomain α β t \ hermitianTraceWallIntersections α β t,
      HermitianSpectra α β (hornTraceChart t x) := by
    rw [← hChart₀] at hLocal₀
    have hTraceTend := hornTraceChart_tendsto_within_hermitianTrace (α := α) (β := β) rfl z₀
    obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp (hTraceTend hLocal₀)
    let U := Metric.ball z₀ r ∩ classicalStrictDomain α β t
    obtain ⟨x, hx, hOff⟩ := (dense_compl_hermitianTraceWalls α β t).inter_open_nonempty U
      (Metric.isOpen_ball.inter hOpen) ⟨z₀, Metric.mem_ball_self hr, hz₀⟩
    exact ⟨x, ⟨hx.2, fun h ↦ hOff (hermitianTraceWallIntersections_subset_walls α β t h)⟩,
      hBall hx.1 (hOrd x hx.2)⟩
  rw [← hChart]
  refine hermitianSpectra_of_open_convex_traceDomain (α := α) (β := β) (t := t) rfl
    hOpen hConv hOrd hSeed ?_ z hz
  intro x hx hReal hLocal
  have hxStrict := (show StrictAnti (hornTraceChart t x) ∧
    StrictClassicalInequalities α β (hornTraceChart t x) from hx.1)
  obtain ⟨I, J, K, hPos, hProper, hI, hJ, hEq, hCross⟩ :=
    classical_crossing_of_topDegreeSchubertLR hLR hα hβ hxStrict.1 hxStrict.2 hReal hLocal
  obtain ⟨w, hwSlots, hw⟩ := exists_hermitianTraceWall (α := α) (β := β) hPos hProper (hI.trans hJ.symm) hI
  have hActive := (hw (hornTraceChart t x) (hermitianSpectra_trace hReal)).mpr hEq
  exact ⟨w, hActive, HermitianTraceWall.crossesLocally_of_spectrum_nhds rfl hActive hwSlots rfl hCross⟩

/-- Classical Horn's theorem for every rank and arbitrary decreasing real
eigenvalue lists, including signed spectra and repeated eigenvalues. -/
theorem classicalHornCriterion (n : ℕ) : ClassicalHornCriterion n := by
  intro α β γ hα hβ hγ
  have hLR := topDegreeSchubertLR n
  refine ⟨fun h ↦ ⟨hermitianSpectra_trace h, classicalInequalities_of_topDegreeSchubertLR hLR h⟩, ?_⟩
  rintro ⟨hTrace, hTests⟩
  cases n with
  | zero =>
    let hZero := isHermitian_diagonal_ofReal (0 : Fin 0 → ℝ)
    exact ⟨_, _, hZero, hZero, Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  | succ n =>
    exact hermitianSpectra_of_classicalInequalities_of_strict
      (fun _ _ _ ↦ hermitianSpectra_of_strictClassicalInequalities hLR) hα hβ hγ hTrace hTests

end QtSelection.LR.Horn
