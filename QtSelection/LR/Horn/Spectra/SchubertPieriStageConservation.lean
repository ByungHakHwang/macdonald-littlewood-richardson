import QtSelection.LR.Horn.Spectra.SchubertPieriStageClosedness
import QtSelection.LR.Horn.Spectra.CompactIncidenceRegularity
import QtSelection.LR.Horn.Spectra.LocalIncidenceBaseChange

/-!
# Conservation along a fixed retained-frame Pieri pencil

Local inverse charts at every special solution make the compact
special fibre finite and preserve its cardinality for all nearby
pencil parameters with the retained frames fixed.
-/

noncomputable section

open Filter Set Topology
open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p r : ℕ}

private abbrev Frames (n : ℕ) := Fin 3 × Fin n × Fin n → ℂ
private abbrev Gr (n p : ℕ) := GrassmannianSpace (EuclideanSpace ℂ (Fin n)) p

/-- A regular special fibre of the intermediate pencil has its exact
finite cardinality throughout a neighborhood of the special parameter. -/
theorem eventually_card_schubertPieriStageFiber_eq_of_localInverses
    (L : Fin 3 → Finset (Fin n)) (a b : Fin r → Fin n) (j : Fin r) (O : Finset (Fin n)) (l : ℕ)
    (x : Frames n) (hx : ∀ i, (parameterFrameMatrix x i).det ≠ 0) (t₀ : ℂ)
    (hLocal : ∀ z : schubertPieriStageIncidenceSet L p a b j O l, z.val.2 = (x,t₀) →
      ∃ U : OpenPartialHomeomorph (schubertPieriStageIncidenceSet L p a b j O l) (Frames n × ℂ),
        z ∈ U.source ∧ EqOn U (fun w : schubertPieriStageIncidenceSet L p a b j O l ↦ w.val.2) U.source) :
    ∀ᶠ t in 𝓝 t₀,
      Finite (CompactIncidenceFiber (schubertPieriStageIncidenceSet L p a b j O l) (x,t)) ∧
      Nat.card (CompactIncidenceFiber (schubertPieriStageIncidenceSet L p a b j O l) (x,t)) =
        Nat.card (CompactIncidenceFiber (schubertPieriStageIncidenceSet L p a b j O l) (x,t₀)) := by
  let C := schubertPieriStageIncidenceSet L p a b j O l
  let C' : Set (Gr n p × SchubertInvertibleTerminalBase n) := {u | (u.1,u.2.val) ∈ C}
  let g (t : ℂ) : Frames n × ℂ := (x,t)
  let g' (t : ℂ) : SchubertInvertibleTerminalBase n := ⟨g t,hx⟩
  have hg : Continuous g := continuous_const.prodMk continuous_id
  have hg' : Continuous g' := hg.subtype_mk _
  let F := compactIncidenceBaseChange C g
  have hClosed : IsClosed F := by
    have hBase : IsClosed C' := isClosed_schubertPieriStageIncidenceSet_invertible L p a b j O l
    have hPull : IsClosed (compactIncidenceBaseChange C' g') := isClosed_compactIncidenceBaseChange hBase hg'
    exact hPull
  have hRegular : ∀ z : F, z.val.2 = t₀ → ∃ V : OpenPartialHomeomorph F ℂ,
      z ∈ V.source ∧ EqOn V (fun w : F ↦ w.val.2) V.source := by
    intro z hz
    let q : C := ⟨(z.val.1,g z.val.2),z.property⟩
    have hq : q.val.2 = (x,t₀) := Prod.ext rfl hz
    obtain ⟨U,hU,hUeq⟩ := hLocal q hq
    exact exists_openPartialHomeomorph_compactIncidenceBaseChange C g hg z U hU hUeq
  have hFin : Finite (CompactIncidenceFiber F t₀) :=
    finite_compactIncidenceFiber_of_localInverses F hClosed t₀ hRegular
  have hCount := eventually_card_compactIncidenceFiber_eq F hClosed t₀ hFin hRegular
  exact hCount

end QtSelection.LR.Horn
