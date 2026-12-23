import QtSelection.LR.Horn.Spectra.SchubertPieriStageFullConservation

/-!
# The central branch sum of a regular Pieri stage

A finite family of disjoint central branch fibres gives the nearby count
of the full pencil. This also allows a hard branch with a different local
regularity model to occur in the same sum.
-/

noncomputable section

open Filter Set Topology
open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p r : ℕ}

private abbrev Frames (n : ℕ) := Fin 3 × Fin n × Fin n → ℂ
private abbrev Gr (n p : ℕ) := GrassmannianSpace (EuclideanSpace ℂ (Fin n)) p

/-- The full pencil conserves the sum of its disjoint regular central
fibres on a neighborhood in the moving frame and scalar base. -/
theorem eventually_card_schubertPieriStageFiber_eq_sum_of_localBranches
    {β : Type*} [Fintype β]
    (L : Fin 3 → Finset (Fin n)) (a b : Fin r → Fin n) (j : Fin r) (O : Finset (Fin n)) (l : ℕ)
    (y : Frames n) (hInv : ∀ i, (parameterFrameMatrix y i).det ≠ 0)
    (B : β → Set (Gr n p)) (hDisjoint : Pairwise fun t s ↦ Disjoint (B t) (B s))
    (hCover : ∀ w : Gr n p, (w,(y,0)) ∈ schubertPieriStageIncidenceSet L p a b j O l ↔ ∃ t, w ∈ B t)
    (hLocal : ∀ z : schubertPieriStageIncidenceSet L p a b j O l, z.val.2 = (y,0) →
      ∃ U : OpenPartialHomeomorph (schubertPieriStageIncidenceSet L p a b j O l) (Frames n × ℂ),
        z ∈ U.source ∧ EqOn U (fun w : schubertPieriStageIncidenceSet L p a b j O l ↦ w.val.2) U.source) :
    (∀ t, Finite (B t)) ∧
      ∀ᶠ z in 𝓝 (y,0),
        Finite (CompactIncidenceFiber (schubertPieriStageIncidenceSet L p a b j O l) z) ∧
        Nat.card (CompactIncidenceFiber (schubertPieriStageIncidenceSet L p a b j O l) z) =
          ∑ t, Nat.card (B t) := by
  classical
  let C := schubertPieriStageIncidenceSet L p a b j O l
  let Z := CompactIncidenceFiber C (y,0)
  have hNear : ∀ᶠ z in 𝓝 (y,0), Finite (CompactIncidenceFiber C z) ∧
      Nat.card (CompactIncidenceFiber C z) = Nat.card Z :=
    eventually_card_schubertPieriStageFiber_eq_of_localInverses_full L a b j O l (y,0) hInv hLocal
  let _ : Finite Z := hNear.self_of_nhds.1
  let emb (t : β) (w : B t) : Z := ⟨w.val,(hCover _).mpr ⟨t,w.property⟩⟩
  let hFin (t : β) : Finite (B t) := Finite.of_injective (emb t) fun _ _ h ↦
    Subtype.ext (congrArg (fun z : Z ↦ z.val) h)
  let _ : ∀ t, Finite (B t) := hFin
  let f (z : Σ t, B t) : Z := emb z.1 z.2
  have hInj : Function.Injective f := by
    rintro ⟨t,u⟩ ⟨s,v⟩ hz
    have hEq : u.val = v.val := congrArg Subtype.val hz
    have hIdx : t = s := by
      by_contra hNe
      exact Set.disjoint_left.mp (hDisjoint hNe) u.property (hEq.symm ▸ v.property)
    subst s
    exact congrArg (Sigma.mk t) (Subtype.ext hEq)
  have hSurj : Function.Surjective f := by
    intro w
    obtain ⟨t,ht⟩ := (hCover _).mp w.property
    exact ⟨⟨t,⟨w.val,ht⟩⟩,rfl⟩
  have hSum : Nat.card Z = ∑ t, Nat.card (B t) :=
    (Nat.card_congr (Equiv.ofBijective f ⟨hInj,hSurj⟩).symm).trans Nat.card_sigma
  exact ⟨hFin,hNear.mono (fun _ hz ↦ ⟨hz.1,hz.2.trans hSum⟩)⟩

end QtSelection.LR.Horn
