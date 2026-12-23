import QtSelection.Geometry.Polygraph.ArrangementCyclicShift
import QtSelection.Geometry.Polygraph.FinalArrangementPrincipal
import QtSelection.Geometry.Polygraph.OriginalTypeRelabel

/-!
# The cyclic transport in the last common-basis induction
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph

open RankTwo (labelPrefix mem_labelPrefix prefixArrangementIdeal)

variable (K : Type*) [CommRing K] [IsDomain K] (n l : ℕ)

private theorem map_labelPrefix_finRotate (r : ℕ) (hr : r ≤ n + 1) :
    (labelPrefix (n + 1) (r - 1)).map (finRotate (n + 1)).toEmbedding =
      (labelPrefix (n + 1) r).erase 0 := by
  ext i
  obtain ⟨j, rfl⟩ := (finRotate (n + 1)).surjective i
  rw [Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.mem_erase,
    mem_labelPrefix_finRotate_iff hr]
  exact and_comm

/-- Dividing by the distinguished horizontal coordinate in the arranged
ideal agrees with the cyclic shift of the preceding prefix ideal. -/
theorem prefixArrangementIdeal_colon_zero (m r k : ℕ) (hr : r ≤ n + 1) :
    (prefixArrangementIdeal K (n + 1) l m r k).colon
        (Ideal.span {originalHorizontalCoordinate K (Fin (n + 1)) (Fin l) 0}) =
      (prefixArrangementIdeal K (n + 1) l m (r - 1) k).map
        (originalRelabelEquiv K (Fin l) (finRotate (n + 1))).toRingHom := by
  rw [arrangementIdeal_colon_originalHorizontalCoordinate,
    map_arrangementIdeal_originalRelabelEquiv, map_labelPrefix_finRotate n r hr]

end QtSelection.Geometry.Polygraph
