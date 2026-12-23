module

public import QtSelection.Hook
public import QtSelection.Macdonald.Norm.Principal
public import PartitionDivision.Division.Main

/-!
# Principal evaluation in cell form

Apply the verified principal evaluation of the generic eigenbasis and
rewrite its row-pair product as the cell product.
-/

@[expose] public section

namespace QtSelection.Macdonald

open MvPolynomial PartitionDivision.Macdonald Nat.PartitionVector.Macdonald

/-- Cell form of the principal evaluation of the generic Macdonald basis. -/
theorem eval_pieriGrid_zero_macdonaldP_eq_product_hook_rows {N : ℕ}
    (lam : Nat.PartitionVector N) :
    eval (_root_.Macdonald.pieriGrid 0) (macdonaldP lam) =
      tParameter ^ nStatistic lam *
        ∏ i : Fin N, (specializationPochhammer qParameter tParameter (N - i.val) (lam i) /
          ∏ j ∈ Finset.range (lam i), hookLower (hook (youngDiagram lam) (i.val, j))) := by
  have hnonzero (a b : ℕ) (hb : 0 < b) :
      specializationBinomial qParameter tParameter a b ≠ 0 := by
    simpa only [hookLower_eq, Prod.fst, Prod.snd, Nat.sub_add_cancel (Nat.succ_le_of_lt hb),
      specializationBinomial] using hookLower_ne_zero (a, b - 1)
  rw [_root_.Macdonald.eval_pieriGrid_zero_macdonaldP _root_.Macdonald.macdonaldJointEigen
    (PartitionDivision.macdonaldBaseEvalNeZero N) lam]
  change principalSpecialization qParameter tParameter lam = _
  rw [principalSpecialization_eq_product_hook_rows _ _ _ hnonzero]
  simp only [specializationBinomial, hookLower_eq, hook]

end QtSelection.Macdonald
