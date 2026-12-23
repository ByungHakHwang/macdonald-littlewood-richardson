import QtSelection.Geometry.Polygraph.MiddlePrefixFree
import QtSelection.Geometry.Polygraph.MiddlePrefixSpecialPreimage
import QtSelection.Geometry.Polygraph.SpecialArrangementCommonBasis

/-!
# The free earlier prefix from the smaller polygraph common basis
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph

set_option quotPrecheck false
set_option hygiene false
local notation "V" => VerticalRing K ι
local notation "A" => CoordinateRing K ι κ
local notation "G" => CoordinateRing K ι κ₀
local notation "S" => SpecialArrangementRing K ι κ₀ (Finset.univ : Finset ι) ∅
set_option hygiene true

variable (K : Type*) [Field K] (ι κ κ₀ : Type*) [Fintype ι] [Finite κ] [Fintype κ₀]
  [LinearOrder ι] [DecidableEq κ] [Nontrivial ι]

local instance middlePrefixCommonBasisSpecialCommRing : CommRing S := by
  let P := Polynomial G
  let cG : CommRing G := Ideal.Quotient.commRing (relations K ι κ₀)
  let _ : CommRing P := @Polynomial.commRing G cG
  let H : Ideal P := specialArrangementIdeal K ι κ₀ (Finset.univ : Finset ι) ∅
  change CommRing (P ⧸ H)
  exact @Ideal.Quotient.commRing P _ H

/-- For the distinguished cut, the native special preimage is reduced and
free by the common basis of the polygraph with that label deleted. It
supplies the missing quotient in the middle prefix freeness argument. -/
theorem middlePrefix_quotient_free_of_commonGroundBasis {β : Type*}
    (i : ι) (earlier : Finset κ) (t : κ) (ht : t ∉ earlier)
    (rest : Finset κ₀) (e : κ ≃ Unit ⊕ κ₀) (he : e t = .inl ())
    (hRest : earlier.map e.toEmbedding = rest.map Function.Embedding.inr)
    (ground : Module.Basis β V G)
    (hGround : hasSpecialArrangementGroundBasis K ι κ₀ ground Finset.univ ∅)
    (s : Set β)
    (hs : (arrangementIdeal K ι κ₀ 1 {i} rest).restrictScalars V =
      Submodule.span V (ground '' s))
    (hLater : Module.Free V (A ⧸ arrangementIdeal K ι κ 1 {i} (insert t earlier))) :
    Module.Free V (A ⧸ arrangementIdeal K ι κ 1 {i} earlier) := by
  let H := (arrangementIdeal K ι κ₀ 1 {i} rest).map (algebraMap G S)
  have hFree := specialArrangementPreimage_free_of_commonBasis K ι κ₀ ground
    Finset.univ ∅ hGround 1 {i} rest s hs
  let : IsReduced (S ⧸ H) := specialArrangementPreimage_isReduced_of_commonBasis K ι κ₀ ground
    Finset.univ ∅ hGround 1 {i} rest s hs
  have hRadFree : Module.Free V (S ⧸ H.radical) := by
    rw [ideal_radical_eq_of_reducedQuotient H]
    exact hFree
  let eqv := middlePrefixReducedSpecialPreimageAfterRelabelEquiv K ι κ₀ e t he 1 {i} earlier rest hRest
  exact middlePrefix_quotient_free K ι κ i earlier t ht hLater
    (Module.Free.of_equiv' hRadFree eqv.toLinearEquiv.symm)

end QtSelection.Geometry.Polygraph
