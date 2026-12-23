import QtSelection.LR.Horn.Spectra.CompactIncidenceLocalConservation
import QtSelection.LR.Horn.Spectra.PolynomialNonvanishing
import Mathlib.Topology.Algebra.Polynomial

/-!
# Finite incidence counts along specializations

A continuous base change preserves closedness and identifies the
fibres with those of the given incidence. A one-parameter polynomial
family is eventually in any principal open that it meets somewhere,
away from the central parameter.
-/

noncomputable section

open Set Filter Topology

namespace QtSelection.LR.Horn

variable {X Y T : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]

/-- Pull back the frame parameter of a closed incidence relation. -/
def compactIncidenceBaseChange (C : Set (X × Y)) (g : T → Y) : Set (X × T) :=
  {p | (p.1, g p.2) ∈ C}

theorem isClosed_compactIncidenceBaseChange {C : Set (X × Y)} (hC : IsClosed C) {g : T → Y}
    (hg : Continuous g) : IsClosed (compactIncidenceBaseChange C g) :=
  hC.preimage (continuous_fst.prodMk (hg.comp continuous_snd))

/-- Affine specialization from a central frame choice to another one,
leaving the specified left-hand frame entries fixed. -/
def fixedFrameAffineCurve {ι κ : Type*} (a : ι → ℂ) (x y : κ → ℂ) : ι ⊕ κ → Polynomial ℂ :=
  Sum.elim (Polynomial.C ∘ a) (fun i ↦ Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i - x i))

@[simp] theorem eval_fixedFrameAffineCurve_left {ι κ : Type*} (a : ι → ℂ) (x y : κ → ℂ) (t : ℂ) (i : ι) :
    (fixedFrameAffineCurve a x y (.inl i)).eval t = a i := Polynomial.eval_C

end QtSelection.LR.Horn
