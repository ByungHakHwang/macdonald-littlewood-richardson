import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartSmoothReduction
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.MatrixLifts
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ParabolicTests
import QtSelection.Geometry.MonomialChart.Representable.Reindex

/-!
# Smoothness of consecutive nested Hilbert schemes of the plane

On a compatible chart pair, the larger multiplication operators preserve
the kernel line of the map to the smaller coordinate algebra. The adapted
commutator lifting theorem gives the square-zero lifting property on each
chart. The compatible chart pairs cover the nested incidence.
-/

noncomputable section

open AlgebraicGeometry
open scoped Matrix

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable NestedCommutator

universe u

section MatrixLift

variable {R T ι : Type*} [CommRing R] [CommRing T] [Fintype ι] [DecidableEq ι]

private theorem exists_nestedMatrixPoint_lift
    (f : R →+* T) (hf : Function.Surjective f)
    (hSq : ∀ a b : R, f a = 0 → f b = 0 → a * b = 0)
    (hUnit : ∀ b : ℕ, IsUnit (b + 1 : R))
    {e : Option ι → ℕ × ℕ} (P : MatrixPoint T e) (Q : MatrixPoint T (e ∘ some))
    (h : P.toOperators.ideal ≤ Q.toOperators.ideal) :
    ∃ (P' : MatrixPoint R e) (Q' : MatrixPoint R (e ∘ some)),
      P'.map f = P ∧ Q'.map f = Q ∧ P'.toOperators.ideal ≤ Q'.toOperators.ideal := by
  apply exists_nestedMatrixPoint_lift_of_parabolic_lifts f hf hSq _ P Q h
  intro X Y v hXY hs hn
  obtain ⟨A, hA⟩ := linePreservingMap_surjective f hf X
  obtain ⟨B, hB⟩ := linePreservingMap_surjective f hf Y
  choose w hw using fun i ↦ hf (v i)
  have hv : f ∘ w = v := funext hw
  have hComm : Commute (linePreservingMap f A).val (linePreservingMap f B).val := by
    rwa [hA, hB]
  obtain ⟨L, M, hL, hM, hComm'⟩ :=
    exists_commuting_linePreserving_lifts_adapted f hf hSq hUnit A B hComm w e
      (by rw [hA, hB, hv]; exact hs) (by rw [hA, hB, hv]; exact hn)
  exact ⟨L, M, congrArg Subtype.val (hL.trans hA), congrArg Subtype.val (hM.trans hB), hComm'⟩

end MatrixLift

variable (S : Type u) [CommRing S] [Algebra ℚ S]

/-- Every compatible chart pair of consecutive positive lengths is formally
smooth over a rational coefficient algebra. -/
theorem nestedChart_formallySmooth_of_compatible
    {n : ℕ} (hn : 0 < n) (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} (n + 1))
    (hDE : D.down.val.cells ⊆ E.down.val.cells) :
    Algebra.FormallySmooth S (nestedChartRing S D E) := by
  apply nestedChart_formallySmooth_of_matrixPoint_lifts S D E hn (Nat.succ_pos n)
  intro R _ _ I hI P Q hPQ
  let f := Ideal.Quotient.mk I
  have hSq (a b : R) (ha : f a = 0) (hb : f b = 0) : a * b = 0 := by
    have h : a * b ∈ I ^ 2 := by
      rw [pow_two]
      exact Ideal.mul_mem_mul (Ideal.Quotient.eq_zero_iff_mem.mp ha)
        (Ideal.Quotient.eq_zero_iff_mem.mp hb)
    rwa [hI, Ideal.mem_bot] at h
  have hUnit (b : ℕ) : IsUnit (b + 1 : R) := by
    let c := (algebraMap S R).comp (algebraMap ℚ S)
    have h : IsUnit (b + 1 : ℚ) := isUnit_iff_ne_zero.mpr (by positivity)
    simpa only [map_add, map_natCast, map_one] using h.map c
  obtain ⟨e, hSome, _⟩ := exists_ferrersWords_optionEquiv D E hDE
  let w := ferrersWords E ∘ e
  have hBig (j : ULift.{u} (Fin (n + 1))) : w (e.symm j) = ferrersWords E j := by
    exact congrArg (ferrersWords E) (e.apply_symm_apply j)
  have hSmall (j : ULift.{u} (Fin n)) : (w ∘ some) (Equiv.refl _ j) = ferrersWords D j :=
    hSome j
  let Q₀ : MatrixPoint (R ⧸ I) w := Q.reindex e.symm hBig
  let P₀ : MatrixPoint (R ⧸ I) (w ∘ some) := P.reindex (Equiv.refl _) hSmall
  have h₀ : Q₀.toOperators.ideal ≤ P₀.toOperators.ideal := by
    simpa only [Q₀, P₀, MatrixPoint.reindex_ideal] using hPQ
  obtain ⟨L, M, hL, hM, hLM⟩ :=
    exists_nestedMatrixPoint_lift f Ideal.Quotient.mk_surjective hSq hUnit Q₀ P₀ h₀
  have hBig' (j : Option (ULift.{u} (Fin n))) : ferrersWords E (e j) = w j := rfl
  have hSmall' (j : ULift.{u} (Fin n)) :
      ferrersWords D ((Equiv.refl _) j) = (w ∘ some) j := (hSome j).symm
  let L' : MatrixPoint R (ferrersWords E) := L.reindex e hBig'
  let M' : MatrixPoint R (ferrersWords D) := M.reindex (Equiv.refl _) hSmall'
  refine ⟨M', L', ?_, ?_, ?_⟩
  · exact (MatrixPoint.map_reindex M (Equiv.refl _) hSmall' f).trans
      ((congrArg (fun p ↦ p.reindex (Equiv.refl _) hSmall') hM).trans
        (P.reindex_inverse (Equiv.refl _) hSmall hSmall'))
  · exact (MatrixPoint.map_reindex L e hBig' f).trans
      ((congrArg (fun p ↦ p.reindex e hBig') hL).trans
        (Q.reindex_inverse e.symm hBig hBig'))
  · have hLI : L'.toOperators.ideal = L.toOperators.ideal := MatrixPoint.reindex_ideal L e hBig'
    have hMI : M'.toOperators.ideal = M.toOperators.ideal := MatrixPoint.reindex_ideal M (Equiv.refl _) hSmall'
    exact hLI.le.trans (hLM.trans hMI.symm.le)

/-- The actual consecutive nested Hilbert scheme of the plane is smooth
over a rational coefficient algebra. -/
instance nestedHilbertToBase_smooth (n : ℕ) :
    Smooth (nestedHilbertToBase S n (n + 1)) :=
  nestedHilbertToBase_smooth_of_compatibleCharts S n
    (fun hn D E hDE ↦ nestedChart_formallySmooth_of_compatible S hn D E hDE)

end QtSelection.Geometry.MonomialChart.Atlas
