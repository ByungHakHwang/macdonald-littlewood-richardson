import QtSelection.Geometry.Column.CurvilinearChart

/-!
# Reading coefficients from the actual curvilinear chart
-/

noncomputable section

namespace QtSelection.Geometry.Column

open MonomialChart MonomialChart.Atlas MonomialChart.Representable

universe u

private def chartHomEquivOfWords {ι S A : Type u} [Fintype ι] [DecidableEq ι]
    [CommRing S] [CommRing A] [Algebra S A] {n : ℕ} (e : ι ≃ Fin n) (hn : 0 < n)
    {w : ι → ℕ × ℕ} (hw : w = curvilinearWords e) :
    (CoordinateRing S w →ₐ[S] A) ≃ CurvilinearCoefficients (n := n) A := by
  subst w
  exact curvilinearChartHomEquiv A e hn S

private theorem chartHomEquivOfWords_left {ι S A : Type u} [Fintype ι] [DecidableEq ι]
    [CommRing S] [CommRing A] [Algebra S A] {n : ℕ} (e : ι ≃ Fin n) (hn : 0 < n)
    {w : ι → ℕ × ℕ} (hw : w = curvilinearWords e) (f : CoordinateRing S w →ₐ[S] A)
    (i : Fin n) :
    (chartHomEquivOfWords e hn hw f).1 i =
      (pointOfHom f).x (e.symm i) (e.symm (curvilinearFirst hn)) := by
  subst w
  exact curvilinearChartHomEquiv_left A e hn S f i

private theorem chartHomEquivOfWords_right {ι S A : Type u} [Fintype ι] [DecidableEq ι]
    [CommRing S] [CommRing A] [Algebra S A] {n : ℕ} (e : ι ≃ Fin n) (hn : 0 < n)
    {w : ι → ℕ × ℕ} (hw : w = curvilinearWords e) (f : CoordinateRing S w →ₐ[S] A)
    (i : Fin n) :
    (chartHomEquivOfWords e hn hw f).2 i =
      -(pointOfHom f).y (e.symm i) (e.symm (curvilinearLast hn)) := by
  subst w
  exact curvilinearChartHomEquiv_right A e hn S f i

variable (S : Type u) [CommRing S] {A : Type u} [CommRing A] [Algebra S A]
variable {n : ℕ} (hn : 0 < n)

private abbrev columnIndexAt (_ : Type u) (n : ℕ) : FerrersIndex.{u} n := curvilinearColumnIndex n
private abbrev columnOrderingAt (_ : Type u) (n : ℕ) : ULift.{u} (Fin n) ≃ Fin n :=
  curvilinearColumnOrdering n

local notation "D" => columnIndexAt S n
local notation "E" => columnOrderingAt S n
local notation "Chart" => CoordinateRing S (ferrersWords D)

/-- A homomorphism from the actual column chart is determined by the two coefficient lists. -/
def curvilinearColumnHomEquiv : (Chart →ₐ[S] A) ≃ CurvilinearCoefficients (n := n) A :=
  chartHomEquivOfWords E hn (ferrersWords_curvilinearColumn n)

theorem curvilinearColumnHomEquiv_left (f : Chart →ₐ[S] A) (i : Fin n) :
    (curvilinearColumnHomEquiv S hn f).1 i =
      (pointOfHom f).x ((E).symm i) ((E).symm (curvilinearFirst hn)) :=
  chartHomEquivOfWords_left E hn _ f i

theorem curvilinearColumnHomEquiv_right (f : Chart →ₐ[S] A) (i : Fin n) :
    (curvilinearColumnHomEquiv S hn f).2 i =
      -(pointOfHom f).y ((E).symm i) ((E).symm (curvilinearLast hn)) :=
  chartHomEquivOfWords_right E hn _ f i

theorem curvilinearColumnHomEquiv_natural {B : Type u} [CommRing B] [Algebra S B]
    (f : Chart →ₐ[S] A) (g : A →ₐ[S] B) :
    curvilinearColumnHomEquiv S hn (g.comp f) =
      (g ∘ (curvilinearColumnHomEquiv S hn f).1, g ∘ (curvilinearColumnHomEquiv S hn f).2) := by
  apply Prod.ext <;> funext i
  · simp only [curvilinearColumnHomEquiv_left, pointOfHom_comp, MatrixPoint.map,
      Matrix.map_apply, Function.comp_apply]
    rfl
  · simp only [curvilinearColumnHomEquiv_right, pointOfHom_comp, MatrixPoint.map,
      Matrix.map_apply, Function.comp_apply, map_neg]
    rfl

end QtSelection.Geometry.Column
