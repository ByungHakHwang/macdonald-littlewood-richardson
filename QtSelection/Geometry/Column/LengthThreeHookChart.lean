import QtSelection.Geometry.Column.LengthThreeHookOperators
import QtSelection.Geometry.MonomialChart.Representable.CycleForm

/-!
# The actual length-three hook chart

The chart with monomial basis `1,x,y` is the affine space of the six
nonconstant coefficients of the three quadratic multiplication relations.
-/

noncomputable section

namespace QtSelection.Geometry.Column

open MonomialChart.Atlas MonomialChart.Representable
open scoped Matrix

universe u

private def hookCellsFromWords :
    Fin 3 ≃ ↥lengthThreeHookDiagram.cells :=
  Equiv.ofBijective
    (fun i ↦ ⟨(lengthThreeHookWords i).swap, by fin_cases i <;> decide⟩)
    ⟨by
      intro i j h
      have h' := congrArg Subtype.val h
      fin_cases i <;> fin_cases j <;> first | rfl | contradiction,
     by
      rintro ⟨p, hp⟩
      change p ∈ ({(0, 0), (1, 0), (0, 1)} : Finset (ℕ × ℕ)) at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, Subtype.ext rfl⟩
      · exact ⟨2, Subtype.ext rfl⟩
      · exact ⟨1, Subtype.ext rfl⟩⟩

private def hookAtlasCells :
    ULift.{u} (Fin 3) ≃ ↥lengthThreeHookDiagram.cells :=
  ((Fintype.equivFinOfCardEq
    (show Fintype.card ↥lengthThreeHookDiagram.cells = 3 by decide)).trans Equiv.ulift.symm).symm

/-- Reorder the atlas basis by the words `1,x,y`. -/
def lengthThreeHookOrdering : ULift.{u} (Fin 3) ≃ Fin 3 :=
  hookAtlasCells.trans hookCellsFromWords.symm

theorem ferrersWords_lengthThreeHook (i : ULift.{u} (Fin 3)) :
    ferrersWords lengthThreeHookIndex i = lengthThreeHookWords (lengthThreeHookOrdering i) := by
  let c := hookAtlasCells i
  change c.val.swap = lengthThreeHookWords (hookCellsFromWords.symm c)
  have h := congrArg (fun x : ↥lengthThreeHookDiagram.cells ↦ x.val.swap)
    (hookCellsFromWords.apply_symm_apply c)
  change (lengthThreeHookWords (hookCellsFromWords.symm c)).swap.swap = c.val.swap at h
  rw [Prod.swap_swap] at h
  exact h.symm

section Reindex

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {R T : Type*} [CommRing R] [CommRing T]
variable {w : ι → ℕ × ℕ} {v : κ → ℕ × ℕ}

private def reindexHookPoint (P : MatrixPoint R w) (e : ι ≃ κ) (hw : ∀ i, v (e i) = w i) :
    MatrixPoint R v where
  x := Matrix.reindexAlgEquiv R R e P.x
  y := Matrix.reindexAlgEquiv R R e P.y
  vector := P.vector ∘ e.symm
  commute := P.commute.map (Matrix.reindexAlgEquiv R R e)
  word_eq j := by
    let f := Matrix.reindexAlgEquiv R R e
    change (f P.x ^ (v j).1 * f P.y ^ (v j).2) *ᵥ (P.vector ∘ e.symm) = Pi.single j 1
    have hv : v j = w (e.symm j) := by simpa only [Equiv.apply_symm_apply] using hw (e.symm j)
    rw [hv, ← map_pow f, ← map_pow f, ← map_mul f]
    change ((P.x ^ (w (e.symm j)).1 * P.y ^ (w (e.symm j)).2).submatrix e.symm e.symm) *ᵥ
      (P.vector ∘ e.symm) = Pi.single j 1
    rw [Matrix.submatrix_mulVec_equiv]
    have he : (P.vector ∘ e.symm) ∘ e = P.vector := by
      funext i
      exact congrArg P.vector (e.symm_apply_apply i)
    rw [Equiv.symm_symm, he, P.word_eq]
    funext k
    change (Pi.single (e.symm j) (1 : R) : ι → R) (e.symm k) = (Pi.single j (1 : R) : κ → R) k
    by_cases hk : k = j
    · subst k
      simp
    · rw [Pi.single_eq_of_ne (e.symm.injective.ne hk), Pi.single_eq_of_ne hk]

private theorem reindexHookPoint_inverse (P : MatrixPoint R w) (e : ι ≃ κ)
    (hw : ∀ i, v (e i) = w i) (hw' : ∀ j, w (e.symm j) = v j) :
    reindexHookPoint (reindexHookPoint P e hw) e.symm hw' = P := by
  apply MatrixPoint.ext_data
  · ext i j
    change P.x (e.symm (e i)) (e.symm (e j)) = _
    simp
  · ext i j
    change P.y (e.symm (e i)) (e.symm (e j)) = _
    simp
  · funext i
    change P.vector (e.symm (e i)) = _
    simp

private theorem reindexHookPoint_map (P : MatrixPoint R w) (e : ι ≃ κ)
    (hw : ∀ i, v (e i) = w i) (f : R →+* T) :
    reindexHookPoint (P.map f) e hw = (reindexHookPoint P e hw).map f := by
  apply MatrixPoint.ext_data <;> rfl

private def reindexHookPointEquiv (e : ι ≃ κ) (hw : ∀ i, v (e i) = w i) :
    MatrixPoint R w ≃ MatrixPoint R v := by
  have hw' (j : κ) : w (e.symm j) = v j := by simpa only [Equiv.apply_symm_apply] using (hw (e.symm j)).symm
  exact
    { toFun := fun P ↦ reindexHookPoint P e hw
      invFun := fun P ↦ reindexHookPoint P e.symm hw'
      left_inv := fun P ↦ reindexHookPoint_inverse P e hw hw'
      right_inv := fun P ↦ reindexHookPoint_inverse P e.symm hw' hw }

end Reindex

private abbrev hookIndexAt (_ : Type u) : FerrersIndex.{u} 3 := lengthThreeHookIndex

variable (S : Type u) [CommRing S]

local notation "Words" => ferrersWords (hookIndexAt S)
local notation "Chart" => CoordinateRing S (Words)

private def lengthThreeHookChartHomEquiv (R : Type u) [CommRing R] [Algebra S R] :
    (Chart →ₐ[S] R) ≃ (Fin 6 → R) :=
  homEquivMatrixPoint.trans ((reindexHookPointEquiv lengthThreeHookOrdering
    (fun i ↦ (ferrersWords_lengthThreeHook i).symm)).trans lengthThreeHookPointEquiv)

private theorem lengthThreeHookChartHomEquiv_natural {R T : Type u}
    [CommRing R] [CommRing T] [Algebra S R] [Algebra S T] (f : Chart →ₐ[S] R) (g : R →ₐ[S] T) :
    lengthThreeHookChartHomEquiv S T (g.comp f) = g ∘ lengthThreeHookChartHomEquiv S R f := by
  change lengthThreeHookCoefficients (reindexHookPoint (pointOfHom (g.comp f))
    lengthThreeHookOrdering (fun i ↦ (ferrersWords_lengthThreeHook i).symm)) = _
  rw [pointOfHom_comp, reindexHookPoint_map, lengthThreeHookCoefficients_map]
  rfl

/-- The actual length-three hook Hilbert chart is a polynomial algebra in six variables. -/
def lengthThreeHookChartRingEquiv : Chart ≃ₐ[S] MvPolynomial (Fin 6) S := by
  let P := MvPolynomial (Fin 6) S
  let h := lengthThreeHookChartHomEquiv S P
  let f : Chart →ₐ[S] P := h.symm MvPolynomial.X
  let c := lengthThreeHookChartHomEquiv S Chart (AlgHom.id S Chart)
  let g : P →ₐ[S] Chart := MvPolynomial.aeval c
  have hf : h f = MvPolynomial.X := h.apply_symm_apply _
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · have hc := lengthThreeHookChartHomEquiv_natural S (AlgHom.id S Chart) f
    rw [AlgHom.comp_id] at hc
    change h f = f ∘ c at hc
    rw [hf] at hc
    apply MvPolynomial.algHom_ext
    intro i
    change f (g (MvPolynomial.X i)) = MvPolynomial.X i
    rw [show g (MvPolynomial.X i) = c i from MvPolynomial.aeval_X _ _]
    exact (congrFun hc i).symm
  · apply (lengthThreeHookChartHomEquiv S Chart).injective
    rw [lengthThreeHookChartHomEquiv_natural]
    change g ∘ h f = c
    rw [hf]
    funext i
    exact MvPolynomial.aeval_X _ _

/-- The point of the actual hook chart determined by its six multiplication coefficients. -/
def lengthThreeHookChartPoint {R : Type u} [CommRing R] [Algebra S R]
    (a : Fin 6 → R) : Chart →ₐ[S] R :=
  homOfPoint (reindexHookPoint (lengthThreeHookPoint a) lengthThreeHookOrdering.{u}.symm
    (fun i ↦ (ferrersWords_lengthThreeHook (lengthThreeHookOrdering.{u}.symm i)).trans
      (congrArg lengthThreeHookWords (lengthThreeHookOrdering.{u}.apply_symm_apply i))))

/-- Reordering the monomial basis preserves the cycle form of a hook chart point. -/
theorem lengthThreeHookChartPoint_cycleForm {R : Type u} [CommRing R] [Algebra S R]
    (a : Fin 6 → R) :
    (pointOfHom (lengthThreeHookChartPoint S a)).cycleForm =
      CycleForm.form (lengthThreeHookX a) (lengthThreeHookY a) := by
  rw [lengthThreeHookChartPoint, pointOfHom_homOfPoint]
  let e : Fin 3 ≃ ULift.{u} (Fin 3) := lengthThreeHookOrdering.symm
  change (CycleForm.pencil (Matrix.reindex e e (lengthThreeHookX a))
    (Matrix.reindex e e (lengthThreeHookY a))).charpoly = _
  have he : CycleForm.pencil (Matrix.reindex e e (lengthThreeHookX a))
      (Matrix.reindex e e (lengthThreeHookY a)) =
      Matrix.reindex e e (CycleForm.pencil (lengthThreeHookX a) (lengthThreeHookY a)) := by
    ext i j
    rfl
  rw [he, Matrix.charpoly_reindex]
  rfl

/-- The length-three hook Hilbert chart is a domain over an integral domain. -/
theorem lengthThreeHookChart_isDomain [IsDomain S] : IsDomain Chart :=
  (lengthThreeHookChartRingEquiv S).toRingEquiv.toMulEquiv.isDomain

end QtSelection.Geometry.Column
