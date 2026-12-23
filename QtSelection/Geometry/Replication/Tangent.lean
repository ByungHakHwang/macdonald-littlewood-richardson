import QtSelection.Geometry.Replication.Quotient
import QtSelection.Geometry.MonomialTangent.Presentation

/-!
# Horizontal replication of monomial tangent maps

The two diagrams have the same generator rows. In their adjacent
relations the horizontal differences are multiplied by the stretching
factor, so a compatible family of row images on the stretched diagram
is a compatible original family for each column residue.
-/

noncomputable section

namespace QtSelection.Geometry.Replication

open MvPolynomial MonomialTangent

variable (k : Type*) [CommRing k] (μ : YoungDiagram) {N : ℕ} (hN : 0 < N)

local notation "μₙ" => stretch N μ
local notation "A" => Plane k
local notation "I" => diagramIdeal k μ
local notation "Iₙ" => diagramIdeal k μₙ
local notation "Q" => A ⧸ I
local notation "Qₙ" => A ⧸ Iₙ
local notation "T" => I →ₗ[A] Q
local notation "Tₙ" => Iₙ →ₗ[A] Qₙ
local notation "x" => (X (0 : Fin 2) : A)
local notation "y" => (X (1 : Fin 2) : A)

include hN in
theorem stretch_height : (μₙ).colLen 0 = μ.colLen 0 := by
  simpa using (colLen_stretch_block (n := N) (j := 0) (e := 0) μ hN)

/-- The original and stretched diagrams have the same adjacent row indices. -/
def stretchAdjacentRow : Fin (μ.colLen 0) ≃ Fin ((μₙ).colLen 0) :=
  finCongr (stretch_height μ hN).symm

/-- The original and stretched diagrams have the same generator row indices. -/
def stretchGeneratorRow : GeneratorRow μ ≃ GeneratorRow μₙ :=
  finCongr (congrArg (· + 1) (stretch_height μ hN).symm)

@[simp] theorem stretchAdjacentRow_val (i : Fin (μ.colLen 0)) :
    (stretchAdjacentRow μ hN i).val = i.val := rfl

@[simp] theorem stretchGeneratorRow_val (i : GeneratorRow μ) :
    (stretchGeneratorRow μ hN i).val = i.val := rfl

@[simp] theorem stretchGeneratorRow_castSucc (i : Fin (μ.colLen 0)) :
    stretchGeneratorRow μ hN i.castSucc = (stretchAdjacentRow μ hN i).castSucc := by
  apply Fin.ext
  rfl

@[simp] theorem stretchGeneratorRow_succ (i : Fin (μ.colLen 0)) :
    stretchGeneratorRow μ hN i.succ = (stretchAdjacentRow μ hN i).succ := by
  apply Fin.ext
  rfl

/-- Apply quotient residue equivalence independently at every row. -/
def residueRowEquiv : (Fin N → GeneratorRow μ → Q) ≃ₗ[k] (GeneratorRow μₙ → Qₙ) :=
  (LinearEquiv.curry k Q (Fin N) (GeneratorRow μ)).symm ≪≫ₗ
    LinearEquiv.funCongrLeft k Q (Equiv.prodComm _ _) ≪≫ₗ
    LinearEquiv.curry k Q (GeneratorRow μ) (Fin N) ≪≫ₗ
    LinearEquiv.piCongrRight (fun _ => quotientResidueEquiv k μ hN) ≪≫ₗ
    LinearEquiv.funCongrLeft k Qₙ (stretchGeneratorRow μ hN).symm

@[simp] theorem residueRowEquiv_at (f : Fin N → GeneratorRow μ → Q) (i : GeneratorRow μ) :
    residueRowEquiv k μ hN f (stretchGeneratorRow μ hN i) =
      quotientResidueEquiv k μ hN (fun e => f e i) :=
  rfl

@[simp] theorem residueRowEquiv_symm_at (g : GeneratorRow μₙ → Qₙ)
    (e : Fin N) (i : GeneratorRow μ) :
    (residueRowEquiv k μ hN).symm g e i =
      (quotientResidueEquiv k μ hN).symm (g (stretchGeneratorRow μ hN i)) e :=
  rfl

private theorem adjacent_residueRowEquiv_iff (f : Fin N → GeneratorRow μ → Q)
    (i : Fin (μ.colLen 0)) :
    y • residueRowEquiv k μ hN f (stretchAdjacentRow μ hN i).castSucc =
        x ^ ((μₙ).rowLen (stretchAdjacentRow μ hN i).castSucc -
          (μₙ).rowLen (stretchAdjacentRow μ hN i).succ) •
            residueRowEquiv k μ hN f (stretchAdjacentRow μ hN i).succ ↔
      ∀ e, y • f e i.castSucc = x ^ (μ.rowLen i.castSucc - μ.rowLen i.succ) • f e i.succ := by
  rw [← stretchGeneratorRow_castSucc, ← stretchGeneratorRow_succ,
    residueRowEquiv_at, residueRowEquiv_at]
  have hg :
      horizontalMap k N (x ^ (μ.rowLen i.castSucc - μ.rowLen i.succ)) =
        x ^ ((μₙ).rowLen (stretchGeneratorRow μ hN i.castSucc) -
          (μₙ).rowLen (stretchGeneratorRow μ hN i.succ)) := by
    rw [map_pow, horizontalMap_X_zero, ← pow_mul]
    simp [Nat.mul_sub_left_distrib]
  rw [← horizontalMap_X_one k N, ← hg, ← quotientResidueEquiv_smul,
    ← quotientResidueEquiv_smul, (quotientResidueEquiv k μ hN).injective.eq_iff]
  simp only [horizontalMap_X_one, funext_iff, Pi.smul_apply]

/-- Adjacent row relations on the stretched quotient are exactly the adjacent
row relations on every residue of the original quotient. -/
theorem compatibleRows_residueRowEquiv (f : Fin N → GeneratorRow μ → Q) :
    CompatibleRows k μₙ (residueRowEquiv k μ hN f) ↔ ∀ e, CompatibleRows k μ (f e) := by
  constructor
  · intro h e i
    exact (adjacent_residueRowEquiv_iff k μ hN f i).mp (h (stretchAdjacentRow μ hN i)) e
  · intro h i
    obtain ⟨i, rfl⟩ := (stretchAdjacentRow μ hN).surjective i
    exact (adjacent_residueRowEquiv_iff k μ hN f i).mpr (fun e => h e i)

variable [IsDomain k]

private def tangentResidueForward (f : Fin N → T) : Tₙ :=
  extendRows k μₙ (residueRowEquiv k μ hN (fun e i => f e (rowGenerator k μ i)))
    ((compatibleRows_residueRowEquiv k μ hN _).mpr (fun e => rowValues_compatible k μ (f e)))

private def tangentResidueBackward (g : Tₙ) (e : Fin N) : T :=
  extendRows k μ ((residueRowEquiv k μ hN).symm (fun i => g (rowGenerator k μₙ i)) e)
    (by
      apply (compatibleRows_residueRowEquiv k μ hN _).mp _ e
      rw [LinearEquiv.apply_symm_apply]
      exact rowValues_compatible k μₙ g)

@[simp] private theorem tangentResidueForward_rowGenerator (f : Fin N → T)
    (i : GeneratorRow μ) :
    tangentResidueForward k μ hN f (rowGenerator k μₙ (stretchGeneratorRow μ hN i)) =
      quotientResidueEquiv k μ hN (fun e => f e (rowGenerator k μ i)) := by
  rw [tangentResidueForward, extendRows_rowGenerator, residueRowEquiv_at]

@[simp] private theorem tangentResidueBackward_rowGenerator (g : Tₙ) (e : Fin N)
    (i : GeneratorRow μ) :
    tangentResidueBackward k μ hN g e (rowGenerator k μ i) =
      (quotientResidueEquiv k μ hN).symm
        (g (rowGenerator k μₙ (stretchGeneratorRow μ hN i))) e := by
  rw [tangentResidueBackward, extendRows_rowGenerator, residueRowEquiv_symm_at]

/-- The ambient monomial tangent space after horizontal stretching decomposes
into one original monomial tangent space for each remainder class. -/
def tangentResidueEquiv : (Fin N → T) ≃ₗ[k] Tₙ where
  toFun := tangentResidueForward k μ hN
  invFun := tangentResidueBackward k μ hN
  left_inv f := by
    funext e
    apply hom_ext_rows k μ
    intro i
    simp only [tangentResidueBackward_rowGenerator, tangentResidueForward_rowGenerator,
      LinearEquiv.symm_apply_apply]
  right_inv g := by
    apply hom_ext_rows k μₙ
    intro i
    obtain ⟨i, rfl⟩ := (stretchGeneratorRow μ hN).surjective i
    simp only [tangentResidueForward_rowGenerator, tangentResidueBackward_rowGenerator,
      LinearEquiv.apply_symm_apply]
  map_add' f g := by
    apply hom_ext_rows k μₙ
    intro i
    obtain ⟨i, rfl⟩ := (stretchGeneratorRow μ hN).surjective i
    simp only [tangentResidueForward_rowGenerator, Pi.add_apply, LinearMap.add_apply]
    exact (quotientResidueEquiv k μ hN).map_add _ _
  map_smul' c f := by
    apply hom_ext_rows k μₙ
    intro i
    obtain ⟨i, rfl⟩ := (stretchGeneratorRow μ hN).surjective i
    simp only [tangentResidueForward_rowGenerator, Pi.smul_apply, LinearMap.smul_apply]
    exact (quotientResidueEquiv k μ hN).map_smul _ _

/-- The tangent residue equivalence intertwines evaluation on each generator row. -/
@[simp] theorem tangentResidueEquiv_rowGenerator (f : Fin N → T) (i : GeneratorRow μ) :
    tangentResidueEquiv k μ hN f (rowGenerator k μₙ (stretchGeneratorRow μ hN i)) =
      quotientResidueEquiv k μ hN (fun e => f e (rowGenerator k μ i)) :=
  tangentResidueForward_rowGenerator k μ hN f i

@[simp] theorem tangentResidueEquiv_symm_rowGenerator (g : Tₙ) (e : Fin N)
    (i : GeneratorRow μ) :
    (tangentResidueEquiv k μ hN).symm g e (rowGenerator k μ i) =
      (quotientResidueEquiv k μ hN).symm
        (g (rowGenerator k μₙ (stretchGeneratorRow μ hN i))) e :=
  tangentResidueBackward_rowGenerator k μ hN g e i

end QtSelection.Geometry.Replication
