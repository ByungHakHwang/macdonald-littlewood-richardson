import QtSelection.Geometry.Column.TanisakiQuotient

/-!
# Label permutations of the Tanisaki quotient and the horizontal-zero fibre

Both defining ideals are stable under permutations of the labels. The canonical
surjection, when the Tanisaki relations hold, intertwines the induced actions.
-/

universe u

noncomputable section

namespace QtSelection.Geometry.Column

open MonomialChart.Atlas MonomialChart.Representable MvPolynomial

variable (K : Type u) [Field K] (μ : YoungDiagram)

local notation "Labels" => OrderedLabel μ.card
local notation "Fiber" => monomialIsospectralFiberRing K μ
local notation "Vert" => MvPolynomial Labels K

theorem tanisakiGenerator_rename (σ : Equiv.Perm Labels) (s : Finset Labels) (r : ℕ) :
    rename σ (tanisakiGenerator K μ s r) =
      tanisakiGenerator K μ (s.map σ.toEmbedding) r := by
  unfold tanisakiGenerator
  rw [← rename_esymm (↥s) K r (s.equivMap σ.toEmbedding), rename_rename, rename_rename]
  congr 1

theorem tanisakiIdeal_mapsTo_rename (σ : Equiv.Perm Labels) :
    Set.MapsTo (rename (R := K) σ) (tanisakiIdeal K μ) (tanisakiIdeal K μ) := by
  change tanisakiIdeal K μ ≤ (tanisakiIdeal K μ).comap (rename (R := K) σ).toRingHom
  apply Ideal.span_le.mpr
  rintro _ ⟨s, r, hrs, hsr, rfl⟩
  change rename σ (tanisakiGenerator K μ s r) ∈ tanisakiIdeal K μ
  rw [tanisakiGenerator_rename]
  apply Ideal.subset_span
  refine ⟨s.map σ.toEmbedding, r, ?_, ?_, rfl⟩
  · simpa only [Finset.card_map] using hrs
  · simpa only [tanisakiThreshold, Finset.card_map] using hsr

/-- Relabelling on the Tanisaki quotient. -/
def tanisakiQuotientRelabel (σ : Equiv.Perm Labels) :
    tanisakiQuotient K μ →ₐ[K] tanisakiQuotient K μ :=
  Ideal.Quotient.liftₐ (tanisakiIdeal K μ)
    ((Ideal.Quotient.mkₐ K (tanisakiIdeal K μ)).comp (rename σ))
    (fun _ hp ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (tanisakiIdeal_mapsTo_rename K μ σ hp))

@[simp]
theorem tanisakiQuotientRelabel_mk (σ : Equiv.Perm Labels) (p : Vert) :
    tanisakiQuotientRelabel K μ σ (Ideal.Quotient.mk (tanisakiIdeal K μ) p) =
      Ideal.Quotient.mk (tanisakiIdeal K μ) (rename σ p) :=
  rfl

/-- Label permutations act on the Tanisaki quotient. -/
def tanisakiQuotientLabelRepresentation :
    Representation K (Equiv.Perm Labels) (tanisakiQuotient K μ) where
  toFun σ := (tanisakiQuotientRelabel K μ σ).toLinearMap
  map_one' := by
    apply LinearMap.ext
    intro q
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    change tanisakiQuotientRelabel K μ 1 (Ideal.Quotient.mk (tanisakiIdeal K μ) p) = _
    rw [tanisakiQuotientRelabel_mk]
    exact congrArg (Ideal.Quotient.mk (tanisakiIdeal K μ)) (rename_id_apply p)
  map_mul' σ τ := by
    apply LinearMap.ext
    intro q
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    change tanisakiQuotientRelabel K μ (σ * τ) (Ideal.Quotient.mk (tanisakiIdeal K μ) p) =
      tanisakiQuotientRelabel K μ σ
        (tanisakiQuotientRelabel K μ τ (Ideal.Quotient.mk (tanisakiIdeal K μ) p))
    simp only [tanisakiQuotientRelabel_mk, rename_rename]
    rfl

private abbrev fiberRelabel (σ : Equiv.Perm Labels) : Fiber →ₐ[K] Fiber :=
  let _ : Algebra (CoordinateRing K (ferrersWords (diagramFerrersIndex μ))) K :=
    monomialChartPointAlgebra K μ
  orderedChartFiberRelabel K (diagramFerrersIndex μ) K σ

private theorem fiberRelabel_coordinate (σ : Equiv.Perm Labels) (i : Labels) (axis : Bool) :
    fiberRelabel K μ σ (monomialIsospectralFiberCoordinate K μ (i, axis)) =
      monomialIsospectralFiberCoordinate K μ (σ i, axis) := by
  let _ : Algebra (CoordinateRing K (ferrersWords (diagramFerrersIndex μ))) K :=
    monomialChartPointAlgebra K μ
  exact orderedChartFiberRelabel_coordinate K (diagramFerrersIndex μ) K σ (i, axis)

private theorem monomialFiberHorizontalIdeal_mapsTo_relabel (σ : Equiv.Perm Labels) :
    Set.MapsTo (fiberRelabel K μ σ) (monomialFiberHorizontalIdeal K μ)
      (monomialFiberHorizontalIdeal K μ) := by
  change monomialFiberHorizontalIdeal K μ ≤
    (monomialFiberHorizontalIdeal K μ).comap (fiberRelabel K μ σ).toRingHom
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change fiberRelabel K μ σ (monomialIsospectralFiberCoordinate K μ (i, false)) ∈
    monomialFiberHorizontalIdeal K μ
  rw [fiberRelabel_coordinate]
  exact Ideal.subset_span ⟨σ i, rfl⟩

/-- Relabelling on the horizontal-zero quotient of the actual monomial fibre. -/
def monomialFiberHorizontalZeroRelabel (σ : Equiv.Perm Labels) :
    monomialFiberHorizontalZero K μ →ₐ[K] monomialFiberHorizontalZero K μ :=
  Ideal.Quotient.liftₐ (monomialFiberHorizontalIdeal K μ)
    ((Ideal.Quotient.mkₐ K (monomialFiberHorizontalIdeal K μ)).comp (fiberRelabel K μ σ))
    (fun _ hp ↦ Ideal.Quotient.eq_zero_iff_mem.mpr
      (monomialFiberHorizontalIdeal_mapsTo_relabel K μ σ hp))

private theorem monomialFiberHorizontalZeroRelabel_mk (σ : Equiv.Perm Labels) (q : Fiber) :
    monomialFiberHorizontalZeroRelabel K μ σ
      (Ideal.Quotient.mk (monomialFiberHorizontalIdeal K μ) q) =
      Ideal.Quotient.mk (monomialFiberHorizontalIdeal K μ) (fiberRelabel K μ σ q) :=
  rfl

theorem monomialFiberHorizontalZeroEval_comp_rename (σ : Equiv.Perm Labels) :
    (monomialFiberHorizontalZeroEval K μ).comp (rename σ) =
      (monomialFiberHorizontalZeroRelabel K μ σ).comp (monomialFiberHorizontalZeroEval K μ) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, rename_X]
  change Ideal.Quotient.mk _ (aeval (fun j ↦ monomialIsospectralFiberCoordinate K μ (j, true))
    (X (σ i))) = monomialFiberHorizontalZeroRelabel K μ σ
      (Ideal.Quotient.mk _ (aeval (fun j ↦ monomialIsospectralFiberCoordinate K μ (j, true)) (X i)))
  rw [aeval_X, aeval_X, monomialFiberHorizontalZeroRelabel_mk, fiberRelabel_coordinate]

/-- Label permutations act on the horizontal-zero quotient of the actual fibre. -/
def monomialFiberHorizontalZeroLabelRepresentation :
    Representation K (Equiv.Perm Labels) (monomialFiberHorizontalZero K μ) where
  toFun σ := (monomialFiberHorizontalZeroRelabel K μ σ).toLinearMap
  map_one' := by
    apply LinearMap.ext
    intro q
    obtain ⟨p, rfl⟩ := monomialFiberHorizontalZeroEval_surjective K μ q
    change monomialFiberHorizontalZeroRelabel K μ 1 (monomialFiberHorizontalZeroEval K μ p) =
      monomialFiberHorizontalZeroEval K μ p
    rw [← AlgHom.comp_apply, ← monomialFiberHorizontalZeroEval_comp_rename, AlgHom.comp_apply]
    exact congrArg (monomialFiberHorizontalZeroEval K μ) (rename_id_apply p)
  map_mul' σ τ := by
    apply LinearMap.ext
    intro q
    obtain ⟨p, rfl⟩ := monomialFiberHorizontalZeroEval_surjective K μ q
    change monomialFiberHorizontalZeroRelabel K μ (σ * τ) (monomialFiberHorizontalZeroEval K μ p) =
      monomialFiberHorizontalZeroRelabel K μ σ
        (monomialFiberHorizontalZeroRelabel K μ τ (monomialFiberHorizontalZeroEval K μ p))
    have h (ν : Equiv.Perm Labels) (v : Vert) :
        monomialFiberHorizontalZeroRelabel K μ ν (monomialFiberHorizontalZeroEval K μ v) =
          monomialFiberHorizontalZeroEval K μ (rename ν v) :=
      (DFunLike.congr_fun (monomialFiberHorizontalZeroEval_comp_rename K μ ν) v).symm
    rw [h, h, h, rename_rename]
    rfl

/-- The quotient surjection intertwines both label actions. -/
theorem tanisakiQuotientToHorizontalZeroFiber_comp_relabel (h : TanisakiRelationsHold K μ)
    (σ : Equiv.Perm Labels) :
    (tanisakiQuotientToHorizontalZeroFiber K μ h).comp (tanisakiQuotientRelabel K μ σ) =
      (monomialFiberHorizontalZeroRelabel K μ σ).comp (tanisakiQuotientToHorizontalZeroFiber K μ h) := by
  apply AlgHom.ext
  intro q
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  simp only [AlgHom.comp_apply, tanisakiQuotientRelabel_mk, tanisakiQuotientToHorizontalZeroFiber_mk]
  exact DFunLike.congr_fun (monomialFiberHorizontalZeroEval_comp_rename K μ σ) p

end QtSelection.Geometry.Column
