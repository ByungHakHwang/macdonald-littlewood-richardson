import QtSelection.Geometry.Column.TanisakiCorner

/-!
# The distinguished-variable filtration of the Tanisaki quotient

The successive quotients of the power filtration are spanned by polynomials
in the other variables. The corner relation makes the corresponding
smaller-shape Tanisaki quotient surject onto each successive quotient.
-/

universe u

noncomputable section

namespace QtSelection.Geometry.Column

open MonomialChart.Atlas MvPolynomial

variable (K : Type u) [Field K] (μ : YoungDiagram)

local notation "Labels" => OrderedLabel μ.card
local notation "Q" => tanisakiQuotient K μ

/-- The principal ideal of the `j`th power of a distinguished variable. -/
def tanisakiPowerIdeal (i : Labels) (j : ℕ) : Ideal Q :=
  Ideal.span {tanisakiCoordinate K μ i ^ j}

abbrev tanisakiPowerSubmodule (i : Labels) (j : ℕ) : Submodule K Q :=
  (tanisakiPowerIdeal K μ i j).restrictScalars K

local notation "P" => tanisakiPowerSubmodule K μ

/-- The submodule of the `j`th power ideal given by the next power ideal. -/
def tanisakiPowerFiltrationNext (i : Labels) (j : ℕ) : Submodule K (P i j) :=
  (P i (j + 1)).comap (P i j).subtype

/-- The `j`th successive quotient of the distinguished variable's power filtration. -/
abbrev tanisakiPowerFiltrationPiece (i : Labels) (j : ℕ) :=
  (P i j) ⧸ tanisakiPowerFiltrationNext K μ i j

private def tanisakiPowerFiltrationPolynomialMap (ν : YoungDiagram)
    (e : OrderedLabel.{u} ν.card ↪ Labels) (i : Labels) (j : ℕ) :
    MvPolynomial (OrderedLabel.{u} ν.card) K →ₗ[K] tanisakiPowerFiltrationPiece K μ i j :=
  (tanisakiPowerFiltrationNext K μ i j).mkQ.comp
    (((LinearMap.mul K Q (tanisakiCoordinate K μ i ^ j)).comp
      (((Ideal.Quotient.mkₐ K (tanisakiIdeal K μ)).comp (rename e)).toLinearMap)).codRestrict _
      (fun p ↦ Ideal.mem_span_singleton.mpr ⟨Ideal.Quotient.mk (tanisakiIdeal K μ) (rename e p), rfl⟩))

private theorem tanisakiPowerFiltrationPolynomialMap_surjective (ν : YoungDiagram)
    (e : OrderedLabel.{u} ν.card ↪ Labels) (i : Labels)
    (he : Set.range e = {i}ᶜ) (j : ℕ) :
    Function.Surjective (tanisakiPowerFiltrationPolynomialMap K μ ν e i j) := by
  classical
  let v := tanisakiCoordinate K μ i
  let q := Ideal.Quotient.mkₐ K (tanisakiIdeal K μ)
  let q₁ := Ideal.Quotient.mkₐ K (tanisakiPowerIdeal K μ i 1)
  let g := q₁.comp q
  have hg : (g.comp (rename e)).comp (killCompl e.injective) = g := by
    apply MvPolynomial.algHom_ext
    intro a
    by_cases ha : a = i
    · subst a
      have hi : i ∉ Set.range e := by rw [he]; simp
      simp only [AlgHom.comp_apply, killCompl, aeval_X, dite_eq_right hi, map_zero]
      symm
      change Ideal.Quotient.mk (tanisakiPowerIdeal K μ i 1) v = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (by
        rw [tanisakiPowerIdeal, pow_one]
        exact Ideal.mem_span_singleton_self v)
    · have ha' : a ∈ Set.range e := by rw [he]; exact ha
      obtain ⟨b, rfl⟩ := ha'
      have hX : (X (e b) : MvPolynomial Labels K) = rename e (X b) := (rename_X e b).symm
      change (g.comp (rename e)) (killCompl e.injective (X (e b))) = g (X (e b))
      rw [hX, killCompl_rename_app, AlgHom.comp_apply]
  intro a
  obtain ⟨b, rfl⟩ := (tanisakiPowerFiltrationNext K μ i j).mkQ_surjective a
  have hb : (b : Q) ∈ tanisakiPowerIdeal K μ i j := b.property
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hb
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective K (tanisakiIdeal K μ) c
  let p₀ := killCompl e.injective p
  have hp : q (rename e p₀) - q p ∈ tanisakiPowerIdeal K μ i 1 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q₁ (q (rename e p₀) - q p) = 0
    rw [map_sub, sub_eq_zero]
    exact DFunLike.congr_fun hg p
  have hdiff : v ^ j * (q (rename e p₀) - q p) ∈ tanisakiPowerIdeal K μ i (j + 1) := by
    rw [tanisakiPowerIdeal, pow_one, Ideal.mem_span_singleton] at hp
    obtain ⟨d, hd⟩ := hp
    change q (rename e p₀) - q p = v * d at hd
    rw [hd, ← mul_assoc, ← pow_succ, tanisakiPowerIdeal, Ideal.mem_span_singleton]
    exact ⟨d, rfl⟩
  refine ⟨p₀, (Submodule.Quotient.eq _).mpr ?_⟩
  change v ^ j * q (rename e p₀) - (b : Q) ∈ tanisakiPowerIdeal K μ i (j + 1)
  change (b : Q) = v ^ j * q p at hc
  rw [hc, ← mul_sub]
  exact hdiff

/-- From the smaller Tanisaki quotient to a successive quotient of the
larger distinguished-variable filtration. -/
def tanisakiCornerToPowerFiltrationPiece {c : ℕ × ℕ} (hc : μ.IsCorner c)
    (j : ℕ) (hrow : μ.rowLen j = c.2 + 1) (i : Labels)
    (e : OrderedLabel.{u} (μ.erase c).card ↪ Labels) (hi : i ∉ Set.range e) :
    tanisakiQuotient K (μ.erase c) →ₗ[K] tanisakiPowerFiltrationPiece K μ i j :=
  ((tanisakiIdeal K (μ.erase c)).restrictScalars K).liftQ
      (tanisakiPowerFiltrationPolynomialMap K μ (μ.erase c) e i j) (by
        intro p hp
        apply LinearMap.mem_ker.mpr
        apply (Submodule.Quotient.mk_eq_zero _).mpr
        exact tanisakiCorner_ideal_pow_mem K μ hc j hrow i e hi hp) |>.comp
    (Submodule.Quotient.restrictScalarsEquiv K (tanisakiIdeal K (μ.erase c))).symm.toLinearMap

theorem tanisakiCornerToPowerFiltrationPiece_surjective {c : ℕ × ℕ} (hc : μ.IsCorner c)
    (j : ℕ) (hrow : μ.rowLen j = c.2 + 1) (i : Labels)
    (e : OrderedLabel.{u} (μ.erase c).card ↪ Labels)
    (hi : i ∉ Set.range e) (he : Set.range e = {i}ᶜ) :
    Function.Surjective (tanisakiCornerToPowerFiltrationPiece K μ hc j hrow i e hi) := by
  intro a
  obtain ⟨p, hp⟩ := tanisakiPowerFiltrationPolynomialMap_surjective K μ (μ.erase c) e i he j a
  exact ⟨Ideal.Quotient.mk (tanisakiIdeal K (μ.erase c)) p, hp⟩

end QtSelection.Geometry.Column
