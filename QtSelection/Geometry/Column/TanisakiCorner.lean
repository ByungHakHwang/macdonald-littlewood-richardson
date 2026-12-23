import QtSelection.Geometry.Column.TanisakiBranching

/-!
# The Garsia–Procesi relation after deleting a box

Multiplication by the distinguished variable to the power of its row index
sends relations of the smaller shape to the next power ideal in the larger
Tanisaki quotient. Rows of equal length use the same corner deletion.
-/

universe u

noncomputable section

namespace QtSelection.Geometry.Column

open MonomialChart.Atlas MvPolynomial

variable (K : Type u) [Field K] (μ : YoungDiagram)

local notation "Labels" => OrderedLabel μ.card
local notation "Q" => tanisakiQuotient K μ

private theorem sum_colLen_erase_corner {c : ℕ × ℕ} (hc : μ.IsCorner c) (a : ℕ) :
    (∑ j ∈ Finset.range a, μ.colLen j) =
      (∑ j ∈ Finset.range a, (μ.erase c).colLen j) + if c.2 < a then 1 else 0 := by
  have hcol (j : ℕ) :
      μ.colLen j = (μ.erase c).colLen j + if c.2 = j then 1 else 0 := by
    rw [hc.colLen_erase]
    split
    · rename_i he
      subst j
      rw [hc.colLen_eq_fst_add_one]
      omega
    · simp
  calc
    _ = ∑ j ∈ Finset.range a, ((μ.erase c).colLen j + if c.2 = j then 1 else 0) :=
      Finset.sum_congr rfl (fun j _ ↦ hcol j)
    _ = _ := by rw [Finset.sum_add_distrib]; simp

private theorem rename_tanisakiGenerator_map (ν : YoungDiagram)
    (e : OrderedLabel.{u} ν.card ↪ Labels) (s : Finset (OrderedLabel.{u} ν.card)) (r : ℕ) :
    rename e (tanisakiGenerator K ν s r) = tanisakiGenerator K μ (s.map e) r := by
  unfold tanisakiGenerator
  rw [← rename_esymm (↥s) K r (s.equivMap e), rename_rename, rename_rename]
  congr 1

/-- The generator for the smaller diagram vanishes in the associated
successive quotient of the distinguished variable's power filtration. -/
theorem tanisakiCorner_generator_pow_mem
    {c : ℕ × ℕ} (hc : μ.IsCorner c) (j : ℕ) (hrow : μ.rowLen j = c.2 + 1)
    (i : Labels) (e : OrderedLabel.{u} (μ.erase c).card ↪ Labels)
    (s : Finset (OrderedLabel.{u} (μ.erase c).card)) (hi : i ∉ s.map e)
    {r : ℕ} (hr : tanisakiThreshold (μ.erase c) s < r) :
    tanisakiCoordinate K μ i ^ j *
        Ideal.Quotient.mk (tanisakiIdeal K μ) (rename e (tanisakiGenerator K (μ.erase c) s r)) ∈
      Ideal.span ({tanisakiCoordinate K μ i ^ (j + 1)} : Set Q) := by
  classical
  rw [rename_tanisakiGenerator_map, tanisakiQuotient_mk_generator]
  let t := s.map e
  let z := tanisakiCoordinate K μ
  let a := (μ.erase c).card - s.card
  have hcard : (μ.erase c).card + 1 = μ.card := hc.card_erase
  have hs : s.card ≤ (μ.erase c).card := by
    simpa only [Fintype.card_ulift, Fintype.card_fin] using Finset.card_le_univ s
  have htcard : μ.card - t.card = a + 1 := by
    simp only [t, a, Finset.card_map]
    omega
  have hinscard : μ.card - (insert i t).card = a := by
    rw [Finset.card_insert_of_notMem hi]
    simp only [a, Finset.card_map]
    omega
  have hrpos : 0 < r := Nat.zero_lt_of_lt hr
  by_cases hbig : tanisakiThreshold μ (insert i t) < r
  · have hrec := pow_mul_esymm_of_insert_vanishing z (i := i) (s := t) hi (r - 1) 1
      (fun k hk hkle ↦ by
        have heq : r - 1 + k = r := by omega
        rw [heq]
        exact tanisakiCoordinate_esymm_eq_zero K μ (insert i t) hbig)
    have heq : r - 1 + 1 = r := by omega
    rw [pow_one, heq] at hrec
    apply Ideal.mem_span_singleton.mpr
    refine ⟨-(t.val.map z).esymm (r - 1), ?_⟩
    change z i ^ j * (t.val.map z).esymm r =
      z i ^ (j + 1) * -(t.val.map z).esymm (r - 1)
    rw [← hrec, pow_succ]
    ring
  · have hdelta := sum_colLen_erase_corner μ hc a
    have hb₀ := tanisakiThreshold_eq_prefix (μ.erase c) s
    have hb₁ := tanisakiThreshold_eq_prefix μ (insert i t)
    rw [hinscard] at hb₁
    have hb₂ := tanisakiThreshold_eq_prefix μ t
    rw [htcard, Finset.sum_range_succ] at hb₂
    change tanisakiThreshold (μ.erase c) s =
      (∑ k ∈ Finset.range a, (μ.erase c).colLen k) - a at hb₀
    have hlt : c.2 < a := by
      by_contra h
      rw [ite_eq_right h, add_zero] at hdelta
      rw [hb₁, hdelta, ← hb₀] at hbig
      exact hbig hr
    rw [ite_eq_left hlt] at hdelta
    have hborder : r = tanisakiThreshold μ (insert i t) := by
      omega
    have hraise : tanisakiThreshold μ t < r + μ.colLen a := by
      omega
    have hlen : μ.colLen a ≤ j := by
      by_contra h
      have hmem : (j, a) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_not_ge h)
      have hl := YoungDiagram.mem_iff_lt_rowLen.mp hmem
      omega
    have hrec := pow_mul_esymm_of_insert_vanishing z (i := i) (s := t) hi r (μ.colLen a)
      (fun k hk _ ↦ tanisakiCoordinate_esymm_eq_zero K μ (insert i t) (by omega))
    rw [tanisakiCoordinate_esymm_eq_zero K μ t hraise] at hrec
    have hpow : (-z i) ^ j * (t.val.map z).esymm r = 0 := by
      have hj : j = j - μ.colLen a + μ.colLen a := by omega
      conv_lhs => rw [hj, pow_add, mul_assoc, hrec, mul_zero]
    have hz := congrArg (fun x : Q ↦ (-1) ^ j * x) hpow
    have hz' : z i ^ j * (t.val.map z).esymm r = 0 := by
      change (-1 : Q) ^ j * ((-z i) ^ j * (t.val.map z).esymm r) = (-1 : Q) ^ j * 0 at hz
      have hz1 : (-1 : Q) * (-z i) = z i := by ring
      rw [← mul_assoc, ← mul_pow, hz1, mul_zero] at hz
      exact hz
    change z i ^ j * (t.val.map z).esymm r ∈ _
    rw [hz']
    exact Ideal.zero_mem _

/-- The whole smaller-shape Tanisaki ideal vanishes in the associated
successive quotient of the distinguished variable's power filtration. -/
theorem tanisakiCorner_ideal_pow_mem
    {c : ℕ × ℕ} (hc : μ.IsCorner c) (j : ℕ) (hrow : μ.rowLen j = c.2 + 1)
    (i : Labels) (e : OrderedLabel.{u} (μ.erase c).card ↪ Labels)
    (hi : i ∉ Set.range e) {p : MvPolynomial (OrderedLabel.{u} (μ.erase c).card) K}
    (hp : p ∈ tanisakiIdeal K (μ.erase c)) :
    tanisakiCoordinate K μ i ^ j * Ideal.Quotient.mk (tanisakiIdeal K μ) (rename e p) ∈
      Ideal.span ({tanisakiCoordinate K μ i ^ (j + 1)} : Set Q) := by
  let z := tanisakiCoordinate K μ i
  let P : Ideal Q := Ideal.span {z ^ (j + 1)}
  let f := (Ideal.Quotient.mkₐ K (tanisakiIdeal K μ)).comp (rename e)
  have hle : tanisakiIdeal K (μ.erase c) ≤ (P.colon {z ^ j}).comap f.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨s, r, _, hr, rfl⟩
    change f (tanisakiGenerator K (μ.erase c) s r) ∈ P.colon {z ^ j}
    rw [Submodule.mem_colon_singleton]
    change f (tanisakiGenerator K (μ.erase c) s r) * z ^ j ∈ P
    rw [mul_comm]
    apply tanisakiCorner_generator_pow_mem K μ hc j hrow i e s _ hr
    intro h
    obtain ⟨v, _, hv⟩ := Finset.mem_map.mp h
    exact hi ⟨v, hv⟩
  have hp' : f p ∈ P.colon {z ^ j} := hle hp
  rw [Submodule.mem_colon_singleton] at hp'
  change f p * z ^ j ∈ P at hp'
  rw [mul_comm] at hp'
  exact hp'

end QtSelection.Geometry.Column
