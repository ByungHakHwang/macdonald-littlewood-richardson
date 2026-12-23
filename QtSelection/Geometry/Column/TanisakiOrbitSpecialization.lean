import QtSelection.Geometry.Column.TanisakiOrbitDivisor
import QtSelection.Geometry.Column.TanisakiOrbitFamily

/-!
# Tanisaki relations in the coalesced orbit fibre

The row multiplicities force a common monic divisor of every subset
coordinate polynomial. Pointwise monic division proves divisibility
inside the family algebra. After specialization this divisor is a
power of the polynomial variable, yielding the Tanisaki relations.
-/

universe u

noncomputable section

namespace QtSelection.Geometry.Column

open MonomialChart.Atlas

variable (K : Type u) [Field K] (μ : YoungDiagram) {H : ℕ} (z : Fin H → K)

private abbrev specializationOrbit := TanisakiOrbit.{u} μ H
private abbrev specializationFamily := tanisakiOrbitFamily.{u, u} K μ z
private abbrev specializationFiber := tanisakiOrbitSpecialFiber.{u, u} K μ z
private abbrev specializationCoordinate := tanisakiOrbitFamilyCoordinate.{u, u} K μ z
private abbrev specializationIdeal := tanisakiOrbitSpecialFiberIdeal.{u, u} K μ z

local notation "Labels" => OrderedLabel μ.card
local notation "Orbit" => specializationOrbit μ (H := H)
local notation "A" => specializationFamily K μ z
local notation "F" => specializationFiber K μ z
local notation "Y" => specializationCoordinate K μ z
local notation "I" => specializationIdeal K μ z

/-- The presentation of the orbit family by its labelled coordinates. -/
def tanisakiOrbitFamilyEval : MvPolynomial Labels (Polynomial K) →ₐ[Polynomial K] A :=
  MvPolynomial.aeval Y

theorem tanisakiOrbitFamilyEval_surjective :
    Function.Surjective (tanisakiOrbitFamilyEval K μ z) := by
  let g := MvPolynomial.aeval (R := Polynomial K) (tanisakiOrbitScaledCoordinate K μ z)
  have hcomp : (tanisakiOrbitFamilySubalgebra K μ z).val.comp (tanisakiOrbitFamilyEval K μ z) = g := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, tanisakiOrbitFamilyEval, g, MvPolynomial.aeval_X]
    rfl
  intro a
  have ha : (a : Orbit → Polynomial K) ∈ g.range := by
    rw [MvPolynomial.aeval_range]
    exact a.property
  obtain ⟨p, hp⟩ := ha
  exact ⟨p, Subtype.ext ((DFunLike.congr_fun hcomp p).trans hp)⟩

/-- Evaluate the ordered variables in the coalesced orbit fibre. -/
def tanisakiOrbitSpecialFiberEval : MvPolynomial Labels K →ₐ[K] F :=
  MvPolynomial.aeval (fun i ↦ Ideal.Quotient.mk I (Y i))

private theorem tanisakiOrbitParameter_zero : Ideal.Quotient.mk I
    (algebraMap (Polynomial K) A Polynomial.X) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

private theorem tanisakiOrbitSpecialFiberEval_surjective :
    Function.Surjective (tanisakiOrbitSpecialFiberEval K μ z) := by
  let q := Ideal.Quotient.mk I
  let v : Polynomial K →+* F := q.comp (algebraMap (Polynomial K) A)
  have hv : v = (algebraMap K F).comp (Polynomial.evalRingHom (0 : K)) := by
    apply Polynomial.ringHom_ext
    · intro c
      change q (algebraMap (Polynomial K) A (Polynomial.C c)) =
        algebraMap K F ((Polynomial.evalRingHom (0 : K)) (Polynomial.C c))
      rw [Polynomial.coe_evalRingHom, Polynomial.eval_C]
      rfl
    · change q (algebraMap (Polynomial K) A Polynomial.X) = algebraMap K F (Polynomial.X.eval 0)
      rw [tanisakiOrbitParameter_zero, Polynomial.eval_X, map_zero]
  have hcomp :
      q.comp (tanisakiOrbitFamilyEval K μ z).toRingHom =
        (tanisakiOrbitSpecialFiberEval K μ z).toRingHom.comp (MvPolynomial.map (Polynomial.evalRingHom (0 : K))) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change q (tanisakiOrbitFamilyEval K μ z (MvPolynomial.C c)) =
        MvPolynomial.aeval (fun i ↦ q (Y i)) (MvPolynomial.map (Polynomial.evalRingHom (0 : K)) (MvPolynomial.C c))
      rw [tanisakiOrbitFamilyEval, MvPolynomial.aeval_C, MvPolynomial.map_C, MvPolynomial.aeval_C]
      exact DFunLike.congr_fun hv c
    · intro i
      change q (MvPolynomial.aeval Y (MvPolynomial.X i)) =
        MvPolynomial.aeval (fun j ↦ q (Y j))
          (MvPolynomial.map (Polynomial.evalRingHom (0 : K)) (MvPolynomial.X i))
      rw [MvPolynomial.aeval_X, MvPolynomial.map_X, MvPolynomial.aeval_X]
  intro b
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨p, rfl⟩ := tanisakiOrbitFamilyEval_surjective K μ z a
  exact ⟨MvPolynomial.map (Polynomial.evalRingHom (0 : K)) p, (DFunLike.congr_fun hcomp p).symm⟩

private theorem tanisakiOrbitFamily_forcedDivisor_dvd (s : Finset Labels) :
    (∏ j : Fin H, (Polynomial.X - Polynomial.C
      (algebraMap (Polynomial K) A (Polynomial.X * Polynomial.C (z j)))) ^ (μ.rowLen j - (μ.card - s.card))) ∣
        ∏ i ∈ s, (Polynomial.X - Polynomial.C (Y i)) := by
  let D := ∏ j : Fin H, (Polynomial.X - Polynomial.C
    (algebraMap (Polynomial K) A (Polynomial.X * Polynomial.C (z j)))) ^ (μ.rowLen j - (μ.card - s.card))
  let P := ∏ i ∈ s, (Polynomial.X - Polynomial.C (Y i))
  have hD : D.Monic := Polynomial.monic_prod_of_monic _ _ fun j _ ↦ (Polynomial.monic_X_sub_C _).pow _
  change D ∣ P
  apply (Polynomial.modByMonic_eq_zero_iff_dvd hD).mp
  apply Polynomial.ext
  intro k
  apply Subtype.ext
  funext a
  let ev : A →ₐ[Polynomial K] Polynomial K :=
    (Pi.evalAlgHom (Polynomial K) (fun _ : Orbit ↦ Polynomial K) a).comp
      (tanisakiOrbitFamilySubalgebra K μ z).val
  change ev.toRingHom ((P %ₘ D).coeff k) = 0
  rw [← Polynomial.coeff_map, Polynomial.map_modByMonic ev.toRingHom hD]
  have hscalar (c : Polynomial K) : ev.toRingHom (algebraMap (Polynomial K) A c) = c :=
    ev.commutes c
  have hcoord (i : Labels) : ev.toRingHom (Y i) = Polynomial.X * Polynomial.C (z (a.val i)) :=
    rfl
  have hdiv : D.map ev.toRingHom ∣ P.map ev.toRingHom := by
    simp only [D, P, Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C, hscalar, hcoord]
    simpa only [Fintype.card_ulift, Fintype.card_fin] using
      rowMultiplicityForcedDivisor_dvd a.val (fun j ↦ μ.rowLen j) a.property
        (fun j ↦ Polynomial.X * Polynomial.C (z j)) s
  rw [(Polynomial.modByMonic_eq_zero_iff_dvd (hD.map ev.toRingHom)).mpr hdiv, Polynomial.coeff_zero]

private theorem tanisakiOrbit_esymm_eq_zero_of_parameter_zero {R : Type*} [CommRing R]
    (q : A →+* R) (hq : q (algebraMap (Polynomial K) A Polynomial.X) = 0)
    (hH : μ.colLen 0 ≤ H) (s : Finset Labels) {r : ℕ} (hr : r ≤ s.card)
    (ht : tanisakiThreshold μ s < r) :
    (s.val.map (fun i ↦ q (Y i))).esymm r = 0 := by
  let v : Labels → R := fun i ↦ q (Y i)
  let M := s.val.map v
  let d := s.card - r
  let t := ∑ k ∈ Finset.Ico (μ.card - s.card) (μ.rowLen 0), μ.colLen k
  have hpow : (Polynomial.X : Polynomial R) ^ t ∣
      ∏ i ∈ s, (Polynomial.X - Polynomial.C (v i)) := by
    obtain ⟨g, hg⟩ := tanisakiOrbitFamily_forcedDivisor_dvd K μ z s
    refine ⟨g.map q, ?_⟩
    have h := congrArg (Polynomial.map q) hg
    have he (j : Fin H) : q (algebraMap (Polynomial K) A (Polynomial.X * Polynomial.C (z j))) = 0 := by
      rw [map_mul, map_mul, hq, zero_mul]
    simp only [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C, he, Polynomial.C_0, sub_zero, Finset.prod_pow_eq_pow_sum,
      sum_rowLen_sub_eq_sum_colLen_tail μ hH] at h
    exact h
  have hlt : d < t := by
    unfold tanisakiThreshold at ht
    dsimp only [d, t]
    omega
  have h := (Polynomial.X_pow_dvd_iff.mp hpow) d hlt
  have hprod : (M.map fun x ↦ Polynomial.X - Polynomial.C x).prod =
      ∏ i ∈ s, (Polynomial.X - Polynomial.C (v i)) := by
    rw [Multiset.map_map, Finset.prod_eq_multiset_prod]
    rfl
  rw [← hprod] at h
  have hcard : M.card = s.card := Multiset.card_map _ _
  have hk : d ≤ M.card := by rw [hcard]; exact Nat.sub_le _ _
  have heq : M.card - d = r := by rw [hcard]; exact Nat.sub_sub_self hr
  rw [Multiset.prod_X_sub_C_coeff M hk, heq] at h
  have hu : IsUnit ((-1 : R) ^ r) := (isUnit_neg_one (α := R)).pow _
  apply hu.mul_right_injective
  simpa only [mul_zero] using h

private theorem tanisakiGenerator_aeval_eq {R : Type*} [CommRing R] [Algebra K R]
    (v : Labels → R) (s : Finset Labels) (r : ℕ) :
    MvPolynomial.aeval v (tanisakiGenerator K μ s r) = (s.val.map v).esymm r := by
  rw [tanisakiGenerator, MvPolynomial.aeval_rename, MvPolynomial.aeval_esymm_eq_multiset_esymm,
    Finset.univ_eq_attach, Finset.attach_val]
  exact congrArg (fun m ↦ m.esymm r) (Multiset.attach_map_val' s.val v)

set_option maxHeartbeats 1000000 in
theorem tanisakiOrbitSpecialFiberEval_generator_eq_zero (hH : μ.colLen 0 ≤ H)
    (s : Finset Labels) {r : ℕ} (hr : r ≤ s.card) (ht : tanisakiThreshold μ s < r) :
    tanisakiOrbitSpecialFiberEval K μ z (tanisakiGenerator K μ s r) = 0 := by
  let q : A →+* F := Ideal.Quotient.mk I
  let v : Labels → F := fun i ↦ q (Y i)
  change MvPolynomial.aeval v (tanisakiGenerator K μ s r) = 0
  have h₁ : MvPolynomial.aeval v (tanisakiGenerator K μ s r) = (s.val.map v).esymm r :=
    tanisakiGenerator_aeval_eq (R := F) K μ v s r
  have hq : q (algebraMap (Polynomial K) A Polynomial.X) = 0 :=
    tanisakiOrbitParameter_zero K μ z
  have h₂ := tanisakiOrbit_esymm_eq_zero_of_parameter_zero (R := F) K μ z q hq hH s hr ht
  exact h₁.trans h₂

/-- The Tanisaki quotient maps onto the special fibre of the scaled orbit family. -/
def tanisakiQuotientToOrbitSpecialFiber (hH : μ.colLen 0 ≤ H) : tanisakiQuotient K μ →ₐ[K] F :=
  Ideal.Quotient.liftₐ (tanisakiIdeal K μ) (tanisakiOrbitSpecialFiberEval K μ z)
    (fun p hp ↦ by
      have hker : tanisakiIdeal K μ ≤ RingHom.ker (tanisakiOrbitSpecialFiberEval K μ z).toRingHom := by
        apply Ideal.span_le.mpr
        rintro _ ⟨s, r, hr, ht, rfl⟩
        exact tanisakiOrbitSpecialFiberEval_generator_eq_zero K μ z hH s hr ht
      exact hker hp)

theorem tanisakiQuotientToOrbitSpecialFiber_surjective (hH : μ.colLen 0 ≤ H) :
    Function.Surjective (tanisakiQuotientToOrbitSpecialFiber K μ z hH) := by
  intro a
  obtain ⟨p, hp⟩ := tanisakiOrbitSpecialFiberEval_surjective K μ z a
  exact ⟨Ideal.Quotient.mk (tanisakiIdeal K μ) p, hp⟩

end QtSelection.Geometry.Column
