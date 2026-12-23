import QtSelection.Geometry.Character.MonomialTriplePolynomialChainAction
import QtSelection.Geometry.Character.MonomialMatchingSignEuler
import QtSelection.Geometry.Character.MonomialPolynomialTorEulerAllLengths

/-!
# The sign-weighted Euler trace on literal polynomial Tor
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas Replication Koszul QtSelection.Macdonald

set_option quotPrecheck false

/-- The alternating block-sign trace on native polynomial Tor in positive
lengths. It is the all-length trace; the positivity arguments keep the
positive-length statements. -/
def monomialPolynomialTorEulerTrace (K : Type) [Field K] {n m : ℕ} (D E L : YoungDiagram)
    (hD : D.card = n) (hE : E.card = m) (hL : L.card = n + m) (_hn : 0 < n) (_hm : 0 < m)
    (s t : Kˣ) : K :=
  monomialPolynomialTorEulerTraceAllLengths K D E L hD hE hL s t

variable (K : Type) [Field K] [CharZero K] {n m : ℕ}
variable (D E L : YoungDiagram) (hD : D.card = n) (hE : E.card = m) (hL : L.card = n + m)
variable (hn : 0 < n) (hm : 0 < m) (s t : Kˣ)

attribute [local instance] monomialTripleBaseChangeFibreInputRing monomialTripleBaseChangeFibreInputAlgebra
  monomialTripleBaseChangeFibreTripleRing monomialTripleBaseChangeFibreTripleAlgebra

local notation "N" => 2 * (n + m)
local notation "G" => OrderedMatchingPerm.{0} n m
local notation "equations" => monomialOrderedTripleFiberEquations K D E L hD hE hL
local notation "C" => scalarComplex K equations
local notation "ψ[" g "]" => monomialTripleFibreKoszulRelabel K D E L hD hE hL hn hm g ≫
  monomialTripleFibreKoszulScale K D E L hD hE hL hn hm s t
local notation "w[" g "]" => ((Fintype.card G : K)⁻¹ * orderedMatchingBlockSign K g)

/-- Equal chain maps along an equality of complexes have equal traces on each term. -/
private theorem trace_f_eq_of_eqToHom_comm {k : Type} [Field k] {C₁ C₂ : ChainComplex (ModuleCat k) ℕ}
    (d : ℕ) {q : C₁ = C₂} {u₁ : C₁ ⟶ C₁} {u₂ : C₂ ⟶ C₂} (h : u₁ ≫ eqToHom q = eqToHom q ≫ u₂) :
    LinearMap.trace k (C₁.X d) (u₁.f d).hom = LinearMap.trace k (C₂.X d) (u₂.f d).hom := by
  subst q
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at h
  rw [h]

/-- Literal polynomial Tor gives the same block-sign Euler average as the
terms of the native monomial Koszul complex. -/
theorem monomialPolynomialTorEulerTrace_eq_termAverage :
    monomialPolynomialTorEulerTrace K D E L hD hE hL hn hm s t =
      ∑ d ∈ Finset.range (N + 1), (-1 : K) ^ d * ∑ g : G,
        w[g] * LinearMap.trace K ((C).X d) (((ψ[g]).f d).hom) := by
  refine (monomialPolynomialTorEulerTraceAllLengths_eq_termAverage K D E L hD hE hL s t).trans ?_
  refine Finset.sum_congr rfl fun d _ ↦ congrArg (((-1 : K) ^ d) * ·) ?_
  refine Finset.sum_congr rfl fun g _ ↦ congrArg (w[g] * ·) ?_
  exact trace_f_eq_of_eqToHom_comm d
    (monomialTriplePolynomialDifferenceWeightedChain_transport K s t g D E L hD hE hL hn hm)

variable [IsAlgClosed K]
variable [Flat (isospectralToHilbert K hn)] [Flat (isospectralToHilbert K hm)]
variable [Flat (isospectralToHilbert K (Nat.add_pos_left hn m))]

/-- The block-sign weighted Euler trace on the literal ordered polynomial Tor
is the Euler trace of the original affine matching sign module. -/
theorem monomialPolynomialTorEulerTrace_eq_matchingSignEulerTrace :
    monomialPolynomialTorEulerTrace K D E L hD hE hL hn hm s t =
      monomialMatchingSignEulerTrace K D E L hD hE hL hn hm s t N := by
  let hOpen := monomialMatchingSignChartOpen K D E L hD hE hL hn hm
  have hMatch := monomialMatchingSignEulerTrace_eq_termAverage K D E L hD hE hL hn hm s t
    (fun g : G ↦ ψ[g]) (monomialOrderedTripleChartTensorComplexIso_relabel_scale K D E L hD hE hL hn hm hOpen s t)
  exact (monomialPolynomialTorEulerTrace_eq_termAverage K D E L hD hE hL hn hm s t).trans hMatch.symm

end QtSelection.Geometry.Character
