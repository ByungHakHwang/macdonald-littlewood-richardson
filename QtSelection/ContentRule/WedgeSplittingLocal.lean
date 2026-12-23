import QtSelection.ContentRule.WedgeSplittingCharts
import Mathlib.RingTheory.MvPolynomial.Localization

/-!
# The splitting inclusion on a Ferrers chart, and locality

On a chart where the three families have Ferrers monomial bases, `exists_chartCoeffs` gives a set
of elements of the coefficient ring that vanish after every base change on which the two inputs
are coprime with the output as their intersection, and whose vanishing after a base change
implies that `splitDet N g` lies in `∏ I₁(y'_i) ∏ I₂(y''_j)` for all `g` in the output ideal.
The proof uses the coprime case and the Ferrers decomposition.

`mem_of_forall_away` shows that membership in an ideal of polynomials over `S[x]` can be checked
after localizations `S → S_s` at elements outside each prime, and `wedgeIdeal_map` shows that the
ideal `∏ I₁(y'_i) ∏ I₂(y''_j)` commutes with base change.
-/

noncomputable section

namespace QtSelection.ContentRule

open MvPolynomial Finset Geometry Geometry.QuadraticChart Geometry.MonomialChart

universe u v

section ChartCoefficients

variable {R : Type u} [CommRing R] {n₁ n₂ n₃ : ℕ}

private theorem rowIdeal_inf {I J : Ideal (Plane (R := R))} :
    rowIdeal (I ⊓ J) = rowIdeal I ⊓ rowIdeal J := by
  ext p
  simp only [Ideal.mem_inf, mem_rowIdeal]

private theorem isCoprime_rowIdeal {I J : Ideal (Plane (R := R))} (h : IsCoprime I J) :
    IsCoprime (rowIdeal I) (rowIdeal J) := by
  rw [Ideal.isCoprime_iff_sup_eq] at h ⊢
  rw [rowIdeal, rowIdeal, ← Ideal.map_sup, h, Ideal.map_top]

/-- On a chart where the three families have Ferrers monomial bases, there is a set of elements of
the coefficient ring whose vanishing after a base change is equivalent, as far as needed, to the
splitting inclusion: they vanish after every base change on which the inputs are coprime with
the output as their intersection, and their vanishing implies the inclusion. -/
theorem exists_chartCoeffs {N d : ℕ} (F₁ : AffineFamily PlaneVar R n₁)
    (F₂ : AffineFamily PlaneVar R n₂) (F₃ : AffineFamily PlaneVar R n₃)
    {D₁ D₂ D₃ : YoungDiagram} (h₁ : HasMonomialBasis (fun c : D₁.cells ↦ c.val.swap) F₁.ideal)
    (h₂ : HasMonomialBasis (fun c : D₂.cells ↦ c.val.swap) F₂.ideal)
    (h₃ : HasMonomialBasis (fun c : D₃.cells ↦ c.val.swap) F₃.ideal) (hD₃ : D₃.colLen 0 ≤ N) :
    ∃ C : Set R,
      (∀ (T : Type v) [CommRing T] (ψ : R →+* T),
        IsCoprime (F₁.baseChange ψ).ideal (F₂.baseChange ψ).ideal →
        (F₃.baseChange ψ).ideal = (F₁.baseChange ψ).ideal ⊓ (F₂.baseChange ψ).ideal →
        ∀ c ∈ C, ψ c = 0) ∧
      (∀ (T : Type v) [CommRing T] (φ : R →+* T), (∀ c ∈ C, φ c = 0) →
        ∀ g : Fin (d + d) → Polynomial (Polynomial T),
          (∀ j, g j ∈ rowIdeal (F₃.baseChange φ).ideal) → (∀ j, (g j).degree < N) →
          splitDet N g ∈ wedgeIdeal d (rowIdeal (F₁.baseChange φ).ideal)
            (rowIdeal (F₂.baseChange φ).ideal)) := by
  obtain ⟨f₁, hf₁, hm₁⟩ := exists_isTriangular h₁
  obtain ⟨f₂, hf₂, hm₂⟩ := exists_isTriangular h₂
  obtain ⟨f₃, hf₃, hm₃⟩ := exists_isTriangular h₃
  have hrow : ∀ k, N ≤ k → D₃.rowLen k = 0 := fun k hk ↦
    YoungDiagram.rowLen_eq_zero_iff.mpr (by omega)
  let E (L : RowSet N (d + d)) := splitDet N fun j ↦ f₃ (RowSet.row L j)
  choose j hj hs using fun L ↦ exists_sub_isStandard (isTriangular_sideRows (d := d) hf₁ hf₂) (E L)
  refine ⟨{c | ∃ L e b, c = ((E L - j L).coeff e).coeff b}, ?_, ?_⟩
  · intro T _ ψ hc hinf c ⟨L, e, b, hcL⟩
    have hmem : MvPolynomial.map (Polynomial.mapRingHom ψ) (E L) ∈ wedgeIdeal d
        (rowIdeal (F₁.ideal.map (MvPolynomial.map ψ)))
        (rowIdeal (F₂.ideal.map (MvPolynomial.map ψ))) := by
      rw [map_splitDet]
      refine splitDet_mem_wedgeIdeal (isCoprime_rowIdeal hc) (fun k ↦ ?_) (fun k ↦ ?_)
      · rw [← rowIdeal_inf, ← hinf]
        exact map_mem_rowIdeal ψ (hm₃ _)
      · exact (Polynomial.degree_map_le).trans_lt
          (degree_lt_of_isTriangular hf₃ hrow (RowSet.row L k).isLt)
    rw [map_mem_wedgeIdeal_iff ψ hf₁ hf₂ hm₁ hm₂ (F₁.hasMonomialBasis_baseChange ψ _ h₁)
      (F₂.hasMonomialBasis_baseChange ψ _ h₂) (hj L) (hs L), map_eq_zero_iff] at hmem
    rw [hcL]
    exact hmem e b
  · intro T _ φ hφ g hg hdeg
    have hE (L : RowSet N (d + d)) : MvPolynomial.map (Polynomial.mapRingHom φ) (E L) ∈ wedgeIdeal d
        (rowIdeal (F₁.ideal.map (MvPolynomial.map φ)))
        (rowIdeal (F₂.ideal.map (MvPolynomial.map φ))) := by
      rw [map_mem_wedgeIdeal_iff φ hf₁ hf₂ hm₁ hm₂ (F₁.hasMonomialBasis_baseChange φ _ h₁)
        (F₂.hasMonomialBasis_baseChange φ _ h₂) (hj L) (hs L), map_eq_zero_iff]
      exact fun e b ↦ hφ _ ⟨L, e, b, rfl⟩
    choose c hc using fun k ↦ exists_eq_sum_of_mem_span (hf₃.map φ) hrow
      (mem_span_rows (F₃.hasMonomialBasis_baseChange φ _ h₃) (hf₃.map φ)
        (fun i ↦ map_mem_rowIdeal φ (hm₃ i)) (hg k)) (hdeg k)
    rw [splitDet_eq_sum (fun i : Fin N ↦ mapRows φ (f₃ i)) (Matrix.of fun i k ↦ c k i) hc]
    refine sum_mem fun L _ ↦ Ideal.mul_mem_left _ _ ?_
    have := hE L
    rwa [map_splitDet] at this

end ChartCoefficients

section Local

variable {S : Type u} [CommRing S] {σ : Type*} [Fintype σ] [DecidableEq σ] {d : ℕ}

/-- The base change of the coefficients along `S → S_s`. -/
private abbrev awayMap (s : S) :
    MvPolynomial σ (Polynomial S) →+* MvPolynomial σ (Polynomial (Localization.Away s)) :=
  MvPolynomial.map (Polynomial.mapRingHom (algebraMap S (Localization.Away s)))

attribute [local instance] Polynomial.algebra Polynomial.isLocalization
  MvPolynomial.algebraMvPolynomial in
omit [Fintype σ] [DecidableEq σ] in
private theorem exists_pow_smul_mem {J : Ideal (MvPolynomial σ (Polynomial S))} {s : S}
    {E : MvPolynomial σ (Polynomial S)} (h : awayMap s E ∈ J.map (awayMap s)) :
    ∃ k : ℕ, s ^ k • E ∈ J := by
  let M := Submonoid.map (C : Polynomial S →+* MvPolynomial σ (Polynomial S))
    (Submonoid.map (Polynomial.C : S →+* Polynomial S) (Submonoid.powers s))
  have hpow (t : M) : ∃ k : ℕ, (t : MvPolynomial σ (Polynomial S)) = C (Polynomial.C (s ^ k)) := by
    obtain ⟨_, ⟨_, ⟨k, rfl⟩, rfl⟩, ht⟩ := t.2
    exact ⟨k, ht.symm⟩
  have : IsLocalization (Submonoid.map (Polynomial.C : S →+* Polynomial S) (Submonoid.powers s))
      (Polynomial (Localization.Away s)) := Polynomial.isLocalization _ _
  have : IsLocalization M (MvPolynomial σ (Polynomial (Localization.Away s))) :=
    MvPolynomial.isLocalization _ _
  obtain ⟨⟨⟨j, hj⟩, t⟩, heq⟩ := (IsLocalization.mem_map_algebraMap_iff M
    (MvPolynomial σ (Polynomial (Localization.Away s)))).mp h
  change algebraMap (MvPolynomial σ (Polynomial S)) _ E * _ = _ at heq
  rw [← map_mul] at heq
  obtain ⟨t', heq'⟩ := (IsLocalization.eq_iff_exists M
    (MvPolynomial σ (Polynomial (Localization.Away s)))).mp heq
  obtain ⟨a, ha⟩ := hpow t
  obtain ⟨b, hb⟩ := hpow t'
  refine ⟨b + a, ?_⟩
  have : s ^ (b + a) • E = (t' : MvPolynomial σ (Polynomial S)) * (E * t) := by
    have hC (x : S) : algebraMap S (MvPolynomial σ (Polynomial S)) x = C (Polynomial.C x) := rfl
    rw [ha, hb, Algebra.smul_def, pow_add, hC, Polynomial.C_mul, map_mul]
    ring
  rw [this, heq']
  exact Ideal.mul_mem_left _ _ hj

omit [Fintype σ] [DecidableEq σ] in
/-- Membership in an ideal of polynomials over `S[x]` is local on `S`. -/
theorem mem_of_forall_away {J : Ideal (MvPolynomial σ (Polynomial S))}
    {E : MvPolynomial σ (Polynomial S)}
    (h : ∀ p : PrimeSpectrum S, ∃ s ∉ p.asIdeal, awayMap s E ∈ J.map (awayMap s)) : E ∈ J := by
  refine Submodule.mem_of_span_eq_top_of_smul_pow_mem (J.restrictScalars S)
    {s | ∃ k : ℕ, s ^ k • E ∈ J} ?_ E fun r ↦ r.2
  by_contra hne
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  obtain ⟨s, hs, hE⟩ := h ⟨m, hm.isPrime⟩
  exact hs (hle (Ideal.subset_span (exists_pow_smul_mem hE)))

end Local

section WedgeMap

variable {R T : Type*} [CommRing R] [CommRing T] (ψ : R →+* T) {d : ℕ}

private theorem rowIdeal_map (I : Ideal (Plane (R := R))) :
    rowIdeal (I.map (MvPolynomial.map ψ)) =
      (rowIdeal I).map (Polynomial.mapRingHom (Polynomial.mapRingHom ψ)) := by
  change Ideal.map (rowsEquiv T).toRingEquiv.toRingHom (I.map (MvPolynomial.map ψ)) =
    Ideal.map _ (Ideal.map (rowsEquiv R).toRingEquiv.toRingHom I)
  rw [Ideal.map_map, Ideal.map_map]
  congr 1
  exact RingHom.ext fun p ↦ rowsEquiv_map ψ p

private theorem evalIdeal_map {B B' : Type*} [CommRing B] [CommRing B'] (Ψ : B →+* B')
    {τ : Type*} (K : Ideal (Polynomial B)) (v : τ) :
    evalIdeal (K.map (Polynomial.mapRingHom Ψ)) v = (evalIdeal K v).map (MvPolynomial.map Ψ) := by
  change Ideal.map (Polynomial.aeval (X v : MvPolynomial τ B')).toRingHom _ =
    Ideal.map _ (Ideal.map (Polynomial.aeval (X v : MvPolynomial τ B)).toRingHom K)
  rw [Ideal.map_map, Ideal.map_map]
  congr 1
  exact RingHom.ext fun p ↦ (map_aeval_X Ψ v p).symm

/-- The ideal `∏ I₁(y'_i) ∏ I₂(y''_j)` commutes with base change. -/
theorem wedgeIdeal_map (I₁ I₂ : Ideal (Plane (R := R))) :
    wedgeIdeal d (rowIdeal (I₁.map (MvPolynomial.map ψ))) (rowIdeal (I₂.map (MvPolynomial.map ψ))) =
      (wedgeIdeal d (rowIdeal I₁) (rowIdeal I₂)).map
        (MvPolynomial.map (Polynomial.mapRingHom ψ)) := by
  rw [wedgeIdeal, wedgeIdeal, productIdeal, productIdeal]
  have := map_prod (Ideal.mapHom (MvPolynomial.map (σ := Fin (d + d))
    (Polynomial.mapRingHom ψ))) (fun v ↦ evalIdeal (sideIdeal d (rowIdeal I₁) (rowIdeal I₂) v) v)
    univ
  refine Eq.trans ?_ this.symm
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  change _ = Ideal.map _ _
  rw [← evalIdeal_map]
  congr 1
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) v
  · rw [sideIdeal, sideIdeal, Fin.append_left, Fin.append_left, rowIdeal_map]
  · rw [sideIdeal, sideIdeal, Fin.append_right, Fin.append_right, rowIdeal_map]

end WedgeMap

end QtSelection.ContentRule
