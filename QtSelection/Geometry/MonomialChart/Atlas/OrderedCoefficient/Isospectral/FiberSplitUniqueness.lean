import QtSelection.Geometry.SupportSplit
import QtSelection.Geometry.AffineFamily
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Uniqueness of a split from its geometric supports

Two ordered disjoint decompositions of the same affine scheme agree when
one of their components has the same support. This applies to nonreduced
base changes because the splitting is given by an idempotent.
-/

namespace QtSelection.Geometry

variable {A : Type*} [CommRing A]

/-- A disjoint decomposition is determined by its first component's support. -/
theorem SupportSplit.eq_of_left_zeroLocus_eq (d d' : SupportSplit A)
    (hs : PrimeSpectrum.zeroLocus (d.left : Set A) = PrimeSpectrum.zeroLocus (d'.left : Set A)) :
    d = d' := by
  obtain ⟨e, ⟨he, hL, hR⟩, _⟩ := d.existsUnique_idempotent
  obtain ⟨e', ⟨he', hL', hR'⟩, _⟩ := d'.existsUnique_idempotent
  have hsub : IsNilpotent (e - e') := by
    apply nilpotent_iff_mem_prime.mpr
    intro p hp
    let q : PrimeSpectrum A := ⟨p, hp⟩
    have hmem : 1 - e ∈ p ↔ 1 - e' ∈ p := by
      rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.span_singleton_le_iff_mem, hL, hL']
      change q ∈ PrimeSpectrum.zeroLocus (d.left : Set A) ↔ q ∈ PrimeSpectrum.zeroLocus (d'.left : Set A)
      rw [hs]
    by_cases h : 1 - e ∈ p
    · convert p.sub_mem (hmem.mp h) h using 1
      abel
    · have he₀ : e ∈ p := (Ideal.IsPrime.mem_or_mem hp (show e * (1 - e) ∈ p by
        rw [mul_sub, mul_one, he.eq, sub_self]; exact p.zero_mem)).resolve_right h
      have he₀' : e' ∈ p := (Ideal.IsPrime.mem_or_mem hp (show e' * (1 - e') ∈ p by
        rw [mul_sub, mul_one, he'.eq, sub_self]; exact p.zero_mem)).resolve_right (hmem.not.mp h)
      exact p.sub_mem he₀ he₀'
  have heq := eq_of_isNilpotent_sub_of_isIdempotentElem he he' hsub
  apply SupportSplit.ext
  · rw [← hL, ← hL', heq]
  · rw [← hR, ← hR', heq]

/-- When two comaximal pairs have the same intersection, equality of the first
closed support identifies both ideals, including their nonreduced structure. -/
theorem coprimePair_eq_of_inf_eq_of_first_zeroLocus_eq (I J I' J' : Ideal A)
    (h : IsCoprime I J) (h' : IsCoprime I' J') (hInf : I ⊓ J = I' ⊓ J')
    (hClosed : PrimeSpectrum.zeroLocus (I : Set A) = PrimeSpectrum.zeroLocus (I' : Set A)) :
    I = I' ∧ J = J' := by
  let H := I ⊓ J
  let q := Ideal.Quotient.mk H
  have hH : H = I' ⊓ J' := hInf
  let d : SupportSplit (A ⧸ H) :=
    ⟨I.map q, J.map q, isCoprime_map q h, by
      rw [← map_inf_of_isCoprime q h]; exact (Ideal.map_eq_bot_iff_le_ker q).mpr (by simp [q, H])⟩
  let d' : SupportSplit (A ⧸ H) :=
    ⟨I'.map q, J'.map q, isCoprime_map q h', by
      rw [← map_inf_of_isCoprime q h', ← hH]; exact (Ideal.map_eq_bot_iff_le_ker q).mpr (by simp [q])⟩
  have hd : d = d' := d.eq_of_left_zeroLocus_eq d' (by
    ext p
    change I.map q ≤ p.asIdeal ↔ I'.map q ≤ p.asIdeal
    rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
    change PrimeSpectrum.comap q p ∈ PrimeSpectrum.zeroLocus (I : Set A) ↔
      PrimeSpectrum.comap q p ∈ PrimeSpectrum.zeroLocus (I' : Set A)
    rw [hClosed])
  constructor
  · have he : I.map q = I'.map q := congrArg SupportSplit.left hd
    have h1 : H ≤ I := inf_le_left
    have h2 : H ≤ I' := hH.trans_le inf_le_left
    have he' := congrArg (Ideal.comap q) he
    rw [show q = Ideal.Quotient.mk H from rfl, Ideal.comap_map_mk h1, Ideal.comap_map_mk h2] at he'
    exact he'
  · have he : J.map q = J'.map q := congrArg SupportSplit.right hd
    have h1 : H ≤ J := inf_le_right
    have h2 : H ≤ J' := hH.trans_le inf_le_right
    have he' := congrArg (Ideal.comap q) he
    rw [show q = Ideal.Quotient.mk H from rfl, Ideal.comap_map_mk h1, Ideal.comap_map_mk h2] at he'
    exact he'

namespace AffineFamily

open MvPolynomial

universe u v

variable {R : Type u} {σ : Type v} [CommRing R] {n m : ℕ}

/-- Disjoint affine families with the same embedded union are determined by
one of the two component families on all algebraically closed field points. -/
theorem eq_pair_of_disjointUnion_eq_of_geometric_baseChanges_eq
    (F F' : AffineFamily σ R n) (G G' : AffineFamily σ R m)
    (h : IsCoprime F.ideal G.ideal) (h' : IsCoprime F'.ideal G'.ideal)
    (hUnion : F.disjointUnion G h = F'.disjointUnion G' h')
    (hField : ∀ (L : Type (max u v)) [Field L] [IsAlgClosed L] (f : R →+* L),
      F.baseChange f = F'.baseChange f) :
    F = F' ∧ G = G' := by
  have hi : F.ideal ⊓ G.ideal = F'.ideal ⊓ G'.ideal := congrArg AffineFamily.ideal hUnion
  suffices hs : PrimeSpectrum.zeroLocus (F.ideal : Set (MvPolynomial σ R)) =
      PrimeSpectrum.zeroLocus (F'.ideal : Set (MvPolynomial σ R)) by
    obtain ⟨hl, hr⟩ := coprimePair_eq_of_inf_eq_of_first_zeroLocus_eq
      F.ideal G.ideal F'.ideal G'.ideal h h' hi hs
    exact ⟨AffineFamily.ext hl, AffineFamily.ext hr⟩
  ext p
  let : p.asIdeal.IsPrime := p.isPrime
  let L := AlgebraicClosure p.asIdeal.ResidueField
  let q : MvPolynomial σ R →+* L :=
    (algebraMap p.asIdeal.ResidueField L).comp (algebraMap (MvPolynomial σ R) p.asIdeal.ResidueField)
  have hk : RingHom.ker q = p.asIdeal := by
    dsimp only [q]
    rw [RingHom.ker_comp_of_injective _ (algebraMap p.asIdeal.ResidueField L).injective,
      Ideal.ker_algebraMap_residueField]
  let f := q.comp (C : R →+* MvPolynomial σ R)
  let g : MvPolynomial σ L →+* L := eval₂Hom (RingHom.id _) (q ∘ X)
  have hg : g.comp (MvPolynomial.map f) = q := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [g, f]
    · intro v
      simp [g]
  have hTest (I : Ideal (MvPolynomial σ R)) :
      I.map (MvPolynomial.map f) ≤ RingHom.ker g ↔ I ≤ p.asIdeal := by
    rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker, hg, hk]
  change F.ideal ≤ p.asIdeal ↔ F'.ideal ≤ p.asIdeal
  rw [← hTest, ← hTest]
  exact congrArg (fun I : Ideal (MvPolynomial σ L) ↦ I ≤ RingHom.ker g)
    (congrArg AffineFamily.ideal (hField L f)) |>.to_iff

end AffineFamily
end QtSelection.Geometry
