module

public import QtSelection.Geometry.AffineFamily
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# The disjoint locus of two affine families

The intersection of two finite subschemes is finite. Its image in the
base is closed, and the complement is exactly where the special-fibre
ideals are comaximal.
-/

@[expose] public section

namespace QtSelection.Geometry.AffineFamily

variable {σ R : Type*} [CommRing R] {n m : ℕ}

/-- The ideal of the scheme-theoretic intersection of two families. -/
noncomputable def intersectionIdeal (F : AffineFamily σ R n) (G : AffineFamily σ R m) :
    Ideal (MvPolynomial σ R) := F.ideal ⊔ G.ideal

instance intersection_quotient_finite (F : AffineFamily σ R n) (G : AffineFamily σ R m) :
    Module.Finite R (MvPolynomial σ R ⧸ intersectionIdeal F G) :=
  Module.Finite.of_surjective
    (Ideal.Quotient.factorₐ R (show F.ideal ≤ intersectionIdeal F G from le_sup_left)).toLinearMap
    (Ideal.Quotient.factor_surjective le_sup_left)

/-- The open subset of the base on which the supports are disjoint. -/
def disjointLocus (F : AffineFamily σ R n) (G : AffineFamily σ R m) : Set (PrimeSpectrum R) :=
  (Set.range (PrimeSpectrum.comap (algebraMap R (MvPolynomial σ R ⧸ intersectionIdeal F G))))ᶜ

theorem isOpen_disjointLocus (F : AffineFamily σ R n) (G : AffineFamily σ R m) :
    IsOpen (disjointLocus F G) := by
  let A := MvPolynomial σ R ⧸ intersectionIdeal F G
  have hFinite : (algebraMap R A).Finite := RingHom.finite_algebraMap.mpr inferInstance
  have hClosed := PrimeSpectrum.isClosedMap_comap_of_isIntegral (algebraMap R A)
    hFinite.to_isIntegral Set.univ isClosed_univ
  simpa only [disjointLocus, Set.image_univ] using hClosed.isOpen_compl

/-- The fibrewise criterion for the disjoint open locus, stated using the
actual base change of the two finite affine families. -/
theorem mem_disjointLocus_iff (F : AffineFamily σ R n) (G : AffineFamily σ R m)
    (p : PrimeSpectrum R) :
    p ∈ disjointLocus F G ↔
      IsCoprime (baseChange (algebraMap R p.asIdeal.ResidueField) F).ideal
        (baseChange (algebraMap R p.asIdeal.ResidueField) G).ideal := by
  rw [disjointLocus, Set.mem_compl_iff, ← PrimeSpectrum.nontrivial_iff_mem_rangeComap,
    not_nontrivial_iff_subsingleton, Ideal.isCoprime_iff_sup_eq, baseChange_ideal, baseChange_ideal,
    ← Ideal.map_sup]
  let e := quotientBaseChangeEquiv (S := p.asIdeal.ResidueField) (intersectionIdeal F G)
  exact e.toEquiv.subsingleton_congr.trans Ideal.Quotient.subsingleton_iff

/-- The original families are disjoint if and only if they are disjoint in
every residue-field fibre. -/
theorem isCoprime_iff_forall_mem_disjointLocus (F : AffineFamily σ R n) (G : AffineFamily σ R m) :
    IsCoprime F.ideal G.ideal ↔ ∀ p, p ∈ disjointLocus F G := by
  constructor
  · intro h p
    exact (mem_disjointLocus_iff F G p).mpr (baseChange_coprime _ h)
  · intro h
    apply Ideal.isCoprime_iff_sup_eq.mpr
    by_contra hf
    have hA : Nontrivial (MvPolynomial σ R ⧸ intersectionIdeal F G) :=
      Ideal.Quotient.nontrivial_iff.mpr hf
    obtain ⟨p⟩ := PrimeSpectrum.nonempty_iff_nontrivial.mpr hA
    exact h (p.comap _) ⟨p, rfl⟩

private theorem isCoprime_map_field_iff {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (I J : Ideal (MvPolynomial σ K)) :
    IsCoprime (I.map (MvPolynomial.map f)) (J.map (MvPolynomial.map f)) ↔ IsCoprime I J := by
  let : Algebra K L := f.toAlgebra
  let e := (quotientBaseChangeEquiv (S := L) (I ⊔ J)).toEquiv
  rw [Ideal.isCoprime_iff_sup_eq, ← Ideal.map_sup, Ideal.isCoprime_iff_sup_eq,
    ← Ideal.Quotient.subsingleton_iff, ← Ideal.Quotient.subsingleton_iff]
  exact e.subsingleton_congr.symm.trans
    (Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right K L)

/-- The disjoint open subset of the base commutes with arbitrary base change. -/
theorem disjointLocus_baseChange {S : Type*} [CommRing S] (f : R →+* S)
    (F : AffineFamily σ R n) (G : AffineFamily σ R m) :
    disjointLocus (baseChange f F) (baseChange f G) =
      (PrimeSpectrum.comap f) ⁻¹' (disjointLocus F G) := by
  ext q
  let p := q.comap f
  let ρ := Ideal.ResidueField.map p.asIdeal q.asIdeal f rfl
  have hComp : (algebraMap S q.asIdeal.ResidueField).comp f =
      ρ.comp (algebraMap R p.asIdeal.ResidueField) := by
    apply RingHom.ext
    intro r
    exact (Ideal.ResidueField.map_algebraMap p.asIdeal q.asIdeal f rfl r).symm
  have hBase {l : ℕ} (H : AffineFamily σ R l) :
      baseChange (algebraMap S q.asIdeal.ResidueField) (baseChange f H) =
      baseChange ρ (baseChange (algebraMap R p.asIdeal.ResidueField) H) := by
    rw [baseChange_comp, baseChange_comp, hComp]
  change q ∈ disjointLocus (baseChange f F) (baseChange f G) ↔ p ∈ disjointLocus F G
  rw [mem_disjointLocus_iff, mem_disjointLocus_iff, hBase F, hBase G]
  simp only [baseChange_ideal, isCoprime_map_field_iff]

end QtSelection.Geometry.AffineFamily
