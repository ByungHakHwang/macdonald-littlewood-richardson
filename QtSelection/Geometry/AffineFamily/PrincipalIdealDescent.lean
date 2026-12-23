import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.MvPolynomial.Localization

/-!
# Ideal descent along principal opens

Compatible embedded ideals over a finite principal cover descend by
intersecting their contractions. The reconstruction works over arbitrary
commutative base rings, including when a localization has zero divisors
or is the zero ring.
-/

noncomputable section

namespace QtSelection.Geometry.AffineFamily

open MvPolynomial
open IsLocalization

variable {R σ ι : Type*} [CommRing R]

attribute [local instance] MvPolynomial.algebraMvPolynomial

private theorem polyLocalizationAway {S : Type*} [CommRing S] [Algebra R S]
    (r : R) [IsLocalization.Away r S] :
    IsLocalization.Away (C (σ := σ) r) (MvPolynomial σ S) := by
  change IsLocalization (Submonoid.powers (C (σ := σ) r)) (MvPolynomial σ S)
  rw [← Submonoid.map_powers]
  infer_instance

private theorem localizationAwayLeft (r s : R) :
    letI := (IsLocalization.Away.awayToAwayLeft (S := Localization.Away s)
      (P := Localization.Away (r * s)) s r).toAlgebra
    IsLocalization.Away (algebraMap R (Localization.Away s) r)
      (Localization.Away (r * s)) := by
  let S := Localization.Away s
  let U := Localization.Away (algebraMap R S r)
  let P := Localization.Away (r * s)
  let f : S →+* P := IsLocalization.Away.awayToAwayLeft s r
  let : Algebra S P := f.toAlgebra
  let e : U ≃ₐ[R] P := IsLocalization.algEquiv (Submonoid.powers (r * s)) U P
  have h : e.toRingHom.comp (algebraMap S U) = f := by
    apply IsLocalization.ringHom_ext (Submonoid.powers s)
    apply RingHom.ext
    intro a
    change e (algebraMap S U (algebraMap R S a)) = f (algebraMap R S a)
    rw [← IsScalarTower.algebraMap_apply R S U, e.commutes]
    exact (IsLocalization.Away.awayToAwayLeft_eq s r a).symm
  let equiv : U ≃ₐ[S] P :=
    { __ := e.toRingEquiv
      commutes' := DFunLike.congr_fun h }
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers (algebraMap R S r)) equiv

private theorem firstRestriction_apply (r s : R) (p : MvPolynomial σ R) :
    MvPolynomial.map (IsLocalization.Away.awayToAwayRight (S := Localization.Away r)
      (P := Localization.Away (r * s)) r s)
      (MvPolynomial.map (algebraMap R (Localization.Away r)) p) =
    MvPolynomial.map (algebraMap R (Localization.Away (r * s))) p := by
  have h : (IsLocalization.Away.awayToAwayRight (S := Localization.Away r)
      (P := Localization.Away (r * s)) r s).comp (algebraMap R (Localization.Away r)) =
      algebraMap R (Localization.Away (r * s)) :=
    IsLocalization.Away.lift_comp _ _
  rw [MvPolynomial.map_map, h]

private theorem secondRestriction_apply (r s : R) (p : MvPolynomial σ R) :
    MvPolynomial.map (IsLocalization.Away.awayToAwayLeft (S := Localization.Away s)
      (P := Localization.Away (r * s)) s r)
      (MvPolynomial.map (algebraMap R (Localization.Away s)) p) =
    MvPolynomial.map (algebraMap R (Localization.Away (r * s))) p := by
  have h : (IsLocalization.Away.awayToAwayLeft (S := Localization.Away s)
      (P := Localization.Away (r * s)) s r).comp (algebraMap R (Localization.Away s)) =
      algebraMap R (Localization.Away (r * s)) :=
    IsLocalization.Away.lift_comp _ _
  rw [MvPolynomial.map_map, h]

/-- A polynomial belongs to the descended ideal if it belongs to the prescribed
ideals after each coefficient localization. -/
def descendedIdeal (s : ι → R)
    (J : ∀ i, Ideal (MvPolynomial σ (Localization.Away (s i)))) : Ideal (MvPolynomial σ R) :=
  ⨅ i, (J i).comap (MvPolynomial.map (algebraMap R (Localization.Away (s i))))

@[simp] theorem mem_descendedIdeal (s : ι → R)
    (J : ∀ i, Ideal (MvPolynomial σ (Localization.Away (s i)))) (p : MvPolynomial σ R) :
    p ∈ descendedIdeal s J ↔
      ∀ i, MvPolynomial.map (algebraMap R (Localization.Away (s i))) p ∈ J i := by
  rw [descendedIdeal, Ideal.mem_iInf]
  rfl

/-- Agreement after localizing on each pair of principal opens. -/
def PrincipalIdealsCompatible (s : ι → R)
    (J : ∀ i, Ideal (MvPolynomial σ (Localization.Away (s i)))) : Prop :=
  ∀ i j, (J i).map (MvPolynomial.map (IsLocalization.Away.awayToAwayRight
      (S := Localization.Away (s i)) (P := Localization.Away (s i * s j)) (s i) (s j))) =
    (J j).map (MvPolynomial.map (IsLocalization.Away.awayToAwayLeft
      (S := Localization.Away (s j)) (P := Localization.Away (s i * s j)) (s j) (s i)))

private theorem exists_pow_mem_of_overlap (s : ι → R)
    (J : ∀ i, Ideal (MvPolynomial σ (Localization.Away (s i))))
    (hCompat : PrincipalIdealsCompatible s J) (i j : ι) {p : MvPolynomial σ R}
    (hp : MvPolynomial.map (algebraMap R (Localization.Away (s i))) p ∈ J i) :
    ∃ n : ℕ, MvPolynomial.map (algebraMap R (Localization.Away (s j)))
      (C (s i) ^ n * p) ∈ J j := by
  let f : Localization.Away (s j) →+* Localization.Away (s i * s j) :=
    IsLocalization.Away.awayToAwayLeft (s j) (s i)
  have h : MvPolynomial.map f (MvPolynomial.map (algebraMap R (Localization.Away (s j))) p) ∈
      (J j).map (MvPolynomial.map f) := by
    change _ ∈ (J j).map (MvPolynomial.map (IsLocalization.Away.awayToAwayLeft
      (S := Localization.Away (s j)) (P := Localization.Away (s i * s j)) (s j) (s i)))
    rw [← hCompat i j]
    change MvPolynomial.map (IsLocalization.Away.awayToAwayLeft (s j) (s i))
      (MvPolynomial.map (algebraMap R (Localization.Away (s j))) p) ∈ _
    rw [secondRestriction_apply, ← firstRestriction_apply (s i) (s j) p]
    exact Ideal.mem_map_of_mem _ hp
  let : Algebra (Localization.Away (s j)) (Localization.Away (s i * s j)) := f.toAlgebra
  have : IsLocalization.Away (algebraMap R (Localization.Away (s j)) (s i))
      (Localization.Away (s i * s j)) := localizationAwayLeft (s i) (s j)
  have : IsLocalization.Away (C (σ := σ) (algebraMap R (Localization.Away (s j)) (s i)))
      (MvPolynomial σ (Localization.Away (s i * s j))) := polyLocalizationAway _
  change algebraMap (MvPolynomial σ (Localization.Away (s j)))
      (MvPolynomial σ (Localization.Away (s i * s j)))
      (MvPolynomial.map (algebraMap R (Localization.Away (s j))) p) ∈
      (J j).map (algebraMap _ _) at h
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff
      (Submonoid.powers (C (σ := σ) (algebraMap R (Localization.Away (s j)) (s i))))
      (MvPolynomial σ (Localization.Away (s i * s j))) (J j) _).mp h
  exact ⟨n, by simpa only [map_mul, map_pow, MvPolynomial.map_C] using hn⟩

/-- The descended ideal localizes to the prescribed ideal on each open. -/
theorem descendedIdeal_map [Finite ι] (s : ι → R)
    (J : ∀ i, Ideal (MvPolynomial σ (Localization.Away (s i))))
    (hCompat : PrincipalIdealsCompatible s J) (i : ι) :
    (descendedIdeal s J).map (MvPolynomial.map (algebraMap R (Localization.Away (s i)))) = J i := by
  classical
  let f := MvPolynomial.map (σ := σ) (algebraMap R (Localization.Away (s i)))
  let P := MvPolynomial σ (Localization.Away (s i))
  have : IsLocalization.Away (C (σ := σ) (s i)) P := polyLocalizationAway (s i)
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr (iInf_le _ i)) ?_
  calc
    J i = ((J i).comap f).map f :=
      (IsLocalization.map_under (Submonoid.powers (C (σ := σ) (s i))) P (J i)).symm
    _ ≤ (descendedIdeal s J).map f := by
      refine Ideal.map_le_iff_le_comap.mpr ?_
      intro p hp
      let : Fintype ι := Fintype.ofFinite ι
      choose e he using (fun j => exists_pow_mem_of_overlap s J hCompat i j hp)
      let n := ∑ j, e j
      have hg : C (s i) ^ n * p ∈ descendedIdeal s J := by
        rw [mem_descendedIdeal]
        intro j
        have hn : e j ≤ n := Finset.single_le_sum (fun b _ => Nat.zero_le (e b)) (Finset.mem_univ j)
        have hEq : C (s i) ^ n * p = C (s i) ^ (n - e j) * (C (s i) ^ e j * p) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hn]
        rw [hEq, map_mul]
        exact (J j).mul_mem_left _ (he j)
      exact (IsLocalization.algebraMap_mem_map_algebraMap_iff
        (Submonoid.powers (C (σ := σ) (s i))) P (descendedIdeal s J) p).mpr
        ⟨_, ⟨n, rfl⟩, hg⟩

/-- An ideal is determined by its local images on any family of principal opens
whose elements generate the unit ideal. -/
theorem ideal_eq_descendedIdeal (s : ι → R) (hCover : Ideal.span (Set.range s) = ⊤)
    (I : Ideal (MvPolynomial σ R)) :
    I = descendedIdeal s
      (fun i => I.map (MvPolynomial.map (algebraMap R (Localization.Away (s i))))) := by
  refine le_antisymm ?_ ?_
  · intro p hp
    exact (mem_descendedIdeal s _ p).mpr fun i => Ideal.mem_map_of_mem _ hp
  · intro p hp
    change p ∈ I.restrictScalars R
    refine Submodule.mem_of_span_eq_top_of_smul_pow_mem _ _ hCover p ?_
    rintro ⟨_, ⟨i, rfl⟩⟩
    let P := MvPolynomial σ (Localization.Away (s i))
    have : IsLocalization.Away (C (σ := σ) (s i)) P := polyLocalizationAway (s i)
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff
        (Submonoid.powers (C (σ := σ) (s i))) P I p).mp ((mem_descendedIdeal s _ p).mp hp i)
    refine ⟨n, ?_⟩
    change (s i ^ n : R) • p ∈ I
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_pow]
    exact hn

theorem descendedIdeal_unique (s : ι → R) (hCover : Ideal.span (Set.range s) = ⊤)
    (J : ∀ i, Ideal (MvPolynomial σ (Localization.Away (s i)))) (I : Ideal (MvPolynomial σ R))
    (hI : ∀ i, I.map (MvPolynomial.map (algebraMap R (Localization.Away (s i)))) = J i) :
    I = descendedIdeal s J := by
  have h : (fun i => I.map (MvPolynomial.map (algebraMap R (Localization.Away (s i))))) = J := funext hI
  rw [← h]
  exact ideal_eq_descendedIdeal s hCover I

end QtSelection.Geometry.AffineFamily
