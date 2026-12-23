import Mathlib.RingTheory.Regular.RegularSequence
import QtSelection.Algebra.RegularScalarLocalizationNeighborhood

/-!
# Spreading a localized regular sequence

A finite list that is regular after localization is regular over one
distinguished neighborhood. Each step tests the kernel of
multiplication modulo the preceding equations.
-/

noncomputable section

namespace QtSelection.Algebra

open RingTheory.Sequence
open scoped Pointwise

variable {R L : Type*} [CommRing R] [CommRing L] [Algebra R L]
  (S : Submonoid R) [IsLocalization S L]

private theorem ideal_smul_top_self {A : Type*} [CommRing A] (I : Ideal A) :
    (I • (⊤ : Submodule A A)) = I := by
  change (I • (⊤ : Ideal A)) = I
  rw [Ideal.smul_eq_mul, Ideal.mul_top]

private theorem ofList_map_take_smul_top {A : Type*} [CommRing A] (f : R →+* A)
    (xs : List R) (i : ℕ) :
    (Ideal.ofList ((xs.map f).take i) • (⊤ : Submodule A A)) =
      (Ideal.ofList (xs.take i)).map f := by
  rw [ideal_smul_top_self, ← List.map_take, ← Ideal.map_ofList]

/-- Weak regularity of a localized finite list spreads to one distinguished open. -/
theorem exists_isWeaklyRegular_away_of_isWeaklyRegular [IsNoetherianRing R] (s₀ : S) (xs : List R)
    (h : IsWeaklyRegular L (xs.map (algebraMap R L))) :
    ∃ s : S, (s₀ : R) ∣ (s : R) ∧ IsWeaklyRegular (Localization.Away (s : R))
      (xs.map (algebraMap R (Localization.Away (s : R)))) := by
  let I (i : Fin xs.length) := Ideal.ofList (xs.take i)
  let r (i : Fin xs.length) := xs[(i : ℕ)]'i.isLt
  have hr (i : Fin xs.length) :
      IsSMulRegular (L ⧸ (I i).map (algebraMap R L)) (algebraMap R L (r i)) := by
    have hlen : (i : ℕ) < (xs.map (algebraMap R L)).length := by
      simpa only [List.length_map] using i.isLt
    have hh := h.regular_mod_prev i hlen
    have hI := congrArg (fun J : Submodule L L =>
      IsSMulRegular (L ⧸ J) (algebraMap R L (r i)))
      (ofList_map_take_smul_top (algebraMap R L) xs i)
    exact hI.mp (by simpa only [r, List.getElem_map] using hh)
  obtain ⟨s, hDvd, hs⟩ := exists_common_isSMulRegular_localizedQuotient_away S s₀ I r hr
  refine ⟨s, hDvd, ⟨fun i hi => ?_⟩⟩
  let j : Fin xs.length := ⟨i, by simpa only [List.length_map] using hi⟩
  let A := Localization.Away (s : R)
  let f := algebraMap R A
  have hI := congrArg (fun J : Submodule A A => IsSMulRegular (A ⧸ J) (f (r j)))
    (ofList_map_take_smul_top f xs i)
  have hh := hI.mpr (hs j)
  change IsSMulRegular (A ⧸ (Ideal.ofList ((xs.map f).take i) • ⊤ : Submodule A A)) ((xs.map f)[i]'hi)
  simpa only [r, j, List.getElem_map] using hh

/-- Regularity of a localized list spreads to one distinguished open. -/
theorem exists_isRegular_away_of_isRegular [IsNoetherianRing R] (s₀ : S) (xs : List R)
    (h : IsRegular L (xs.map (algebraMap R L))) :
    ∃ s : S, (s₀ : R) ∣ (s : R) ∧ IsRegular (Localization.Away (s : R))
      (xs.map (algebraMap R (Localization.Away (s : R)))) := by
  obtain ⟨s, hDvd, hs⟩ := exists_isWeaklyRegular_away_of_isWeaklyRegular S s₀ xs h.toIsWeaklyRegular
  refine ⟨s, hDvd, ⟨hs, ?_⟩⟩
  intro htop
  let A := Localization.Away (s : R)
  let j : A →+* L := IsLocalization.Away.lift (s : R) (IsLocalization.map_units L s)
  have hj : j.comp (algebraMap R A) = algebraMap R L :=
    IsLocalization.Away.lift_comp (s : R) (IsLocalization.map_units L s)
  rw [ideal_smul_top_self] at htop
  have hh := congrArg (Ideal.map j) htop
  rw [Ideal.map_top, Ideal.map_ofList, List.map_map] at hh
  change (⊤ : Ideal L) = Ideal.ofList (xs.map (j ∘ algebraMap R A)) at hh
  rw [show (j ∘ algebraMap R A) = algebraMap R L from congrArg DFunLike.coe hj] at hh
  exact h.top_ne_smul (by rw [ideal_smul_top_self]; exact hh)

/-- Equality of localized finitely generated ideals descends to a single distinguished open. -/
theorem exists_idealEquality_away_of_localizedEquality [IsNoetherianRing R] (I J : Ideal R) (hJI : J ≤ I)
    (hEq : I.map (algebraMap R L) = J.map (algebraMap R L)) :
    ∃ s : S, I.map (algebraMap R (Localization.Away (s : R))) =
      J.map (algebraMap R (Localization.Away (s : R))) := by
  classical
  obtain ⟨G, hG⟩ := IsNoetherian.noetherian I
  have h (g : G) : ∃ t : S, (t : R) * (g : R) ∈ J := by
    have hg : (g : R) ∈ I := hG ▸ Submodule.subset_span g.property
    have hh := Ideal.mem_map_of_mem (algebraMap R L) hg
    rw [hEq] at hh
    obtain ⟨t, ht, hmem⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff S L J g).1 hh
    exact ⟨⟨t, ht⟩, hmem⟩
  choose d hd using h
  let s : S := ∏ g : G, d g
  let A := Localization.Away (s : R)
  refine ⟨s, le_antisymm ?_ (Ideal.map_mono hJI)⟩
  rw [Ideal.map_le_iff_le_comap, ← hG, Ideal.span_le]
  intro g hg
  change algebraMap R A g ∈ J.map (algebraMap R A)
  let i : G := ⟨g, hg⟩
  obtain ⟨u, hu⟩ : (d i : R) ∣ (s : R) :=
    map_dvd S.subtype (Finset.dvd_prod_of_mem d (Finset.mem_univ i))
  apply (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers (s : R)) A J g).2
  refine ⟨s, ⟨1, pow_one (s : R)⟩, ?_⟩
  have hm : (s : R) * g = u * ((d i : R) * g) := by
    calc
      _ = ((d i : R) * u) * g := congrArg (fun v : R => v * g) hu
      _ = _ := by rw [mul_comm (d i : R) u, mul_assoc]
  rw [hm]
  exact J.mul_mem_left u (hd i)

/-- Regular equations for an ideal after localization are regular equations
on a distinguished neighborhood of the same point. -/
theorem exists_regularEquations_away_of_localizedRegularEquations [IsNoetherianRing R] (I : Ideal R) (xs : List R)
    (hJ : Ideal.ofList xs ≤ I)
    (hEq : I.map (algebraMap R L) = Ideal.ofList (xs.map (algebraMap R L)))
    (hr : IsRegular L (xs.map (algebraMap R L))) :
    ∃ s : S, let A := Localization.Away (s : R)
      IsRegular A (xs.map (algebraMap R A)) ∧
        I.map (algebraMap R A) = Ideal.ofList (xs.map (algebraMap R A)) := by
  let J := Ideal.ofList xs
  obtain ⟨s₀, hs₀⟩ := exists_idealEquality_away_of_localizedEquality S I J hJ
    (hEq.trans (Ideal.map_ofList (algebraMap R L) xs).symm)
  obtain ⟨s, hDvd, hs⟩ := exists_isRegular_away_of_isRegular S s₀ xs hr
  refine ⟨s, hs, ?_⟩
  let A := Localization.Away (s₀ : R)
  let B := Localization.Away (s : R)
  have hUnit : IsUnit (algebraMap R B (s₀ : R)) := by
    obtain ⟨d, hd⟩ := hDvd
    have hU := IsLocalization.Away.algebraMap_isUnit (S := B) (s : R)
    have hm : IsUnit (algebraMap R B ((s₀ : R) * d)) :=
      (congrArg (fun v : R => algebraMap R B v) hd) ▸ hU
    rw [map_mul] at hm
    exact (IsUnit.mul_iff.1 hm).1
  let f : A →+* B := IsLocalization.Away.lift (s₀ : R) hUnit
  have hf : f.comp (algebraMap R A) = algebraMap R B :=
    IsLocalization.Away.lift_comp (s₀ : R) hUnit
  have hm := congrArg (Ideal.map f) hs₀
  rw [Ideal.map_map, Ideal.map_map, hf, Ideal.map_ofList] at hm
  exact hm

private theorem span_ofList_eq_of_associated {A : Type*} [CommRing A]
    {xs ys : List A} (h : List.Forall₂ Associated xs ys) :
    Ideal.ofList xs = Ideal.ofList ys := by
  induction h with
  | nil => rfl
  | @cons x y xs ys hx hxs ih =>
    obtain ⟨u, rfl⟩ := hx
    rw [Ideal.ofList_cons, Ideal.ofList_cons, ih, Ideal.span_singleton_mul_right_unit u.isUnit]

private theorem isRegular_of_pointwiseAssociated {A : Type*} [CommRing A]
    {xs ys : List A} (h : List.Forall₂ Associated xs ys) (hr : IsRegular A xs) :
    IsRegular A ys := by
  refine ⟨⟨fun i hi => ?_⟩, ?_⟩
  · have hxi : i < xs.length := h.length_eq.symm ▸ hi
    have hh := hr.toIsWeaklyRegular.regular_mod_prev i hxi
    have hI := span_ofList_eq_of_associated (List.forall₂_take i h)
    rw [← hI]
    obtain ⟨u, hu⟩ := h.get hxi hi
    have hu' : ys[i] = xs[i] * (u : A) := hu.symm
    rw [hu']
    intro x y hxy
    apply hh
    let Q := A ⧸ (Ideal.ofList (xs.take i) • ⊤ : Submodule A A)
    have hc (z : Q) : (↑u⁻¹ : A) • ((xs[i] * (u : A)) • z) = xs[i] • z := by
      rw [mul_comm xs[i] (u : A), mul_smul, ← mul_smul, Units.inv_mul, one_smul]
    have he := congrArg (fun z : Q => (↑u⁻¹ : A) • z) hxy
    exact (hc x).symm.trans (he.trans (hc y))
  · rw [← span_ofList_eq_of_associated h]
    exact hr.top_ne_smul

/-- A local regular sequence generating an extended ideal can be represented by
actual equations on a distinguished neighborhood, with the same number of equations. -/
theorem exists_regularEquations_away_of_localizedRegularList [IsNoetherianRing R] (I : Ideal R) (ys : List L)
    (hGen : Ideal.ofList ys = I.map (algebraMap R L)) (hr : IsRegular L ys) :
    ∃ (s : S) (xs : List R), xs.length = ys.length ∧
      let A := Localization.Away (s : R)
      IsRegular A (xs.map (algebraMap R A)) ∧
        I.map (algebraMap R A) = Ideal.ofList (xs.map (algebraMap R A)) := by
  classical
  have hNum (i : Fin ys.length) :
      ∃ (x : I) (d : S), ys[i] * algebraMap R L d = algebraMap R L x := by
    have hi : ys[i] ∈ I.map (algebraMap R L) := by
      rw [← hGen]
      exact Ideal.subset_span (List.getElem_mem i.isLt)
    obtain ⟨⟨x, d⟩, h⟩ := (IsLocalization.mem_map_algebraMap_iff S L).1 hi
    exact ⟨x, d, h⟩
  choose x d hxd using hNum
  let xs : List R := List.ofFn (fun i => (x i : R))
  have hrel : List.Forall₂ Associated ys (xs.map (algebraMap R L)) := by
    apply List.forall₂_of_length_eq_of_get
    · simp [xs]
    · intro i hi hi'
      let j : Fin ys.length := ⟨i, hi⟩
      let u := (IsLocalization.map_units L (d j)).unit
      refine ⟨u, ?_⟩
      change ys[i] * (u : L) = (xs.map (algebraMap R L))[i]
      simpa [u, xs, j] using hxd j
  have hI : Ideal.ofList xs ≤ I := by
    apply Ideal.span_le.mpr
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact (x i).property
  obtain ⟨s, hs, he⟩ := exists_regularEquations_away_of_localizedRegularEquations S I xs hI
    (hGen.symm.trans (span_ofList_eq_of_associated hrel)) (isRegular_of_pointwiseAssociated hrel hr)
  exact ⟨s, xs, by simp [xs], hs, he⟩

end QtSelection.Algebra
