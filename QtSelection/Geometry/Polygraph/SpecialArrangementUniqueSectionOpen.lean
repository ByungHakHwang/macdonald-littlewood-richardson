import QtSelection.Geometry.Polygraph.SpecialArrangementSingleSection
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Exact partial elimination on the unique-assignment open

The one-section identity lifts to the local polygraph ring at a prime
lying on only one assignment component. An isolating product annihilates
all other restrictions and becomes a unit in the local ring.
-/

noncomputable section


namespace QtSelection.Geometry.Polygraph

variable (R : Type*) [CommRing R] (ι κ : Type*) [DecidableEq ι]

local notation "A" => CoordinateRing R ι κ
local notation "A₀" => CoordinateRing R ι Empty

local instance emptyAssignmentUnique : Unique (Empty → ι) :=
  ⟨⟨fun e ↦ e.elim⟩, fun _ ↦ funext fun e ↦ e.elim⟩

private def restrictToGround (f : κ → ι) : A →ₐ[R] A₀ :=
  (originalCoordinates R ι Empty).comp (restrict R ι κ f)

private def restoreFromGround : A₀ →ₐ[R] A :=
  (originalCoordinates R ι κ).comp (restrict R ι Empty default)

omit [DecidableEq ι] in
private theorem restrict_restoreFromGround (g : κ → ι) (u : A₀) :
    restrict R ι κ g (restoreFromGround R ι κ u) = restrict R ι Empty default u :=
  DFunLike.congr_fun (restrict_originalCoordinates R ι κ g) _

omit [DecidableEq ι] in
private theorem restrict_restrictToGround (g : κ → ι) (g₀ : Empty → ι) (a : A) :
    restrict R ι Empty g₀ (restrictToGround R ι κ g a) = restrict R ι κ g a :=
  DFunLike.congr_fun (restrict_originalCoordinates R ι Empty g₀) _

private theorem specialArrangementEval_restoreFromGround (g : κ → ι) (j : ι)
    (p : Polynomial A₀) :
    specialArrangementEval R ι κ g j (p.map (restoreFromGround R ι κ).toRingHom) =
      specialArrangementEval R ι Empty default j p := by
  change (p.map (restoreFromGround R ι κ).toRingHom).eval₂ _ _ = p.eval₂ _ _
  rw [Polynomial.eval₂_map]
  congr 1
  apply RingHom.ext
  intro u
  change eraseHorizontal R ι {j} (restrict R ι κ g (restoreFromGround R ι κ u)) =
    eraseHorizontal R ι {j} (restrict R ι Empty default u)
  rw [restrict_restoreFromGround]

private theorem restrictToGround_mem_arrangementIdeal (f : κ → ι) {m : ℕ}
    {original : Finset ι} {added : Finset κ} {a : A}
    (ha : a ∈ arrangementIdeal R ι κ m original added) :
    restrictToGround R ι κ f a ∈ arrangementIdeal R ι Empty m (original \ added.image f) ∅ := by
  apply (mem_arrangementIdeal_iff R ι Empty m _ ∅ _).mpr
  intro s
  let t : ArrangementSection ι κ m original added := ⟨(f, s.val.2),
    s.property.1.trans Finset.sdiff_subset,
    Finset.disjoint_left.mpr fun i hi hi' ↦ (Finset.mem_sdiff.mp (s.property.1 hi)).2 hi',
    s.property.2.2⟩
  have h := (mem_arrangementIdeal_iff R ι κ m original added _).mp ha t
  change eraseHorizontal R ι s.val.2
    (restrict R ι Empty s.val.1 (restrictToGround R ι κ f a)) = 0
  rw [restrict_restrictToGround]
  exact h

/-- Multiplication by a function supported on one assignment component
lifts arrangement functions to bounded leading coefficients globally. -/
theorem mul_mem_specialArrangement_partialEliminationIdeal_of_supported [IsDomain R]
    (f : κ → ι) (z : A) (hz : ∀ g : κ → ι, g ≠ f → restrict R ι κ g z = 0)
    {m : ℕ} {original : Finset ι} {added : Finset κ} {a : A}
    (ha : a ∈ arrangementIdeal R ι κ m original added) :
    z * a ∈ partialEliminationIdeal (specialArrangementIdeal R ι κ original added) m := by
  cases m with
  | zero =>
    have h : a = 0 := Ideal.mem_bot.mp (arrangementIdeal_zero R ι κ original added ▸ ha)
    simp [h]
  | succ d =>
    let T := original \ added.image f
    have h₀ := restrictToGround_mem_arrangementIdeal R ι κ f ha
    rw [← specialArrangement_partialEliminationIdeal_eq_singleSection R ι Empty (d + 1) T] at h₀
    obtain ⟨p, hp, hd, hcoeff⟩ := mem_partialEliminationIdeal_succ.mp h₀
    let u := restoreFromGround R ι κ
    let q := Polynomial.C z * p.map u.toRingHom
    apply mem_partialEliminationIdeal_succ.mpr
    refine ⟨q, ?_, (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_map_le.trans hd), ?_⟩
    · apply (mem_specialArrangementIdeal_iff R ι κ original added _).mpr
      intro s
      change specialArrangementEval R ι κ s.val.1 s.val.2
        (Polynomial.C z * p.map u.toRingHom) = 0
      rw [map_mul]
      by_cases hs : s.val.1 = f
      · let s₀ : SpecialArrangementSection ι Empty T ∅ :=
          ⟨(default, s.val.2), Finset.mem_sdiff.mpr
            ⟨s.property.1, by simpa only [hs] using s.property.2⟩, by simp⟩
        have hp' := (mem_specialArrangementIdeal_iff R ι Empty T ∅ _).mp hp s₀
        change specialArrangementEval R ι Empty default s.val.2 p = 0 at hp'
        rw [specialArrangementEval_restoreFromGround R ι κ s.val.1 s.val.2 p, hp', mul_zero]
      · have h := hz s.val.1 hs
        have he : specialArrangementEval R ι κ s.val.1 s.val.2 (Polynomial.C z) = 0 := by
          change (Polynomial.C z).eval₂ ((eraseHorizontal R ι {s.val.2}).comp
            (restrict R ι κ s.val.1)).toRingHom _ = 0
          rw [Polynomial.eval₂_C]
          change eraseHorizontal R ι {s.val.2} (restrict R ι κ s.val.1 z) = 0
          rw [h, map_zero]
        rw [he, zero_mul]
    · change (Polynomial.C z * p.map u.toRingHom).coeff d = z * a
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, hcoeff]
      apply toSections_injective R ι κ
      funext g
      change restrict R ι κ g (z * u (restrictToGround R ι κ f a)) = restrict R ι κ g (z * a)
      rw [map_mul, map_mul]
      by_cases hg : g = f
      · subst g
        rw [restrict_restoreFromGround, restrict_restrictToGround]
      · rw [hz g hg, zero_mul, zero_mul]

omit [DecidableEq ι] in
/-- Isolate the chosen assignment by a function outside a prime missing every other section. -/
theorem exists_supported_outside_prime [Finite ι] [Finite κ]
    (p : Ideal A) [p.IsPrime] (f : κ → ι)
    (h : ∀ g : κ → ι, g ≠ f → ¬ RingHom.ker (restrict R ι κ g).toRingHom ≤ p) :
    ∃ z : A, z ∉ p ∧ ∀ g : κ → ι, g ≠ f → restrict R ι κ g z = 0 := by
  classical
  let I := {g : κ → ι // g ≠ f}
  let _ : Fintype I := Fintype.ofFinite I
  have hw (g : I) : ∃ a : A, restrict R ι κ g.val a = 0 ∧ a ∉ p :=
    IsConcreteLE.not_le_iff_exists.mp (h g.val g.property)
  choose w hw₀ hwP using hw
  refine ⟨∏ g : I, w g, ?_, ?_⟩
  · exact Submonoid.prod_mem p.primeCompl fun g _ ↦ hwP g
  · intro g hg
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨g, hg⟩ : I)) (hw₀ ⟨g, hg⟩)

/-- The restriction of Haiman's partial elimination and arrangement ideals
at a prime on the unique-assignment open is the same. -/
theorem specialArrangement_partialEliminationIdeal_atPrime_eq_of_uniqueSection
    [IsDomain R] [Finite ι] [Finite κ] (p : Ideal A) [p.IsPrime] (f : κ → ι)
    (h : ∀ g : κ → ι, g ≠ f → ¬ RingHom.ker (restrict R ι κ g).toRingHom ≤ p)
    (m : ℕ) (original : Finset ι) (added : Finset κ) :
    (partialEliminationIdeal (specialArrangementIdeal R ι κ original added) m).map
        (algebraMap A (Localization.AtPrime p)) =
      (arrangementIdeal R ι κ m original added).map (algebraMap A (Localization.AtPrime p)) := by
  apply le_antisymm (Ideal.map_mono (specialArrangement_partialEliminationIdeal_le R ι κ m original added))
  obtain ⟨z, hzp, hz⟩ := exists_supported_outside_prime R ι κ p f h
  let S := Localization.AtPrime p
  let φ := algebraMap A S
  have hzUnit : IsUnit (φ z) := IsLocalization.map_units S (⟨z, hzp⟩ : p.primeCompl)
  apply Ideal.map_le_iff_le_comap.mpr
  intro a ha
  change φ a ∈ (partialEliminationIdeal (specialArrangementIdeal R ι κ original added) m).map φ
  apply (Ideal.unit_mul_mem_iff_mem _ hzUnit).mp
  rw [← map_mul]
  apply Ideal.mem_map_of_mem
  exact mul_mem_specialArrangement_partialEliminationIdeal_of_supported R ι κ f z hz ha

omit [DecidableEq ι] in
/-- Every prime of a finite polygraph contains the kernel of some assignment section. -/
theorem exists_sectionAtPrime [Finite ι] [Finite κ] (p : Ideal A) [p.IsPrime] :
    ∃ f : κ → ι, RingHom.ker (restrict R ι κ f).toRingHom ≤ p := by
  classical
  let _ : Fintype (κ → ι) := Fintype.ofFinite _
  by_contra! h
  have hw (g : κ → ι) : ∃ a : A, restrict R ι κ g a = 0 ∧ a ∉ p :=
    IsConcreteLE.not_le_iff_exists.mp (h g)
  choose w hw₀ hwP using hw
  have hz : (∏ g, w g) = 0 := by
    apply toSections_injective R ι κ
    funext g
    change restrict R ι κ g (∏ g', w g') = restrict R ι κ g 0
    rw [map_prod, map_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ g) (hw₀ g)
  have hn : (∏ g, w g) ∉ p := Submonoid.prod_mem p.primeCompl fun g _ ↦ hwP g
  exact hn (hz.symm ▸ p.zero_mem)

omit [DecidableEq ι] in
/-- A prime with pairwise distinct original points lies on a unique assignment section. -/
theorem exists_uniqueSectionAtPrime_of_distinctOriginal
    [Finite ι] [Finite κ] (p : Ideal A) [p.IsPrime]
    (hDistinct : ∀ i j : ι, i ≠ j → ∃ b : Bool,
      originalCoordinates R ι κ (MvPolynomial.X (i, b) - MvPolynomial.X (j, b)) ∉ p) :
    ∃ f : κ → ι, RingHom.ker (restrict R ι κ f).toRingHom ≤ p ∧
      ∀ g : κ → ι, g ≠ f → ¬ RingHom.ker (restrict R ι κ g).toRingHom ≤ p := by
  obtain ⟨f, hf⟩ := exists_sectionAtPrime R ι κ p
  refine ⟨f, hf, ?_⟩
  intro g hg hgp
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (Ne.symm hg)
  obtain ⟨b, hb⟩ := hDistinct (f i) (g i) hi
  let u := Ideal.Quotient.mk (relations R ι κ) (MvPolynomial.X (.inr (i, b)))
  let v (j : ι) := originalCoordinates R ι κ (MvPolynomial.X (j, b))
  have hmem (h : κ → ι) : u - v (h i) ∈ RingHom.ker (restrict R ι κ h).toRingHom := by
    change restrict R ι κ h (u - v (h i)) = 0
    rw [map_sub]
    have hv : restrict R ι κ h (v (h i)) = MvPolynomial.X (h i, b) :=
      DFunLike.congr_fun (restrict_originalCoordinates R ι κ h) _
    rw [hv]
    simp [u]
  apply hb
  have hEq : originalCoordinates R ι κ (MvPolynomial.X (f i, b) - MvPolynomial.X (g i, b)) =
      (u - v (g i)) - (u - v (f i)) := by
    rw [map_sub]
    change v (f i) - v (g i) = _
    ring
  rw [hEq]
  exact p.sub_mem (hgp (hmem g)) (hf (hmem f))

/-- On the locus where every pair of original points is separated by a
horizontal or vertical coordinate, all partial elimination ideals are the
arrangement ideals in the local polygraph ring. -/
theorem specialArrangement_partialEliminationIdeal_atPrime_eq_of_distinctOriginal
    [IsDomain R] [Finite ι] [Finite κ] (p : Ideal A) [p.IsPrime]
    (hDistinct : ∀ i j : ι, i ≠ j → ∃ b : Bool,
      originalCoordinates R ι κ (MvPolynomial.X (i, b) - MvPolynomial.X (j, b)) ∉ p)
    (m : ℕ) (original : Finset ι) (added : Finset κ) :
    (partialEliminationIdeal (specialArrangementIdeal R ι κ original added) m).map
        (algebraMap A (Localization.AtPrime p)) =
      (arrangementIdeal R ι κ m original added).map (algebraMap A (Localization.AtPrime p)) := by
  obtain ⟨f, _, hf⟩ := exists_uniqueSectionAtPrime_of_distinctOriginal R ι κ p hDistinct
  exact specialArrangement_partialEliminationIdeal_atPrime_eq_of_uniqueSection R ι κ p f hf m original added

end QtSelection.Geometry.Polygraph
