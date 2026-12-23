import QtSelection.Geometry.Polygraph.InitialCommonSections
import QtSelection.Geometry.Polygraph.InitialPolynomialQuotient

/-!
# Arrangement ideals in the first common-basis quotient
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

variable (R : Type*) [CommRing R] (ι : Type*)

local notation "B" => OrderedRing R ι
local notation "Blarge" => OrderedRing R (Unit ⊕ ι)

private def orderedInclusion : B →ₐ[R] Blarge :=
  rename fun z : ι × Bool ↦ (Sum.inr z.1, z.2)

private def polynomialInclusion : Polynomial B →ₐ[R] Blarge where
  toRingHom := Polynomial.eval₂RingHom (orderedInclusion R ι).toRingHom (X (Sum.inl (), true))
  commutes' a := by
    change Polynomial.eval₂RingHom (orderedInclusion R ι).toRingHom (X (Sum.inl (), true))
      (Polynomial.C (algebraMap R B a)) = algebraMap R Blarge a
    simp

@[simp] private theorem polynomialInclusion_C (r : B) :
    polynomialInclusion R ι (Polynomial.C r) = orderedInclusion R ι r :=
  Polynomial.eval₂_C _ _

@[simp] private theorem polynomialInclusion_X :
    polynomialInclusion R ι Polynomial.X = X (Sum.inl (), true) :=
  Polynomial.eval₂_X _ _

private def orderedCut : Blarge →ₐ[R] Polynomial B :=
  aeval fun
    | (.inl _, false) => 0
    | (.inl _, true) => Polynomial.X
    | (.inr i, b) => Polynomial.C (X (i, b))

private theorem orderedCut_comp_orderedInclusion :
    (orderedCut R ι).comp (orderedInclusion R ι) = IsScalarTower.toAlgHom R B (Polynomial B) := by
  apply MvPolynomial.algHom_ext
  rintro ⟨i, b⟩
  simp [orderedCut, orderedInclusion]

private theorem polynomialInclusion_injective :
    Function.Injective (polynomialInclusion R ι) := by
  have h : (orderedCut R ι).toRingHom.comp (polynomialInclusion R ι).toRingHom = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro a
      change orderedCut R ι (polynomialInclusion R ι (Polynomial.C a)) = Polynomial.C a
      rw [polynomialInclusion_C]
      exact DFunLike.congr_fun (orderedCut_comp_orderedInclusion R ι) a
    · change orderedCut R ι (polynomialInclusion R ι Polynomial.X) = Polynomial.X
      rw [polynomialInclusion_X]
      simp [orderedCut]
  intro a b e
  have ha : orderedCut R ι (polynomialInclusion R ι a) = a := DFunLike.congr_fun h a
  have hb : orderedCut R ι (polynomialInclusion R ι b) = b := DFunLike.congr_fun h b
  exact ha.symm.trans ((congrArg (orderedCut R ι) e).trans hb)

private theorem polynomialInclusion_eq_zero_iff (p : Polynomial B) :
    polynomialInclusion R ι p = 0 ↔ p = 0 :=
  ⟨fun h ↦ polynomialInclusion_injective R ι (h.trans (map_zero _).symm),
    fun h ↦ h.symm ▸ map_zero (polynomialInclusion R ι)⟩

variable (κ : Type*) [DecidableEq ι] [Fintype κ]
  (m : ℕ) (original : Finset ι) (added : Finset κ)

local notation "A" => CoordinateRing R (Unit ⊕ ι) κ
local notation "W" => CoordinateRing R ι κ
local notation "q" => Ideal.Quotient.mk (relations R (Unit ⊕ ι) κ)
local notation "o" => (Sum.inl () : Unit ⊕ ι)
local notation "incl" => (Function.Embedding.inr : ι ↪ Unit ⊕ ι)
local notation "largeOriginal" => insert o (original.map incl)
local notation "LargeSection" =>
  CommonArrangementSection m 1 largeOriginal {o} added Finset.univ
local notation "SmallSection" => ArrangementSection ι κ (m - 1) original added
local notation "J" => initialArrangementIdeal R ι κ
local notation "I" => arrangementIdeal R ι κ (m - 1) original added

/-- The map out of the large polygraph that quotients by the initial
arrangement and expresses the result in the smaller polygraph coordinates. -/
def initialArrangementPolynomialMap : A →ₐ[R] Polynomial W :=
  (initialArrangementQuotientEquivPolynomial R ι κ).toAlgHom.comp (Ideal.Quotient.mkₐ R J)

theorem initialArrangementPolynomialMap_surjective :
    Function.Surjective (initialArrangementPolynomialMap R ι κ) :=
  (initialArrangementQuotientEquivPolynomial R ι κ).surjective.comp Ideal.Quotient.mk_surjective

private theorem commonInitialSection_eval (s : LargeSection) (v : SmallSection)
    (hf : s.val.1.val.1 = Sum.inr ∘ v.val.1)
    (hT : s.val.1.val.2 ∪ s.val.2.val.2 = insert o (v.val.2.map incl)) :
    commonArrangementSectionEval m 1 largeOriginal {o} added Finset.univ R s =
      (polynomialInclusion R ι).comp
        ((Polynomial.mapAlgHom (arrangementSectionEval R ι κ v)).comp
          (initialArrangementPolynomialMap R ι κ)) := by
  let π := Ideal.Quotient.mkₐ R (relations R (Unit ⊕ ι) κ)
  suffices he : (commonArrangementSectionEval m 1 largeOriginal {o} added Finset.univ R s).comp π =
      ((polynomialInclusion R ι).comp
        ((Polynomial.mapAlgHom (arrangementSectionEval R ι κ v)).comp
          (initialArrangementPolynomialMap R ι κ))).comp π by
    apply DFunLike.ext
    intro a
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact DFunLike.congr_fun he p
  apply MvPolynomial.algHom_ext
  intro z
  change eraseHorizontal R (Unit ⊕ ι) (s.val.1.val.2 ∪ s.val.2.val.2)
      (sectionEval R (Unit ⊕ ι) κ s.val.1.val.1 (X z)) =
    polynomialInclusion R ι (Polynomial.map (arrangementSectionEval R ι κ v).toRingHom
      (initialArrangementQuotientEquivPolynomial R ι κ (Ideal.Quotient.mk J (q (X z)))))
  rw [hf, hT]
  have hInside (i : ι) :
      Sum.inr i ∈ insert o (v.val.2.map incl) ↔ i ∈ v.val.2 := by
    simp [Finset.mem_map]
  rcases z with ⟨u | i, b⟩ | ⟨j, b⟩
  · cases u
    cases b <;> simp
  · rw [sectionEval_original, initialArrangementQuotientEquivPolynomial_X_inside,
      Polynomial.map_C, polynomialInclusion_C]
    change eraseHorizontal R (Unit ⊕ ι) (insert o (v.val.2.map incl)) (X (Sum.inr i, b)) =
      orderedInclusion R ι
        (eraseHorizontal R ι v.val.2 (restrict R ι κ v.val.1 (originalCoordinates R ι κ (X (i, b)))))
    have h := DFunLike.congr_fun (restrict_originalCoordinates R ι κ v.val.1) (X (i, b))
    change restrict R ι κ v.val.1 (originalCoordinates R ι κ (X (i, b))) = X (i, b) at h
    rw [h]
    cases b
    · by_cases hc : i ∈ v.val.2 <;> simp [hInside, orderedInclusion, hc]
    · simp [orderedInclusion]
  · rw [sectionEval_additional, initialArrangementQuotientEquivPolynomial_X_additional,
      Polynomial.map_C, polynomialInclusion_C]
    change eraseHorizontal R (Unit ⊕ ι) (insert o (v.val.2.map incl))
        (X (Sum.inr (v.val.1 j), b)) =
      orderedInclusion R ι
        (eraseHorizontal R ι v.val.2 (sectionEval R ι κ v.val.1 (X (.inr (j, b)))))
    rw [sectionEval_additional]
    cases b
    · by_cases hc : v.val.1 j ∈ v.val.2 <;> simp [hInside, orderedInclusion, hc]
    · simp [orderedInclusion]

/-- The reduced common arrangement in the initial quotient is the polynomial
extension of the smaller arrangement ideal. -/
theorem comap_initialArrangementPolynomialMap_map_arrangementIdeal :
    (Ideal.map Polynomial.C I).comap (initialArrangementPolynomialMap R ι κ).toRingHom =
      commonArrangementIdeal m 1 largeOriginal {o} added Finset.univ R := by
  ext a
  change initialArrangementPolynomialMap R ι κ a ∈ Ideal.map Polynomial.C I ↔ _
  rw [Ideal.mem_map_C_iff]
  simp only [mem_arrangementIdeal_iff, commonArrangementIdeal, Ideal.mem_iInf, RingHom.mem_ker,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  have hEval (s : LargeSection) (v : SmallSection)
      (hf : s.val.1.val.1 = Sum.inr ∘ v.val.1)
      (hT : s.val.1.val.2 ∪ s.val.2.val.2 = insert o (v.val.2.map incl)) :
      commonArrangementSectionEval m 1 largeOriginal {o} added Finset.univ R s a = 0 ↔
        ∀ n : ℕ, arrangementSectionEval R ι κ v
          ((initialArrangementPolynomialMap R ι κ a).coeff n) = 0 := by
    rw [commonInitialSection_eval R ι κ m original added s v hf hT]
    change polynomialInclusion R ι (Polynomial.map (arrangementSectionEval R ι κ v).toRingHom
      (initialArrangementPolynomialMap R ι κ a)) = 0 ↔ _
    rw [polynomialInclusion_eq_zero_iff, Polynomial.ext_iff]
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero]
    rfl
  constructor
  · intro h s
    obtain ⟨v, hf, hT⟩ := commonInitialSections_exists_smaller m original added s
    exact (hEval s v hf hT).mpr (fun n ↦ h n v)
  · intro h n v
    obtain ⟨s, hf, hT⟩ := commonInitialSections_exists_larger m original added v
    exact (hEval s v hf hT).mp (h s) n

theorem map_initialArrangementPolynomialMap_commonArrangementIdeal :
    (commonArrangementIdeal m 1 largeOriginal {o} added Finset.univ R).map
      (initialArrangementPolynomialMap R ι κ).toRingHom = Ideal.map Polynomial.C I := by
  rw [← comap_initialArrangementPolynomialMap_map_arrangementIdeal R ι κ m original added]
  let φ := (initialArrangementPolynomialMap R ι κ).toRingHom
  exact Ideal.map_comap_of_surjective φ
    (show Function.Surjective φ from initialArrangementPolynomialMap_surjective R ι κ) _

end QtSelection.Geometry.Polygraph
