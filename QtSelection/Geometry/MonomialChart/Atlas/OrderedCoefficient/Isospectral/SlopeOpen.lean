import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.SeparatedForward

/-!
# Principal opens of the separated locus indexed by rational slopes

An ordered configuration lies in the separated open if some rational
linear projection separates the two labelled blocks at its residue field.
The corresponding principal open inverts every cross-block difference for
that projection.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.MonomialChart.Atlas

open CycleForm

universe u

variable (S : Type u) [CommRing S] [Algebra ℚ S] {n m : ℕ}

/-- The cross-block difference of the linear function `x + s*y`. -/
def orderedPencilCrossDifference (s : ℚ) (i : OrderedLabel.{u} n) (j : OrderedLabel.{u} m) :
    OrderedCoordinateRing S (n + m) :=
  orderedCrossDifference S i j false +
    algebraMap S (OrderedCoordinateRing S (n + m)) (algebraMap ℚ S s) *
      orderedCrossDifference S i j true

/-- The single equation inverted to make one slope separate both blocks. -/
def orderedPencilCrossProduct (n m : ℕ) (s : ℚ) : OrderedCoordinateRing S (n + m) :=
  ∏ ij : OrderedLabel.{u} n × OrderedLabel.{u} m, orderedPencilCrossDifference S s ij.1 ij.2

omit [Algebra ℚ S] in
/-- The first block of pairs obtained by evaluating the ordered coordinates. -/
def orderedFirstBlockBy {A : Type u} [CommRing A]
    (f : OrderedCoordinateRing S (n + m) →+* A) (i : OrderedLabel.{u} n) : A × A :=
  (f (MvPolynomial.X (⟨Fin.castAdd m i.down⟩, false)),
    f (MvPolynomial.X (⟨Fin.castAdd m i.down⟩, true)))

omit [Algebra ℚ S] in
/-- The second block of pairs obtained by evaluating the ordered coordinates. -/
def orderedSecondBlockBy {A : Type u} [CommRing A]
    (f : OrderedCoordinateRing S (n + m) →+* A) (j : OrderedLabel.{u} m) : A × A :=
  (f (MvPolynomial.X (⟨Fin.natAdd n j.down⟩, false)),
    f (MvPolynomial.X (⟨Fin.natAdd n j.down⟩, true)))

omit [Algebra ℚ S] in
private theorem map_orderedCrossDifference {A : Type u} [CommRing A]
    (f : OrderedCoordinateRing S (n + m) →+* A) (i : OrderedLabel.{u} n)
    (j : OrderedLabel.{u} m) (b : Bool) :
    f (orderedCrossDifference S i j b) =
      if b then (orderedFirstBlockBy S f i).2 - (orderedSecondBlockBy S f j).2
        else (orderedFirstBlockBy S f i).1 - (orderedSecondBlockBy S f j).1 := by
  cases b <;> simp [orderedCrossDifference, orderedFirstBlockBy, orderedSecondBlockBy]

/-- Evaluation takes the pencil cross difference to the difference of projected points. -/
theorem map_orderedPencilCrossDifference {A : Type u} [CommRing A]
    (f : OrderedCoordinateRing S (n + m) →+* A) (s : ℚ)
    (i : OrderedLabel.{u} n) (j : OrderedLabel.{u} m) :
    f (orderedPencilCrossDifference S s i j) =
      pencilValue (f (algebraMap S (OrderedCoordinateRing S (n + m)) (algebraMap ℚ S s)))
        (orderedFirstBlockBy S f i) -
      pencilValue (f (algebraMap S (OrderedCoordinateRing S (n + m)) (algebraMap ℚ S s)))
        (orderedSecondBlockBy S f j) := by
  simp only [orderedPencilCrossDifference, map_add, map_mul, map_orderedCrossDifference,
    Bool.false_eq_true, ↓reduceIte, pencilValue]
  ring

/-- An affine ordered configuration is in the slope localization exactly when
every cross-block projected difference is a unit. -/
theorem isUnit_map_orderedPencilCrossProduct_iff {A : Type u} [CommRing A]
    (f : OrderedCoordinateRing S (n + m) →+* A) (s : ℚ) :
    IsUnit (f (orderedPencilCrossProduct S n m s)) ↔
      ∀ (i : OrderedLabel.{u} n) (j : OrderedLabel.{u} m),
        IsUnit (f (orderedPencilCrossDifference S s i j)) := by
  rw [orderedPencilCrossProduct, map_prod]
  constructor
  · intro h i j
    let d : OrderedLabel.{u} n × OrderedLabel.{u} m → A :=
      fun ij ↦ f (orderedPencilCrossDifference S s ij.1 ij.2)
    have hDiv : d (i, j) ∣ ∏ ij, d ij := Finset.dvd_prod_of_mem d (Finset.mem_univ (i, j))
    exact isUnit_of_dvd_unit hDiv h
  · intro h
    exact Finset.prod_induction _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one
      (fun ij _ ↦ h ij.1 ij.2)

/-- A fixed separating slope gives a principal open inside the separated locus. -/
theorem basicOpen_orderedPencilCrossProduct_le (s : ℚ) :
    (PrimeSpectrum.basicOpen (orderedPencilCrossProduct S n m s) :
      (orderedPointSpace S (n + m)).Opens) ≤ orderedBlocksSeparatedOpen S n m := by
  intro x hx
  let y : orderedPointSpace S (n + m) := x
  change orderedPencilCrossProduct S n m s ∉ y.asIdeal at hx
  exact (mem_orderedBlocksSeparatedOpen_iff S y).mpr (by
    intro i j
    by_cases hX : orderedCrossDifference S i j false ∈ y.asIdeal
    · right
      intro hY
      have hDiff : orderedPencilCrossDifference S s i j ∈ y.asIdeal :=
        y.asIdeal.add_mem hX (y.asIdeal.mul_mem_left _ hY)
      apply hx
      exact Ideal.mem_of_dvd y.asIdeal (Finset.dvd_prod_of_mem
        (fun ij : OrderedLabel.{u} n × OrderedLabel.{u} m ↦
          orderedPencilCrossDifference S s ij.1 ij.2) (Finset.mem_univ (i, j))) hDiff
    · exact Or.inl hX)

/-- The ordered separated open is covered by the principal opens obtained
by inverting the cross-block differences for rational slopes. -/
theorem orderedBlocksSeparatedOpen_eq_iSup_pencil (n m : ℕ) :
    orderedBlocksSeparatedOpen S n m =
      ⨆ s : ℚ, (PrimeSpectrum.basicOpen (orderedPencilCrossProduct S n m s) :
        (orderedPointSpace S (n + m)).Opens) := by
  refine le_antisymm ?_ (iSup_le (basicOpen_orderedPencilCrossProduct_le S))
  intro x hx
  let R := OrderedCoordinateRing S (n + m)
  let y : PrimeSpectrum R := x
  let K := y.asIdeal.ResidueField
  let f : R →+* K := algebraMap R K
  let a : ℚ →+* K := f.comp ((algebraMap S R).comp (algebraMap ℚ S))
  let p : OrderedLabel.{u} n → K × K := orderedFirstBlockBy S f
  let q : OrderedLabel.{u} m → K × K := orderedSecondBlockBy S f
  have hSep : ∀ i j, p i ≠ q j := by
    intro i j he
    have hZero (b : Bool) : f (orderedCrossDifference S i j b) = 0 := by
      rw [map_orderedCrossDifference]
      cases b
      · exact sub_eq_zero.mpr (congrArg Prod.fst he)
      · exact sub_eq_zero.mpr (congrArg Prod.snd he)
    exact ((mem_orderedBlocksSeparatedOpen_iff S x).mp hx i j).elim
      (fun h ↦ h (Ideal.algebraMap_residueField_eq_zero (I := y.asIdeal) |>.mp (hZero false)))
      (fun h ↦ h (Ideal.algebraMap_residueField_eq_zero (I := y.asIdeal) |>.mp (hZero true)))
  obtain ⟨s, hs⟩ := exists_separating_pencil_image a a.injective
    ((orderedCycle_disjoint_iff_crossSeparated p q).mpr hSep)
  have hD (i : OrderedLabel.{u} n) (j : OrderedLabel.{u} m) :
      f (orderedPencilCrossDifference S s i j) ≠ 0 := by
    rw [map_orderedPencilCrossDifference]
    exact sub_ne_zero.mpr (hs (p i) (Multiset.mem_map.mpr ⟨i, by simp, rfl⟩)
      (q j) (Multiset.mem_map.mpr ⟨j, by simp, rfl⟩))
  apply le_iSup (fun r : ℚ ↦ (PrimeSpectrum.basicOpen (orderedPencilCrossProduct S n m r) :
    (orderedPointSpace S (n + m)).Opens)) s
  change orderedPencilCrossProduct S n m s ∉ y.asIdeal
  intro h
  have hz : f (orderedPencilCrossProduct S n m s) = 0 := Ideal.algebraMap_residueField_eq_zero.mpr h
  rw [orderedPencilCrossProduct, map_prod] at hz
  exact (Finset.prod_ne_zero_iff.mpr (fun ij _ ↦ hD ij.1 ij.2)) hz

/-- The principal ordered slope locus pulled back to the isospectral scheme. -/
abbrev isospectralSlopeOpen (h : 0 < n + m) (s : ℚ) : (isospectralHilbertScheme S h).Opens :=
  isospectralToOrderedPoints S h ⁻¹ᵁ PrimeSpectrum.basicOpen (orderedPencilCrossProduct S n m s)

/-- Every separated isospectral point is in a rational slope open. -/
theorem isospectralBlocksSeparatedOpen_eq_iSup_slopeOpen (h : 0 < n + m) :
    isospectralBlocksSeparatedOpen S h = ⨆ s : ℚ, isospectralSlopeOpen S h s := by
  change isospectralToOrderedPoints S h ⁻¹ᵁ orderedBlocksSeparatedOpen S n m = _
  exact (congrArg (isospectralToOrderedPoints S h ⁻¹ᵁ ·)
    (orderedBlocksSeparatedOpen_eq_iSup_pencil S n m)).trans
      ((isospectralToOrderedPoints S h).preimage_iSup fun s ↦
        PrimeSpectrum.basicOpen (orderedPencilCrossProduct S n m s))

/-- On any affine scheme mapping into a slope open, all the projected differences are units. -/
theorem isUnit_orderedPencilCrossDifference_of_mem_slopeOpen {A : Type u} [CommRing A]
    (h : 0 < n + m) (s : ℚ) (z : Spec (CommRingCat.of A) ⟶ isospectralHilbertScheme S h)
    (hz : ∀ x, z x ∈ isospectralSlopeOpen S h s)
    (i : OrderedLabel.{u} n) (j : OrderedLabel.{u} m) :
    IsUnit ((Spec.preimage (z ≫ isospectralToOrderedPoints S h)).hom
      (orderedPencilCrossDifference S s i j)) := by
  let g := Spec.preimage (z ≫ isospectralToOrderedPoints S h)
  let r := orderedPencilCrossProduct S n m s
  apply (isUnit_map_orderedPencilCrossProduct_iff S g.hom s).mp _ i j
  change IsUnit (g r)
  by_contra hn
  obtain ⟨I, hI, hle⟩ := Ideal.exists_le_maximal _ (mt Ideal.span_singleton_eq_top.mp hn)
  let x : PrimeSpectrum A := ⟨I, hI.isPrime⟩
  have hx : (Spec.map g) x ∈ PrimeSpectrum.basicOpen r := by
    change x ∈ Spec.map g ⁻¹ᵁ PrimeSpectrum.basicOpen r
    rw [Spec.map_preimage]
    exact hz x
  change g r ∉ I at hx
  exact hx (hle (Ideal.subset_span (Set.mem_singleton _)))

end QtSelection.Geometry.MonomialChart.Atlas
