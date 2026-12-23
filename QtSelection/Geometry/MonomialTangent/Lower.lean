import QtSelection.Geometry.MonomialTangent.Presentation
import QtSelection.Geometry.MonomialTangent.ArrowValues

/-!
# Lower degrees of the tangent module at a monomial diagram

For degree `(-j,l)`, the image of a row generator has at most one standard
monomial. Its coefficient is the reading at that row.
-/

noncomputable section

namespace QtSelection.Geometry.MonomialTangent

open MvPolynomial

variable (k : Type*) [CommRing k] (μ : YoungDiagram) (j l : ℕ)

local notation "A" => MvPolynomial (Fin 2) k
local notation "I" => diagramIdeal k μ
local notation "Q" => A ⧸ I
local notation "T" => I →ₗ[A] Q

/-- The possible bidegree of the lower image of row `i`, in row-column order. -/
def lowerTarget (μ : YoungDiagram) (j l i : ℕ) : ℕ × ℕ :=
  (i + l, μ.rowLen i - j)

theorem lowerTarget_mem {μ : YoungDiagram} {j l i : ℕ} (h : Eligible μ j l i) :
    lowerTarget μ j l i ∈ μ :=
  YoungDiagram.mem_iff_lt_rowLen.mpr h.2

/-- The lower homogeneous sector on the row generators of the monomial ideal. -/
def lowerSector : Submodule k T where
  carrier := {φ | ∀ (i : GeneratorRow μ) (c : StandardCell μ),
    μ.rowLen i < j ∨ c.val ≠ lowerTarget μ j l i →
      quotientCoefficients k μ (φ (rowGenerator k μ i)) c = 0}
  zero_mem' := by intro i c _; simp
  add_mem' {φ ψ} hφ hψ := by
    intro i c hc
    change quotientCoefficients k μ ((φ + ψ) (rowGenerator k μ i)) c = 0
    simp [hφ i c hc, hψ i c hc]
  smul_mem' r φ hφ := by
    intro i c hc
    change quotientCoefficients k μ ((r • φ) (rowGenerator k μ i)) c = 0
    simp [hφ i c hc]

/-- Read the possible standard coefficient. All ineligible rows are assigned zero. -/
def rowReading (φ : T) (i : ℕ) : k :=
  if h : Eligible μ j l i then
    quotientCoefficients k μ
      (φ (rowGenerator k μ ⟨i, Nat.lt_succ_of_lt h.lt_height⟩))
      ⟨lowerTarget μ j l i, lowerTarget_mem h⟩
  else 0

theorem rowReading_of_not_eligible (φ : T) {i : ℕ} (h : ¬ Eligible μ j l i) :
    rowReading k μ j l φ i = 0 := by
  simp [rowReading, h]

@[simp] theorem rowReading_add (φ ψ : T) (i : ℕ) :
    rowReading k μ j l (φ + ψ) i = rowReading k μ j l φ i + rowReading k μ j l ψ i := by
  by_cases h : Eligible μ j l i <;> simp [rowReading, h]

@[simp] theorem rowReading_smul (r : k) (φ : T) (i : ℕ) :
    rowReading k μ j l (r • φ) i = r • rowReading k μ j l φ i := by
  by_cases h : Eligible μ j l i <;> simp [rowReading, h]

/-- A lower-sector map sends each row generator to its reading times the shifted monomial. -/
theorem lowerSector_image_eq_monomial {φ : T} (hφ : φ ∈ lowerSector k μ j l)
    (i : GeneratorRow μ) :
    φ (rowGenerator k μ i) = Ideal.Quotient.mk I
      (monomial (cellExponent (lowerTarget μ j l i)) (rowReading k μ j l φ i)) := by
  apply (quotientCoefficients k μ).injective
  funext c
  rw [quotientCoefficients_monomial]
  by_cases hc : c.val = lowerTarget μ j l i
  · have hv : lowerTarget μ j l i ∈ μ := hc ▸ c.prop
    rw [ite_eq_left (congrArg cellExponent hc.symm)]
    by_cases hj : j ≤ μ.rowLen i
    · have he : Eligible μ j l i := ⟨hj, YoungDiagram.mem_iff_lt_rowLen.mp hv⟩
      have hcell : c = (⟨lowerTarget μ j l i, lowerTarget_mem he⟩ : StandardCell μ) :=
        Subtype.ext hc
      rw [hcell]
      rcases i with ⟨row, hi⟩
      simp [rowReading, he]
    · exact (hφ i c (Or.inl (Nat.lt_of_not_ge hj))).trans
        (rowReading_of_not_eligible k μ j l φ (fun h => hj h.1)).symm
  · have hne : cellExponent (lowerTarget μ j l i) ≠ cellExponent c.val :=
      fun he => hc ((cellExponent_injective he).symm)
    rw [ite_eq_right hne]
    exact hφ i c (Or.inr hc)

/-- A map with the stated monomial images belongs to the lower sector
when its readings vanish on ineligible rows. -/
theorem mem_lowerSector_of_images (φ : T) (readings : ℕ → k)
    (hzero : ∀ i, ¬ Eligible μ j l i → readings i = 0)
    (himages : ∀ i : GeneratorRow μ, φ (rowGenerator k μ i) =
      Ideal.Quotient.mk I (monomial (cellExponent (lowerTarget μ j l i)) (readings i))) :
    φ ∈ lowerSector k μ j l := by
  intro i c hc
  rw [himages, quotientCoefficients_monomial]
  rcases hc with hj | hc
  · have hz := hzero i (fun h => Nat.not_le_of_lt hj h.1)
    simp [hz]
  · have hne : cellExponent (lowerTarget μ j l i) ≠ cellExponent c.val :=
      fun he => hc ((cellExponent_injective he).symm)
    rw [ite_eq_right hne]

/-- The readings of a lower-sector map obey the adjacent row constraints. -/
def readLowerHom : lowerSector k μ j l →ₗ[k] readingSubmodule k μ j l where
  toFun φ := ⟨rowReading k μ j l φ.val, fun _ => rowReading_of_not_eligible k μ j l φ.val,
    fun i h => by
      let r : Fin (μ.colLen 0) := ⟨i, h.eligible.lt_height⟩
      have hrel := rowValues_compatible k μ φ.val r
      change (X (1 : Fin 2) : A) • φ.val (rowGenerator k μ r.castSucc) =
        (X (0 : Fin 2) : A) ^ (μ.rowLen r.castSucc - μ.rowLen r.succ) •
          φ.val (rowGenerator k μ r.succ) at hrel
      rw [lowerSector_image_eq_monomial k μ j l φ.prop,
        lowerSector_image_eq_monomial k μ j l φ.prop] at hrel
      exact (adjacent_arrowValue_iff k μ j l (rowReading k μ j l φ.val)
        (fun _ => rowReading_of_not_eligible k μ j l φ.val) i).mp hrel h⟩
  map_add' φ ψ := by
    apply Subtype.ext
    funext i
    exact rowReading_add k μ j l φ.val ψ.val i
  map_smul' c φ := by
    apply Subtype.ext
    funext i
    exact rowReading_smul k μ j l c φ.val i

/-- A lower-sector map is determined by its readings and every consistent family is realized. -/
def lowerSectorEquivReadings [IsDomain k] :
    lowerSector k μ j l ≃ₗ[k] readingSubmodule k μ j l :=
  LinearEquiv.ofBijective (readLowerHom k μ j l) <| by
    constructor
    · intro φ ψ he
      apply Subtype.ext
      apply hom_ext_rows k μ
      intro i
      rw [lowerSector_image_eq_monomial k μ j l φ.prop,
        lowerSector_image_eq_monomial k μ j l ψ.prop]
      have h := congrArg (fun f : readingSubmodule k μ j l => f.val i) he
      exact congrArg (fun r => Ideal.Quotient.mk I (monomial
        (cellExponent (lowerTarget μ j l i)) r)) h
    · intro f
      let values : GeneratorRow μ → Q := fun i => arrowValue k μ j l f.val i
      have hcompatible : CompatibleRows k μ values := fun i =>
        (adjacent_arrowValue_iff k μ j l f.val
          (fun _ => reading_zero_off_eligible k f) i.val).mpr (fun h => reading_eq_next k f h)
      let φ := extendRows k μ values hcompatible
      have himages (i : GeneratorRow μ) : φ (rowGenerator k μ i) = values i :=
        extendRows_rowGenerator k μ values hcompatible i
      have hsector : φ ∈ lowerSector k μ j l :=
        mem_lowerSector_of_images k μ j l φ f.val (fun _ => reading_zero_off_eligible k f) himages
      refine ⟨⟨φ, hsector⟩, ?_⟩
      apply Subtype.ext
      funext i
      change rowReading k μ j l φ i = f.val i
      by_cases he : Eligible μ j l i
      · rw [rowReading, dite_eq_left he, himages]
        exact arrowValue_at_target k μ j l f.val i he
      · rw [rowReading_of_not_eligible k μ j l φ he, reading_zero_off_eligible k f he]

/-- Independent coordinates on the lower sector are indexed by the sites. -/
def lowerSectorEquivSites [IsDomain k] :
    lowerSector k μ j l ≃ₗ[k] ({i // Site μ j l i} → k) :=
  (lowerSectorEquivReadings k μ j l).trans (readingsEquivSites k μ j l)

/-- The row readings in a lower sector agree along every link. -/
theorem lowerSector_reading_eq_next (φ : lowerSector k μ j l) (i : ℕ) (hi : Link μ j l i) :
    rowReading k μ j l φ.val i = rowReading k μ j l φ.val (i + 1) :=
  reading_eq_next k (readLowerHom k μ j l φ) hi

/-- The dimension of the degree `(-j,l)` sector equals its hook multiplicity. -/
theorem finrank_lowerSector (K : Type*) [Field K] (μ : YoungDiagram) (j l : ℕ) (hj : 0 < j) :
    Module.finrank K (lowerSector K μ j l) = hookMultiplicity μ (j - 1) l := by
  rw [(lowerSectorEquivReadings K μ j l).finrank_eq, finrank_readings K μ j l hj]

end QtSelection.Geometry.MonomialTangent
