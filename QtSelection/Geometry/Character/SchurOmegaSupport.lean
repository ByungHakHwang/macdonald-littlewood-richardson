import QtSelection.Macdonald.Duality.PQ
import QtSelection.Geometry.Character.ClassicalOmegaComplete
import PartitionDivision.TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.HsymmPart

/-!
# Upper Schur support and lower monomial support

The signed power-sum involution exchanges the complete and elementary
products. Kostka triangularity and elementary monomial triangularity give
the corresponding equality of dominance-filtered spans.
-/

noncomputable section

open scoped TauCeti.DominanceOrder

namespace QtSelection.Geometry.Character

open MvPolynomial QtSelection.Macdonald PartitionDivision.Macdonald

variable {N d : ℕ}

private abbrev V (N d : ℕ) := TauCeti.symmetricHomogeneousSubmodule (Fin N) QTField d

/-- The Schur basis indexed by all partitions of the degree. -/
def stableSchurBasis (h : d ≤ N) : Module.Basis d.Partition QTField (V N d) :=
  (TauCeti.schurPolyBasis (Fin N) QTField d).reindex (unrestrictedPartitions N d h)

@[simp]
theorem coe_stableSchurBasis (h : d ≤ N) (p : d.Partition) :
    (stableSchurBasis h p : MvPolynomial (Fin N) QTField) = TauCeti.schurPoly (Fin N) QTField p := by
  rw [stableSchurBasis, Module.Basis.reindex_apply, TauCeti.coe_schurPolyBasis]
  rfl

/-- The span of Schur polynomials whose indices dominate the given partition. -/
def upperSchurSpan (h : d ≤ N) (p : d.Partition) : Submodule QTField (V N d) :=
  Submodule.span QTField (stableSchurBasis h '' Set.Ici p)

private theorem span_Iic_eq_of_unitriangular {ι M : Type*} [Preorder ι] [WellFoundedLT ι]
    [AddCommGroup M] [Module QTField M] (b f : ι → M)
    (h : ∀ i, f i - b i ∈ Submodule.span QTField (b '' Set.Iio i)) (p : ι) :
    Submodule.span QTField (f '' Set.Iic p) = Submodule.span QTField (b '' Set.Iic p) := by
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨i, hi, rfl⟩
    change f i ∈ Submodule.span QTField (b '' Set.Iic p)
    have hsub : Set.Iio i ⊆ Set.Iic p := fun _ hj ↦ (le_of_lt hj).trans hi
    have hdiff := Submodule.span_mono (Set.image_mono hsub) (h i)
    have hb : b i ∈ Submodule.span QTField (b '' Set.Iic p) :=
      Submodule.subset_span ⟨i, hi, rfl⟩
    simpa only [sub_add_cancel] using Submodule.add_mem _ hdiff hb
  · rintro _ ⟨i, hi, rfl⟩
    change b i ∈ Submodule.span QTField (f '' Set.Iic p)
    have hsub : Set.Iio i ⊆ Set.Iic p := fun _ hj ↦ (le_of_lt hj).trans hi
    have hdiff := (span_Iio_le_of_triangular b f h i) (h i)
    have hdiff' := Submodule.span_mono (Set.image_mono hsub) hdiff
    have hf : f i ∈ Submodule.span QTField (f '' Set.Iic p) :=
      Submodule.subset_span ⟨i, hi, rfl⟩
    simpa only [sub_sub_cancel] using Submodule.sub_mem _ hf hdiff'

private theorem complete_sub_schur_mem_strictUpper (h : d ≤ N) (c : d.Partition → V N d)
    (hc : ∀ q, (c q : MvPolynomial (Fin N) QTField) = hsymmPart (Fin N) QTField q)
    (p : d.Partition) :
    c p - stableSchurBasis h p ∈ Submodule.span QTField (stableSchurBasis h '' Set.Ioi p) := by
  classical
  let s := stableSchurBasis h
  let f (q : d.Partition) := (TauCeti.kostkaNumber q p : QTField) • s q
  have hSum : c p = ∑ q, f q := by
    apply Subtype.ext
    simpa only [hc, Submodule.coe_sum, Submodule.coe_smul, f, s, coe_stableSchurBasis] using
      TauCeti.hsymmPart_eq_sum_kostkaNumber_smul_schurPoly (R := QTField) (Fin N) p
  have hSplit := (Finset.sum_erase_add Finset.univ f (Finset.mem_univ p)).symm
  rw [hSum, hSplit]
  have hDiag : f p = s p := by simp [f, TauCeti.kostkaNumber_self]
  rw [hDiag]
  let z : V N d := ∑ x ∈ Finset.univ.erase p, f x
  change z + s p - s p ∈ _
  have hcancel : z + s p - s p = z := add_sub_cancel_right z (s p)
  rw [hcancel]
  apply Submodule.sum_mem
  intro q hq
  by_cases hz : TauCeti.kostkaNumber q p = 0
  · simp [f, hz]
  · have hdom := TauCeti.dominates_of_kostkaNumber_ne_zero hz
    have hpq : p < q := lt_of_le_of_ne hdom (Finset.ne_of_mem_erase hq).symm
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, hpq, rfl⟩)

private theorem completeSpan_eq_upperSchurSpan (h : d ≤ N) (c : d.Partition → V N d)
    (hc : ∀ q, (c q : MvPolynomial (Fin N) QTField) = hsymmPart (Fin N) QTField q)
    (p : d.Partition) :
    Submodule.span QTField (c '' Set.Ici p) = upperSchurSpan h p := by
  let b : (d.Partition)ᵒᵈ → V N d := fun i ↦ stableSchurBasis h (OrderDual.ofDual i)
  let f : (d.Partition)ᵒᵈ → V N d := fun i ↦ c (OrderDual.ofDual i)
  have htri (i : (d.Partition)ᵒᵈ) : f i - b i ∈ Submodule.span QTField (b '' Set.Iio i) := by
    change c (OrderDual.ofDual i) - stableSchurBasis h (OrderDual.ofDual i) ∈
      Submodule.span QTField (stableSchurBasis h '' Set.Ioi (OrderDual.ofDual i))
    exact complete_sub_schur_mem_strictUpper h c hc (OrderDual.ofDual i)
  exact span_Iic_eq_of_unitriangular b f htri (OrderDual.toDual p)

private theorem elementary_sub_monomial_mem_strictLower (h : d ≤ N) (e : d.Partition → V N d)
    (he : ∀ q, (e q : MvPolynomial (Fin N) QTField) = esymmPart (Fin N) QTField q.conjugate)
    (p : d.Partition) :
    e p - stableMonomialBasis QTField h p ∈
      Submodule.span QTField (stableMonomialBasis QTField h '' Set.Iio p) := by
  classical
  let m := stableMonomialBasis QTField h
  apply m.mem_span_image.mpr
  intro q hq
  change q < p
  by_contra hcmp
  apply Finsupp.mem_support_iff.mp hq
  have hcoeff : m.repr (e p) q =
      (esymmPart (Fin N) QTField p.conjugate).coeff
        (partitionVectorFinsupp (partitionIndex N q)) := by
    have hsym := (TauCeti.mem_symmetricHomogeneousSubmodule.mp (e p).2).1
    change (stableMonomialBasis QTField h).repr (e p) q = _
    rw [stableMonomialBasis, Module.Basis.repr_reindex_apply, TauCeti.msymmBasis_repr_apply,
      coeff_partWeight_fin hsym, he]
    rfl
  have hdiff : m.repr (e p - m p) = m.repr (e p) - m.repr (m p) := map_sub m.repr (e p) (m p)
  change m.repr (e p - m p) q = 0
  rw [hdiff, Finsupp.sub_apply, hcoeff, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases hEq : q = p
  · subst q
    have hm := coeff_esymmPart_conjugate (K := QTField) h p.conjugate
    rw [Nat.Partition.conjugate_conjugate] at hm
    rw [hm, ite_eq_left rfl, sub_self]
  · have hNo : ¬ TauCeti.Dominates p.conjugate.conjugate q := by
      rw [Nat.Partition.conjugate_conjugate]
      exact fun hd ↦ hcmp (lt_of_le_of_ne hd hEq)
    rw [coeff_esymmPart_eq_zero_of_not_dominates h p.conjugate q hNo,
      ite_eq_right (Ne.symm hEq), sub_zero]

private theorem map_upperSchurSpan_eq_lowerMonomialSpan (h : d ≤ N)
    (ω : V N d →ₗ[QTField] V N d) (c : d.Partition → V N d)
    (hc : ∀ q, (c q : MvPolynomial (Fin N) QTField) = hsymmPart (Fin N) QTField q)
    (he : ∀ q, (ω (c q) : MvPolynomial (Fin N) QTField) = esymmPart (Fin N) QTField q)
    (p : d.Partition) :
    (upperSchurSpan h p).map ω =
      Submodule.span QTField (stableMonomialBasis QTField h '' Set.Iic p.conjugate) := by
  let e (q : d.Partition) := ω (c q.conjugate)
  have hElem :
      Submodule.span QTField (e '' Set.Iic p.conjugate) =
        Submodule.span QTField (stableMonomialBasis QTField h '' Set.Iic p.conjugate) :=
    span_Iic_eq_of_unitriangular (stableMonomialBasis QTField h) e
      (elementary_sub_monomial_mem_strictLower h e (fun q ↦ he q.conjugate)) p.conjugate
  rw [← completeSpan_eq_upperSchurSpan h c hc, Submodule.map_span, Set.image_image, ← hElem]
  congr 1
  ext y
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hd : TauCeti.Dominates q p := hq
    exact ⟨q.conjugate, hd.conjugate, by simp [e]⟩
  · rintro ⟨q, hq, rfl⟩
    have hd : TauCeti.Dominates p.conjugate q := hq
    have hd' : TauCeti.Dominates q.conjugate p := by
      simpa only [Nat.Partition.conjugate_conjugate] using hd.conjugate
    exact ⟨q.conjugate, hd', rfl⟩

private theorem sign_product_mul_self (s : Multiset ℕ) :
    (s.map (fun r ↦ (-1 : QTField) ^ (r - 1))).prod *
      (s.map (fun r ↦ (-1 : QTField) ^ (r - 1))).prod = 1 := by
  rw [← Multiset.prod_map_mul]
  simp [← mul_pow]

private theorem signedPowerSumMap_injective (h : d ≤ N) (ω : V N d →ₗ[QTField] V N d)
    (hω : ∀ p, ω (genericPowerSumBasis N d h p) =
      (p.parts.map (fun r ↦ (-1 : QTField) ^ (r - 1))).prod • genericPowerSumBasis N d h p) :
    Function.Injective ω := by
  have hinv : ω.comp ω = LinearMap.id := by
    apply (genericPowerSumBasis N d h).ext
    intro p
    rw [LinearMap.comp_apply, hω, map_smul, hω, smul_smul, sign_product_mul_self, one_smul,
      LinearMap.id_apply]
  have hl : Function.LeftInverse ω ω := fun x ↦ DFunLike.congr_fun hinv x
  exact hl.injective

private theorem mem_lowerMonomialSpan_iff_of_complete_elementary (h : d ≤ N)
    (ω : V N d →ₗ[QTField] V N d)
    (hω : ∀ p, ω (genericPowerSumBasis N d h p) =
      (p.parts.map (fun r ↦ (-1 : QTField) ^ (r - 1))).prod • genericPowerSumBasis N d h p)
    (c : d.Partition → V N d)
    (hc : ∀ q, (c q : MvPolynomial (Fin N) QTField) = hsymmPart (Fin N) QTField q)
    (he : ∀ q, (ω (c q) : MvPolynomial (Fin N) QTField) = esymmPart (Fin N) QTField q)
    (p : d.Partition) (x : V N d) :
    ω x ∈ Submodule.span QTField (stableMonomialBasis QTField h '' Set.Iic p.conjugate) ↔
      x ∈ upperSchurSpan h p := by
  rw [← map_upperSchurSpan_eq_lowerMonomialSpan h ω c hc he p, Submodule.mem_map]
  exact ⟨fun ⟨y, hy, hxy⟩ ↦ signedPowerSumMap_injective h ω hω hxy ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩


/-- A signed power-sum map sends upper Schur support to lower monomial support
for the conjugate shape, and detects that support. -/
theorem signedPowerSumMap_mem_lowerMonomialSpan_iff (h : d ≤ N)
    (ω : V N d →ₗ[QTField] V N d)
    (hω : ∀ p, ω (genericPowerSumBasis N d h p) =
      (p.parts.map (fun r ↦ (-1 : QTField) ^ (r - 1))).prod • genericPowerSumBasis N d h p)
    (p : d.Partition) (x : V N d) :
    ω x ∈ Submodule.span QTField (stableMonomialBasis QTField h '' Set.Iic p.conjugate) ↔
      x ∈ upperSchurSpan h p :=
  mem_lowerMonomialSpan_iff_of_complete_elementary h ω hω (completeVector h)
    (coe_completeVector h) (coe_signedPowerSumMap_completeVector h ω hω) p x

end QtSelection.Geometry.Character
