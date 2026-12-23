import QtSelection.Geometry.Character.ModifiedNormalization

/-!
# Uniqueness of normalized modified Macdonald coordinates

After removing the plethystic denominator, the two support conditions in
monomial coordinates constrain the Macdonald expansion from opposite sides
of the dominance order. The one-letter normalization then fixes its scalar.
-/

noncomputable section

open scoped TauCeti.DominanceOrder

namespace QtSelection.Geometry.Character

open QtSelection.Macdonald PartitionDivision.Macdonald YoungDiagram

variable {N d : ℕ}

private abbrev V (N d : ℕ) := TauCeti.symmetricHomogeneousSubmodule (Fin N) QTField d

private theorem span_Iic_eq_of_lower_triangular (m p : d.Partition → V N d)
    (h : ∀ i, p i - m i ∈ Submodule.span QTField (m '' Set.Iio i)) (i : d.Partition) :
    Submodule.span QTField (m '' Set.Iic i) = Submodule.span QTField (p '' Set.Iic i) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    have hp : p j ∈ Submodule.span QTField (p '' Set.Iic i) :=
      Submodule.subset_span ⟨j, hj, rfl⟩
    have hsub : Set.Iio j ⊆ Set.Iic i := fun _ hk ↦
      Set.mem_Iic.mpr (le_trans (le_of_lt (Set.mem_Iio.mp hk)) (Set.mem_Iic.mp hj))
    have hlower : p j - m j ∈ Submodule.span QTField (p '' Set.Iio j) :=
      QtSelection.span_Iio_le_of_triangular m p h j (h j)
    have hd : p j - m j ∈ Submodule.span QTField (p '' Set.Iic i) :=
      Submodule.span_mono (Set.image_mono hsub) hlower
    change m j ∈ Submodule.span QTField (p '' Set.Iic i)
    have hrepr : m j = p j + (-1 : QTField) • (p j - m j) := by
      apply Subtype.ext
      simp only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sub]
      rw [neg_one_smul QTField, ← sub_eq_add_neg, sub_sub_cancel]
    rw [hrepr]
    exact Submodule.add_mem _ hp (Submodule.smul_mem _ _ hd)
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    have hm : m j ∈ Submodule.span QTField (m '' Set.Iic i) :=
      Submodule.subset_span ⟨j, hj, rfl⟩
    have hsub : Set.Iio j ⊆ Set.Iic i := fun _ hk ↦
      Set.mem_Iic.mpr (le_trans (le_of_lt (Set.mem_Iio.mp hk)) (Set.mem_Iic.mp hj))
    have hd : p j - m j ∈ Submodule.span QTField (m '' Set.Iic i) :=
      Submodule.span_mono (Set.image_mono hsub) (h j)
    change p j ∈ Submodule.span QTField (m '' Set.Iic i)
    rw [← sub_add_cancel (p j) (m j)]
    exact (Submodule.span QTField (m '' Set.Iic i)).add_mem hd hm

private theorem repr_genericOmega_conjugate (h : d ≤ N) (x : V N d) (p : d.Partition) :
    (stableSwappedMacdonaldPBasis h).repr (genericOmega h x) p.conjugate =
      KernelJet.genericPairing N d (stableMacdonaldPBasis h p) (stableMacdonaldPBasis h p) *
        (stableMacdonaldPBasis h).repr x p := by
  classical
  let b := stableMacdonaldPBasis h
  let b' := stableSwappedMacdonaldPBasis h
  let c := KernelJet.genericPairing N d (b p) (b p)
  let f := (b'.coord p.conjugate).comp (genericOmega h)
  have hf : f = c • b.coord p := by
    apply b.ext
    intro r
    change b'.repr (genericOmega h (b r)) p.conjugate = c • b.repr (b r) p
    rw [genericOmega_stableMacdonaldP, map_smul, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
      Module.Basis.repr_self_apply, Module.Basis.repr_self_apply]
    by_cases hr : p = r
    · subst r
      simp [b, c]
    · have hr' : r.conjugate ≠ p.conjugate := by
        intro he
        apply hr
        simpa only [Nat.Partition.conjugate_conjugate] using congrArg Nat.Partition.conjugate he.symm
      simp [Ne.symm hr, hr']
  exact DFunLike.congr_fun hf x

/-- A vector bounded above in dominance, whose Macdonald involution is bounded
above by the conjugate partition, is a multiple of the corresponding monic vector. -/
theorem exists_smul_stableMacdonaldP_of_two_lower_spans (h : d ≤ N) (p : d.Partition) (x : V N d)
    (hx : x ∈ Submodule.span QTField (stableMonomialBasis QTField h '' Set.Iic p))
    (hy : genericOmega h x ∈
      Submodule.span QTField (stableMonomialBasis QTField h '' Set.Iic p.conjugate)) :
    ∃ c : QTField, x = c • stableMacdonaldPBasis h p := by
  classical
  let b := stableMacdonaldPBasis h
  let b' := stableSwappedMacdonaldPBasis h
  have hx' : x ∈ Submodule.span QTField (b '' Set.Iic p) :=
    span_Iic_eq_of_lower_triangular _ _ (stableMacdonaldPBasis_sub_mem_span_lower h) p ▸ hx
  have hy' : genericOmega h x ∈ Submodule.span QTField (b' '' Set.Iic p.conjugate) :=
    span_Iic_eq_of_lower_triangular _ _ (Macdonald.stableSwappedMacdonaldPBasis_sub_mem_span_lower h) p.conjugate ▸ hy
  have hs (r : d.Partition) (hr : b.repr x r ≠ 0) : r = p := by
    have hle : r ≤ p := b.mem_span_image.mp hx' (Finsupp.mem_support_iff.mpr hr)
    have hsc : b'.repr (genericOmega h x) r.conjugate ≠ 0 := by
      rw [repr_genericOmega_conjugate]
      exact mul_ne_zero (stableMacdonaldPBasis_pairing_self_ne_zero h r) hr
    have hge : r.conjugate ≤ p.conjugate := b'.mem_span_image.mp hy' (Finsupp.mem_support_iff.mpr hsc)
    have hD : TauCeti.Dominates p.conjugate r.conjugate := hge
    exact le_antisymm hle (TauCeti.conjugate_dominates_conjugate_iff.mp hD)
  refine ⟨b.repr x p, b.repr.injective ?_⟩
  ext r
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self_apply]
  by_cases hr : r = p
  · subst r
    simp
  · have hz : b.repr x r = 0 := not_not.mp (fun hc ↦ hr (hs r hc))
    simp [hz, Ne.symm hr]

/-- Power-sum coefficient factor for multiplication of an alphabet by `1-u`. -/
def plethysticMultiplyWeight (u : QTField) (p : d.Partition) : QTField :=
  (p.parts.map (fun r ↦ 1 - u ^ r)).prod

/-- Realize the power-sum coordinates after multiplication of the alphabet by `1-u`. -/
def plethysticMultiplyVector (N : ℕ) (u : QTField) (a : d.Partition → QTField) : V N d :=
  powerSumVectorExpansion N fun p ↦ plethysticMultiplyWeight u p * a p

theorem repr_plethysticMultiplyVector (h : d ≤ N) (u : QTField) (a : d.Partition → QTField)
    (p : d.Partition) :
    (genericPowerSumBasis N d h).repr (plethysticMultiplyVector N u a) p =
      plethysticMultiplyWeight u p * a p := by
  classical
  let b := genericPowerSumBasis N d h
  calc
    _ = b.repr (∑ r, (plethysticMultiplyWeight u r * a r) • b r) p := by
      simp only [b, plethysticMultiplyVector, powerSumVectorExpansion, genericPowerSumBasis_apply]
    _ = _ := by simp [Module.Basis.repr_self, Finsupp.single_apply]

private theorem plethysticMultiplyWeight_t_ne_zero (p : d.Partition) :
    plethysticMultiplyWeight tParameter p ≠ 0 := by
  unfold plethysticMultiplyWeight
  apply Multiset.prod_ne_zero
  intro h
  obtain ⟨r, hr, hz⟩ := Multiset.mem_map.mp h
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (p.parts_pos hr).ne'
  exact one_sub_tParameter_pow_ne_zero s hz

private theorem plethysticMultiplyVector_t_injective (h : d ≤ N) :
    Function.Injective (plethysticMultiplyVector (d := d) N tParameter) := by
  intro a b he
  funext p
  have hz := congrArg (fun x ↦ (genericPowerSumBasis N d h).repr x p) he
  rw [repr_plethysticMultiplyVector, repr_plethysticMultiplyVector] at hz
  exact mul_left_cancel₀ (plethysticMultiplyWeight_t_ne_zero p) hz

private def integralScalar (p : d.Partition) : QTField :=
  (tParameter⁻¹) ^ diagramNStatistic (ofPartition p) * diagramLowerProduct (ofPartition p)

private theorem plethysticMultiplyVector_t_modified (h : d ≤ N) (p : d.Partition) :
    plethysticMultiplyVector N tParameter (modifiedMacdonaldCoords h p) =
      integralScalar p • stableMacdonaldPBasis h p := by
  apply (genericPowerSumBasis N d h).repr.injective
  ext r
  rw [repr_plethysticMultiplyVector, map_smul, Finsupp.smul_apply, smul_eq_mul, stableMacdonaldPBasis_eq_vector]
  have hcancel : plethysticMultiplyWeight tParameter r *
      (r.parts.map (plethysticCycleScale tParameter)).prod = 1 := by
    unfold plethysticCycleScale
    rw [Multiset.prod_map_inv]
    exact mul_inv_cancel₀ (plethysticMultiplyWeight_t_ne_zero r)
  change plethysticMultiplyWeight tParameter r *
      (integralScalar p * ((r.parts.map (plethysticCycleScale tParameter)).prod *
        stableMacdonaldPowerCoords h p r)) = integralScalar p * stableMacdonaldPowerCoords h p r
  calc
    _ = (plethysticMultiplyWeight tParameter r * (r.parts.map (plethysticCycleScale tParameter)).prod) *
      (integralScalar p * stableMacdonaldPowerCoords h p r) := by ring
    _ = _ := by rw [hcancel, one_mul]

/-- The two lower spans after removing the plethystic scaling, together with
the one-letter specialization, determine the modified Macdonald coordinates. -/
theorem eq_modifiedMacdonaldCoords_of_two_lower_spans (h : d ≤ N) (p : d.Partition)
    (a : d.Partition → QTField) (ha : ∑ r, a r = 1)
    (hx : plethysticMultiplyVector N tParameter a ∈
      Submodule.span QTField (stableMonomialBasis QTField h '' Set.Iic p))
    (hy : genericOmega h (plethysticMultiplyVector N tParameter a) ∈
      Submodule.span QTField (stableMonomialBasis QTField h '' Set.Iic p.conjugate)) :
    a = modifiedMacdonaldCoords h p := by
  obtain ⟨c, hc⟩ := exists_smul_stableMacdonaldP_of_two_lower_spans h p _ hx hy
  have hs : integralScalar p ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (inv_ne_zero tParameter_ne_zero)) (diagramLowerProduct_ne_zero _)
  let k := c / integralScalar p
  have hk : k * integralScalar p = c := div_mul_cancel₀ c hs
  have he : a = fun r ↦ k * modifiedMacdonaldCoords h p r := by
    apply plethysticMultiplyVector_t_injective h
    rw [hc]
    symm
    calc
      _ = k • plethysticMultiplyVector N tParameter (modifiedMacdonaldCoords h p) := by
        simp only [plethysticMultiplyVector, powerSumVectorExpansion, Finset.smul_sum, smul_smul]
        apply Finset.sum_congr rfl
        intro r _
        rw [mul_left_comm]
      _ = _ := by rw [plethysticMultiplyVector_t_modified, smul_smul, hk]
  have hk1 : k = 1 := by
    rw [he, ← Finset.mul_sum, sum_modifiedMacdonaldCoords_eq_one, mul_one] at ha
    exact ha
  rw [he, hk1]
  funext r
  rw [one_mul]

end QtSelection.Geometry.Character
