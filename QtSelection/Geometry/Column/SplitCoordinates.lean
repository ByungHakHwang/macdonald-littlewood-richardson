import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Polynomial.Div

/-!
# Splitting coordinates with distinct roots

If each coordinate satisfies the same split equation and the differences
of its roots are units, the quotients obtained by choosing a root for
each coordinate jointly detect equality.
-/

open scoped Polynomial

namespace QtSelection.Geometry.Column

variable {A σ ι : Type*} [CommRing A]

/-- The equations placing each coordinate at its assigned root. -/
def assignmentIdeal (x : σ → A) (z : ι → A) (assign : σ → ι) : Ideal A :=
  ⨆ i, Ideal.span {x i - z (assign i)}

@[simp]
theorem assignmentIdeal_mk_x (x : σ → A) (z : ι → A) (assign : σ → ι) (i : σ) :
    Ideal.Quotient.mk (assignmentIdeal x z assign) (x i) =
      Ideal.Quotient.mk (assignmentIdeal x z assign) (z (assign i)) := by
  rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  exact le_iSup (fun j ↦ Ideal.span {x j - z (assign j)}) i (Ideal.subset_span (by simp))

private theorem exists_coordinate_weights [Fintype ι]
    (x : A) (z : ι → A) (hx : ∏ j, (x - z j) = 0)
    (hz : ∀ {j k}, j ≠ k → IsUnit (z j - z k)) :
    ∃ e : ι → A, (∑ j, e j) = 1 ∧ ∀ j, e j * (x - z j) = 0 := by
  classical
  let J (j : ι) : Ideal A := Ideal.span {x - z j}
  have hcoprime : Pairwise (fun j k ↦ IsCoprime (J j) (J k)) := by
    intro j k hjk
    apply Ideal.isCoprime_iff_sup_eq.mpr
    apply (J j ⊔ J k).eq_top_of_isUnit_mem _ (hz hjk)
    have hj : x - z j ∈ J j ⊔ J k :=
      (le_sup_left : J j ≤ J j ⊔ J k) (Ideal.subset_span (by simp))
    have hk : x - z k ∈ J j ⊔ J k :=
      (le_sup_right : J k ≤ J j ⊔ J k) (Ideal.subset_span (by simp))
    simpa only [sub_sub_sub_cancel_left] using (J j ⊔ J k).sub_mem hk hj
  have hInf : (⨅ j, J j) = ⊥ := by
    calc
      (⨅ j, J j) = ∏ j, J j := by
        symm
        simpa using Ideal.prod_eq_iInf_of_pairwise_isCoprime
          (hcoprime.set_pairwise (Finset.univ : Finset ι))
      _ = ⊥ := by
        rw [show (∏ j, J j) = Ideal.span {∏ j, (x - z j)}
          from Ideal.prod_span_singleton Finset.univ (fun j ↦ x - z j), hx]
        exact Ideal.span_zero
  let q : A →+* ∀ j, A ⧸ J j := RingHom.pi fun j ↦ Ideal.Quotient.mk (J j)
  have hInj : Function.Injective q :=
    (RingHom.injective_iff_ker_eq_bot q).mpr ((Ideal.ker_Pi_Quotient_mk J).trans hInf)
  have hSurj : Function.Surjective q :=
    (Ideal.quotientInfToPiQuotient_surj hcoprime).comp
      (Ideal.Quotient.mk_surjective (I := ⨅ j, J j))
  choose e he using fun (j : ι) ↦ hSurj (fun k ↦ if k = j then (1 : A ⧸ J k) else 0)
  have he' (j k : ι) : Ideal.Quotient.mk (J k) (e j) = if k = j then 1 else 0 :=
    congrFun (he j) k
  refine ⟨e, ?_, ?_⟩
  · apply hInj
    ext k
    change Ideal.Quotient.mk (J k) (∑ j, e j) = Ideal.Quotient.mk (J k) 1
    simp [he']
  · intro j
    apply hInj
    ext k
    change Ideal.Quotient.mk (J k) (e j * (x - z j)) = Ideal.Quotient.mk (J k) 0
    rw [map_mul, map_zero, he']
    by_cases hkj : k = j
    · subst k
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (show x - z j ∈ J j from
        Ideal.subset_span (by simp)), mul_zero]
    · rw [ite_eq_right hkj, zero_mul]

/-- The coordinate assignment quotients have zero common kernel. -/
theorem iInf_assignmentIdeal_eq_bot [Fintype σ] [Fintype ι]
    (x : σ → A) (z : ι → A) (hx : ∀ i, ∏ j, (x i - z j) = 0)
    (hz : ∀ {j k}, j ≠ k → IsUnit (z j - z k)) :
    (⨅ assign : σ → ι, assignmentIdeal x z assign) = ⊥ := by
  classical
  choose e hsum hkill using fun i ↦ exists_coordinate_weights (x i) z (hx i) hz
  let w (assign : σ → ι) : A := ∏ i, e i (assign i)
  have hw : (∑ assign, w assign) = 1 := by
    dsimp only [w]
    rw [← Fintype.prod_sum e]
    simp [hsum]
  have hspan (assign : σ → ι) :
      assignmentIdeal x z assign ≤ (LinearMap.mulLeft A (w assign)).ker := by
    refine iSup_le fun i ↦ Ideal.span_le.mpr ?_
    intro a ha
    obtain rfl : a = x i - z (assign i) := Set.mem_singleton_iff.mp ha
    change w assign * (x i - z (assign i)) = 0
    dsimp only [w]
    rw [← Finset.prod_erase_mul Finset.univ (fun j ↦ e j (assign j)) (Finset.mem_univ i),
      mul_assoc, hkill i (assign i), mul_zero]
  apply le_antisymm ?_ bot_le
  intro a ha
  change a = 0
  calc
    a = (∑ assign, w assign) * a := by rw [hw, one_mul]
    _ = ∑ assign, w assign * a := Finset.sum_mul _ _ _
    _ = 0 := Finset.sum_eq_zero fun assign _ ↦
      hspan assign ((Ideal.mem_iInf.mp ha) assign)

/-- The simultaneous evaluation into all assignment quotients is injective. -/
theorem assignmentQuotientMap_injective [Fintype σ] [Fintype ι]
    (x : σ → A) (z : ι → A) (hx : ∀ i, ∏ j, (x i - z j) = 0)
    (hz : ∀ {j k}, j ≠ k → IsUnit (z j - z k)) :
    Function.Injective (RingHom.pi fun assign : σ → ι ↦
      Ideal.Quotient.mk (assignmentIdeal x z assign)) := by
  apply (RingHom.injective_iff_ker_eq_bot _).mpr
  rw [Ideal.ker_Pi_Quotient_mk, iInf_assignmentIdeal_eq_bot x z hx hz]

/-- Divisibility by a monic polynomial is detected in the assignment quotients. -/
theorem dvd_of_dvd_assignmentQuotients [Fintype σ] [Fintype ι]
    (x : σ → A) (z : ι → A) (hx : ∀ i, ∏ j, (x i - z j) = 0)
    (hz : ∀ {j k}, j ≠ k → IsUnit (z j - z k))
    {p q : Polynomial A} (hp : p.Monic)
    (h : ∀ assign : σ → ι, p.map (Ideal.Quotient.mk (assignmentIdeal x z assign)) ∣
      q.map (Ideal.Quotient.mk (assignmentIdeal x z assign))) :
    p ∣ q := by
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hp]
  apply Polynomial.ext
  intro d
  apply assignmentQuotientMap_injective x z hx hz
  funext assign
  let f := Ideal.Quotient.mk (assignmentIdeal x z assign)
  change f ((q %ₘ p).coeff d) = f ((0 : Polynomial A).coeff d)
  rw [Polynomial.coeff_zero, map_zero, ← Polynomial.coeff_map, Polynomial.map_modByMonic _ hp,
    (Polynomial.modByMonic_eq_zero_iff_dvd (hp.map f)).mpr (h assign), Polynomial.coeff_zero]

end QtSelection.Geometry.Column
