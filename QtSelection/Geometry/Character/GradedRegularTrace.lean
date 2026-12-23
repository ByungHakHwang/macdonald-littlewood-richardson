import QtSelection.Geometry.Character.GradedPrincipalTrace
import Mathlib.RingTheory.Regular.RegularSequence

/-!
# Graded traces for invariant regular sequences

For a regular sequence of invariant homogeneous elements, the trace series of
the quotient is the original trace series multiplied by the product of the
degree factors of those elements.
-/

noncomputable section

open scoped Pointwise

namespace QtSelection.Geometry.Character

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
variable (P : ℕ → Submodule K A) (f : A →ₐ[K] A)
variable (hf : ∀ d, Set.MapsTo f (P d) (P d))

/-- The degreewise trace series before any equations are imposed. -/
def gradedTraceSeries : PowerSeries K :=
  PowerSeries.mk fun d ↦ LinearMap.trace K (P d) (f.toLinearMap.restrict (hf d))

private theorem gradedQuotientTraceSeries_bot (hbot : Set.MapsTo f ((⊥ : Ideal A) : Set A) ((⊥ : Ideal A) : Set A)) :
    gradedQuotientTraceSeries P f hf ⊥ hbot = gradedTraceSeries P f hf := by
  ext d
  simp only [gradedQuotientTraceSeries, gradedTraceSeries, PowerSeries.coeff_mk]
  let e := AlgEquiv.quotientBot K A
  let q : gradedQuotientPiece P (⊥ : Ideal A) d →ₗ[K] P d :=
    ((e.toLinearMap).comp (gradedQuotientPiece P (⊥ : Ideal A) d).subtype).codRestrict (P d)
      (by
        intro x
        obtain ⟨a, rfl⟩ := gradedQuotientPiece.mk_surjective P (⊥ : Ideal A) d x
        exact a.property)
  let equiv : gradedQuotientPiece P (⊥ : Ideal A) d ≃ₗ[K] P d :=
    LinearEquiv.ofBijective q
      ⟨fun _ _ h ↦ Subtype.ext (e.injective (congrArg Subtype.val h)),
        fun a ↦ ⟨gradedQuotientPiece.mk P (⊥ : Ideal A) a, Subtype.ext rfl⟩⟩
  have hint (x : gradedQuotientPiece P (⊥ : Ideal A) d) :
      equiv (gradedQuotientPieceAction P f hf ⊥ hbot d x) =
        f.toLinearMap.restrict (hf d) (equiv x) := by
    obtain ⟨a, rfl⟩ := gradedQuotientPiece.mk_surjective P (⊥ : Ideal A) d x
    rw [gradedQuotientPieceAction_mk]
    rfl
  have hconj : equiv.conj (gradedQuotientPieceAction P f hf ⊥ hbot d) =
      f.toLinearMap.restrict (hf d) := by
    apply LinearMap.ext
    intro a
    change equiv (gradedQuotientPieceAction P f hf ⊥ hbot d (equiv.symm a)) =
      f.toLinearMap.restrict (hf d) a
    rw [hint, equiv.apply_symm_apply]
  rw [← hconj, LinearMap.trace_conj']

/-- If the endomorphism fixes a list of generators, it preserves the ideal they generate. -/
theorem mapsTo_idealOfList_of_fixed (L : List (ℕ × A)) (hfix : ∀ a ∈ L, f a.2 = a.2) :
    Set.MapsTo f (Ideal.ofList (L.map Prod.snd)) (Ideal.ofList (L.map Prod.snd)) := by
  change Ideal.ofList (L.map Prod.snd) ≤ (Ideal.ofList (L.map Prod.snd)).comap f.toRingHom
  apply Ideal.span_le.mpr
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  change f a.2 ∈ Ideal.ofList (L.map Prod.snd)
  rw [hfix a ha]
  exact Ideal.subset_span (List.mem_map.mpr ⟨a, ha, rfl⟩)

private theorem isHomogeneous_idealOfList [GradedAlgebra P] (L : List (ℕ × A))
    (hhom : ∀ a ∈ L, a.2 ∈ P a.1) : (Ideal.ofList (L.map Prod.snd)).IsHomogeneous P := by
  refine Ideal.homogeneous_span P _ ?_
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact ⟨a.1, hhom a ha⟩

theorem gradedQuotientTraceSeries_congr {I J : Ideal A} (hIJ : I = J)
    (hI : Set.MapsTo f I I) (hJ : Set.MapsTo f J J) :
    gradedQuotientTraceSeries P f hf I hI = gradedQuotientTraceSeries P f hf J hJ := by
  subst J
  rfl

variable [GradedAlgebra P] [∀ d, FiniteDimensional K (P d)]

/-- Imposing an invariant homogeneous weakly regular sequence multiplies the
trace series by the product of its degree factors. -/
theorem gradedQuotientTraceSeries_ofList (L : List (ℕ × A))
    (hhom : ∀ a ∈ L, a.2 ∈ P a.1) (hfix : ∀ a ∈ L, f a.2 = a.2)
    (hreg : RingTheory.Sequence.IsWeaklyRegular A (L.map Prod.snd)) :
    gradedQuotientTraceSeries P f hf (Ideal.ofList (L.map Prod.snd))
      (mapsTo_idealOfList_of_fixed f L hfix) =
      (L.map (fun a ↦ (1 - PowerSeries.X ^ a.1 : PowerSeries K))).prod *
        gradedTraceSeries P f hf := by
  induction L using List.reverseRecOn with
  | nil =>
      let hbot : Set.MapsTo f ((⊥ : Ideal A) : Set A) ((⊥ : Ideal A) : Set A) := fun x hx ↦ by
        change x ∈ (⊥ : Ideal A) at hx
        change f x ∈ (⊥ : Ideal A)
        rw [Ideal.mem_bot] at hx ⊢
        rw [hx, map_zero]
      calc
        _ = gradedQuotientTraceSeries P f hf ⊥ hbot :=
          gradedQuotientTraceSeries_congr P f hf (by simp [Ideal.ofList]) _ _
        _ = gradedTraceSeries P f hf := gradedQuotientTraceSeries_bot P f hf hbot
        _ = _ := by simp
  | append_singleton L a ih =>
      let I := Ideal.ofList (L.map Prod.snd)
      let J := I ⊔ Ideal.span ({a.2} : Set A)
      have hideal : Ideal.ofList ((L ++ [a]).map Prod.snd) = J := by
        simp [I, J, List.map_append]
      have hhL (b : ℕ × A) (hb : b ∈ L) : b.2 ∈ P b.1 :=
        hhom b (List.mem_append_left _ hb)
      have hfL (b : ℕ × A) (hb : b ∈ L) : f b.2 = b.2 :=
        hfix b (List.mem_append_left _ hb)
      have ha : a ∈ L ++ [a] := List.mem_append_right _ (List.mem_singleton_self _)
      have hsplit := (RingTheory.Sequence.isWeaklyRegular_append_iff A
        (L.map Prod.snd) [a.2]).mp (by simpa only [List.map_append, List.map_cons, List.map_nil] using hreg)
      have hreg_a : IsSMulRegular (A ⧸ I) a.2 := by
        have h := (RingTheory.Sequence.isWeaklyRegular_singleton_iff
          (A ⧸ (I • (⊤ : Submodule A A))) a.2).mp hsplit.2
        rwa [Ideal.smul_eq_mul, Ideal.mul_top] at h
      have hInvJ : Set.MapsTo f J J := hideal ▸ mapsTo_idealOfList_of_fixed f (L ++ [a]) hfix
      have hInvI : Set.MapsTo f I I := mapsTo_idealOfList_of_fixed f L hfL
      calc
        _ = gradedQuotientTraceSeries P f hf J hInvJ :=
          gradedQuotientTraceSeries_congr P f hf hideal _ _
        _ = (1 - PowerSeries.X ^ a.1) * gradedQuotientTraceSeries P f hf I hInvI :=
          gradedQuotientTraceSeries_sup_span_singleton P f hf (hhom a ha)
            (isHomogeneous_idealOfList P L hhL) hInvI hInvJ (hfix a ha) hreg_a
        _ = _ := by
          rw [ih hhL hfL hsplit.1]
          simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append,
            List.prod_cons, List.prod_nil, mul_one, mul_assoc, mul_left_comm]

end QtSelection.Geometry.Character
