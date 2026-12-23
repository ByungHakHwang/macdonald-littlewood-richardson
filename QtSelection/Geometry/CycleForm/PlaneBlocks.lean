import QtSelection.Geometry.CycleForm.AffinePlaneBlocks
import QtSelection.Geometry.CycleForm.BlockAllocation
import QtSelection.Geometry.CycleForm.DisjointUnion
import QtSelection.Geometry.CycleForm.Split
import QtSelection.Geometry.CycleForm.Support

/-!
# Splitting a finite plane quotient by a disjoint ordered cycle

A pencil separating the two blocks gives coprime annihilators. They define
two complementary quotient algebras. Their cycles have the required support
by the residue character test, and conservation of the cycle recovers the
multiplicities in each block.
-/

noncomputable section

namespace QtSelection.Geometry.CycleForm

open QuadraticChart MvPolynomial

variable {K : Type*} [Field K]

private abbrev Q (I : Ideal (Plane (R := K))) := Plane (R := K) ⧸ I

private abbrev qx (I : Ideal (Plane (R := K))) : Q I := Ideal.Quotient.mk I (X .x)

private abbrev qy (I : Ideal (Plane (R := K))) : Q I := Ideal.Quotient.mk I (X .y)

/-- The cycle form of a finite quotient of the plane over a field. -/
def planeQuotientForm (I : Ideal (Plane (R := K))) [Module.Finite K (Q I)] :
    Polynomial (MvPolynomial Bool K) :=
  formOfAlgebra (Module.finBasis K (Q I)) (qx I) (qy I)

theorem planeQuotientForm_eq_of_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : Ideal (Plane (R := K))) [Module.Finite K (Q I)] (B : Module.Basis ι K (Q I)) :
    planeQuotientForm I = formOfAlgebra B (qx I) (qy I) :=
  formOfAlgebra_eq_of_frames _ B _ _

private theorem planeQuotientForm_congr {I J : Ideal (Plane (R := K))}
    [Module.Finite K (Q I)] [Module.Finite K (Q J)] (h : I = J) :
    planeQuotientForm I = planeQuotientForm J := by
  subst J
  rfl

/-- The basis-independent form of the quotient of an embedded family over a field. -/
abbrev planeFamilyForm {n : ℕ} (F : AffineFamily PlaneVar K n) := planeQuotientForm F.ideal

theorem planeFamilyForm_disjointUnion {n m : ℕ} (F : AffineFamily PlaneVar K n)
    (G : AffineFamily PlaneVar K m) (h : IsCoprime F.ideal G.ideal) :
    planeFamilyForm (F.disjointUnion G h) = planeFamilyForm F * planeFamilyForm G :=
  formOfAlgebra_disjointUnion F.ideal G.ideal h _ _ _ (X .x) (X .y)

private theorem planeBlockIdeal_finite (I : Ideal (Plane (R := K))) [Module.Finite K (Q I)]
    (D : Multiset (K × K)) (s : K) : Module.Finite K (Q (affinePlaneBlockIdeal I D s)) :=
  Module.Finite.of_surjective (Ideal.Quotient.factorₐ K (show I ≤ affinePlaneBlockIdeal I D s from le_sup_left)).toLinearMap
    (Ideal.Quotient.factor_surjective le_sup_left)

/-- The coprime pencil blocks give a comaximal pair of ideals with the original intersection. -/
theorem planeBlockIdeal_isCoprime_inf (I : Ideal (Plane (R := K))) [Module.Finite K (Q I)]
    {D E : Multiset (K × K)} {s : K}
    (hsep : ∀ p ∈ D, ∀ q ∈ E, pencilValue s p ≠ pencilValue s q)
    (hForm : planeQuotientForm I = cyclePolynomial (D + E)) :
    IsCoprime (affinePlaneBlockIdeal I D s) (affinePlaneBlockIdeal I E s) ∧
      affinePlaneBlockIdeal I D s ⊓ affinePlaneBlockIdeal I E s = I :=
  affinePlaneBlockIdeal_isCoprime_inf I (Module.finBasis K (Q I))
    (fun p hp q hq ↦ (sub_ne_zero.mpr (hsep p hp q hq)).isUnit) hForm

private theorem le_of_comaximal_comparison {A : Type*} [CommRing A] {I J U V : Ideal A}
    (h : IsCoprime U V) (hV : V ≤ J) (hInter : I ⊓ J ≤ U) : I ≤ U := by
  intro x hx
  obtain ⟨a, ha, b, hb, hsum⟩ := h.exists
  have hxa := U.mul_mem_left x ha
  have hxb : x * b ∈ U := hInter ⟨I.mul_mem_right b hx, J.mul_mem_left x (hV hb)⟩
  simpa only [← mul_add, hsum, mul_one] using U.add_mem hxa hxb

section AlgebraicallyClosed

variable [IsAlgClosed K]

private theorem exists_cycle_planeQuotient (I : Ideal (Plane (R := K))) [Module.Finite K (Q I)] :
    ∃ C : Multiset (K × K), C.card = Module.finrank K (Q I) ∧
      planeQuotientForm I = cyclePolynomial C := by
  let B := Module.finBasis K (Q I)
  obtain ⟨C, hc, hf⟩ := exists_cycle_of_commute (Algebra.leftMulMatrix B (qx I))
    (Algebra.leftMulMatrix B (qy I)) ((Commute.all _ _).map (Algebra.leftMulMatrix B))
  exact ⟨C, hc.trans (Fintype.card_fin _), hf⟩

private theorem pencilValue_mem_of_planeBlockIdeal (I : Ideal (Plane (R := K)))
    (D : Multiset (K × K)) (s : K) [Module.Finite K (Q (affinePlaneBlockIdeal I D s))]
    {C : Multiset (K × K)} (h : planeQuotientForm (affinePlaneBlockIdeal I D s) = cyclePolynomial C)
    {p : K × K} (hp : p ∈ C) : ∃ q ∈ D, pencilValue s p = pencilValue s q := by
  let J := affinePlaneBlockIdeal I D s
  obtain ⟨f, hx, hy⟩ := exists_algHom_of_mem_cyclePolynomial (Module.finBasis K (Q J)) (qx J) (qy J) h hp
  have hzero := congrArg f (aeval_blockPolynomial_eq_zero_in_affinePlaneBlockIdeal I D s)
  rw [← Polynomial.aeval_algHom_apply f, map_zero, map_add, map_smul, hx, hy] at hzero
  change Polynomial.aeval (pencilValue s p) (blockPolynomial D s) = 0 at hzero
  rw [Polynomial.coe_aeval_eq_eval] at hzero
  obtain ⟨q, hq, he⟩ := (eval_blockPolynomial_eq_zero_iff D s _).mp hzero
  exact ⟨q, hq, he.symm⟩

private def familyOfFiniteFieldIdeal (I : Ideal (Plane (R := K))) [Module.Finite K (Q I)]
    {n : ℕ} (hRank : Module.finrank K (Q I) = n) : AffineFamily PlaneVar K n := by
  refine ⟨I, inferInstance, inferInstance, fun p ↦ ?_⟩
  rw [Module.rankAtStalk_eq_finrank_of_free]
  exact hRank

/-- The two ideals obtained from a fixed separating pencil have the prescribed cycles and ranks. -/
theorem exists_planeFamily_blocks_of_pencil {n m : ℕ} (F : AffineFamily PlaneVar K (n + m))
    {D E : Multiset (K × K)} (hD : D.card = n) (hE : E.card = m) (s : K)
    (hs : ∀ p ∈ D, ∀ q ∈ E, pencilValue s p ≠ pencilValue s q)
    (hForm : planeFamilyForm F = cyclePolynomial (D + E)) :
    ∃ G : AffineFamily PlaneVar K n × AffineFamily PlaneVar K m,
      G.1.ideal = affinePlaneBlockIdeal F.ideal D s ∧ G.2.ideal = affinePlaneBlockIdeal F.ideal E s ∧
      planeFamilyForm G.1 = cyclePolynomial D ∧ planeFamilyForm G.2 = cyclePolynomial E := by
  let L := affinePlaneBlockIdeal F.ideal D s
  let R := affinePlaneBlockIdeal F.ideal E s
  let : Module.Finite K (Q L) := planeBlockIdeal_finite F.ideal D s
  let : Module.Finite K (Q R) := planeBlockIdeal_finite F.ideal E s
  obtain ⟨hC, hInf⟩ := planeBlockIdeal_isCoprime_inf F.ideal hs hForm
  change IsCoprime L R at hC
  change L ⊓ R = F.ideal at hInf
  obtain ⟨D', hD', hF₁⟩ := exists_cycle_planeQuotient L
  obtain ⟨E', hE', hF₂⟩ := exists_cycle_planeQuotient R
  let G₀ := familyOfFiniteFieldIdeal L (n := Module.finrank K (Q L)) rfl
  let H₀ := familyOfFiniteFieldIdeal R (n := Module.finrank K (Q R)) rfl
  have hUnion : planeFamilyForm F = planeQuotientForm L * planeQuotientForm R := by
    let : Module.Finite K (Q (L ⊓ R)) := (G₀.disjointUnion H₀ hC).finite_quotient
    have h := planeFamilyForm_disjointUnion G₀ H₀ hC
    change planeQuotientForm (L ⊓ R) = _ at h
    exact (planeQuotientForm_congr hInf).symm.trans h
  have hadd : D' + E' = D + E := by
    apply cyclePolynomial_injective (R := K)
    rw [cyclePolynomial_add, ← hF₁, ← hF₂, ← hUnion, hForm]
  obtain ⟨rfl, rfl⟩ := eq_blocks_of_add_eq_of_value_separated (pencilValue s) hadd hs
    (fun _ hp ↦ pencilValue_mem_of_planeBlockIdeal F.ideal D s hF₁ hp)
    (fun _ hp ↦ pencilValue_mem_of_planeBlockIdeal F.ideal E s hF₂ hp)
  let G₁ := familyOfFiniteFieldIdeal L (hD'.symm.trans hD)
  let G₂ := familyOfFiniteFieldIdeal R (hE'.symm.trans hE)
  exact ⟨(G₁, G₂), rfl, rfl, hF₁, hF₂⟩

/-- A split characteristic cycle yields a unique disjoint decomposition of its embedded family,
with the prescribed cycle including multiplicities on each side. -/
theorem existsUnique_planeFamily_blocks {n m : ℕ} (F : AffineFamily PlaneVar K (n + m))
    {D E : Multiset (K × K)} (hD : D.card = n) (hE : E.card = m) (hDisjoint : Disjoint D E)
    (hForm : planeFamilyForm F = cyclePolynomial (D + E)) :
    ∃! G : AffineFamily PlaneVar K n × AffineFamily PlaneVar K m,
      IsCoprime G.1.ideal G.2.ideal ∧ G.1.ideal ⊓ G.2.ideal = F.ideal ∧
      planeFamilyForm G.1 = cyclePolynomial D ∧ planeFamilyForm G.2 = cyclePolynomial E := by
  obtain ⟨s, hs⟩ := exists_separating_pencil hDisjoint
  let L := affinePlaneBlockIdeal F.ideal D s
  let R := affinePlaneBlockIdeal F.ideal E s
  obtain ⟨hC, hInf⟩ := planeBlockIdeal_isCoprime_inf F.ideal hs hForm
  obtain ⟨G₀, hLeft₀, hRight₀, hF₁, hF₂⟩ := exists_planeFamily_blocks_of_pencil F hD hE s hs hForm
  change G₀.1.ideal = L at hLeft₀
  change G₀.2.ideal = R at hRight₀
  refine ⟨G₀, ⟨?_, ?_, hF₁, hF₂⟩, ?_⟩
  · rw [hLeft₀, hRight₀]
    exact hC
  · rw [hLeft₀, hRight₀]
    exact hInf
  rintro ⟨G, H⟩ ⟨_, hI, hG, hH⟩
  have hLeft : L ≤ G.ideal := by
    apply sup_le
    · rw [← hI]; exact inf_le_left
    · exact (Ideal.span_singleton_le_iff_mem _).mpr
        (affinePlaneBlockGenerator_mem_of_form_eq G.ideal (Module.finBasis K (Q G.ideal)) s hG)
  have hRight : R ≤ H.ideal := by
    apply sup_le
    · rw [← hI]; exact inf_le_right
    · exact (Ideal.span_singleton_le_iff_mem _).mpr
        (affinePlaneBlockGenerator_mem_of_form_eq H.ideal (Module.finBasis K (Q H.ideal)) s hH)
  apply Prod.ext <;> apply AffineFamily.ext
  · rw [hLeft₀]
    exact le_antisymm (le_of_comaximal_comparison hC hRight (hI.le.trans le_sup_left)) hLeft
  · rw [hRight₀]
    apply le_antisymm (le_of_comaximal_comparison hC.symm hLeft ?_) hRight
    rw [inf_comm, hI]
    exact le_sup_left

end AlgebraicallyClosed

end QtSelection.Geometry.CycleForm
