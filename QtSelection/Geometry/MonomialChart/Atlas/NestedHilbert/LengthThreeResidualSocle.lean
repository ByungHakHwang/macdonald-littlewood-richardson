import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.VerticalZeroLengthTwo
import QtSelection.Geometry.Punctual.OriginChartScheme

/-!
# The exceptional residual socle in length three
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.MonomialChart.Atlas

open AffineFamily
open QuadraticChart (PlaneVar)

variable {K : Type*} [Field K] (G : AffineFamily PlaneVar K 3) (c : PlaneVar → K)

local notation "P" => MvPolynomial PlaneVar K
local notation "A" => (P ⧸ G.ideal)
local notation "W" => residualPointSocle G c
local notation "q" => Ideal.Quotient.mkₐ K G.ideal
local notation "ev" => (aeval c : P →ₐ[K] K)

private theorem pointSocle_mul_eq_eval_smul {w : A} (hw : w ∈ W) (p : P) :
    q p * w = ev p • w := by
  have hX (i : PlaneVar) : q (X i) * w = c i • w := by
    have hi := (mem_residualPointSocle G c w).mp hw i
    change q (X i - C (c i)) * w = 0 at hi
    rw [map_sub, sub_mul, sub_eq_zero] at hi
    exact hi.trans ((Algebra.smul_def (c i) w).symm)
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    exact (Algebra.smul_def r w).symm
  | add p p' hp hp' => rw [map_add, add_mul, hp, hp', map_add, add_smul]
  | mul_X p i hp =>
    rw [map_mul, mul_assoc, hX, mul_smul_comm, hp, smul_smul, map_mul, aeval_X, mul_comm]

/-- When the residual socle has dimension two, the plane ideal contains
the squared maximal ideal at the residual point. -/
theorem pointIdeal_sq_le_of_lengthThree_residualSocle_finrank_two
    (hW : Module.finrank K W = 2) :
    (RingHom.ker (ev).toRingHom) ^ 2 ≤ G.ideal := by
  let hWNontrivial : Nontrivial W :=
    Module.nontrivial_of_finrank_pos (R := K) (by omega)
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  have hwNe : w.val ≠ 0 := fun e ↦ hw (Subtype.ext e)
  have hI : G.ideal ≤ RingHom.ker (ev).toRingHom := by
    intro p hp
    have he := pointSocle_mul_eq_eval_smul G c w.property p
    rw [show q p = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hp, zero_mul] at he
    exact (smul_eq_zero.mp he.symm).resolve_right hwNe
  let e := Ideal.Quotient.liftₐ G.ideal ev hI
  have hMul (a : A) (v : W) : a * v.val = e a • v.val := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact pointSocle_mul_eq_eval_smul G c v.property p
  have hKer : W ≤ LinearMap.ker e.toLinearMap := by
    intro a ha
    change e a = 0
    by_contra hNe
    have hSpan : W ≤ Submodule.span K ({a} : Set A) := by
      intro b hb
      have he := (hMul a ⟨b, hb⟩).symm.trans ((mul_comm a b).trans (hMul b ⟨a, ha⟩))
      change e a • b = e b • a at he
      have hRes := congrArg (fun z : A ↦ (e a)⁻¹ • z) he
      simp only [smul_smul, inv_mul_cancel₀ hNe, one_smul] at hRes
      rw [hRes]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    have haNe : a ≠ 0 := fun hz ↦ hNe (by simp [hz])
    have hBound : Module.finrank K W ≤ 1 :=
      (Submodule.finrank_mono hSpan).trans (finrank_span_singleton haNe).le
    omega
  have hSurj : Function.Surjective e := fun a ↦ ⟨algebraMap K A a, by simp⟩
  have hDim := LinearMap.finrank_range_add_finrank_ker e.toLinearMap
  rw [LinearMap.range_eq_top.mpr hSurj, finrank_top, Module.finrank_self, G.finrank_quotient] at hDim
  have hEq : W = LinearMap.ker e.toLinearMap :=
    Submodule.eq_of_le_of_finrank_le hKer (by omega)
  rw [pow_two]
  apply Ideal.mul_le.mpr
  intro p hp p' hp'
  have hp'W : q p' ∈ W := by
    rw [hEq]
    change ev p' = 0
    exact hp'
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q (p * p') = 0
  rw [map_mul, hMul (q p) ⟨q p', hp'W⟩]
  change ev p • q p' = 0
  rw [show ev p = 0 from hp, zero_smul]

/-- The quotient by a squared plane point ideal is spanned by the constant
and the two shifted coordinate classes. -/
private theorem squaredPlanePointIdeal_finite_finrank_le (c : PlaneVar → K) :
    let I := (RingHom.ker (aeval c : P →ₐ[K] K).toRingHom) ^ 2
    Module.Finite K (P ⧸ I) ∧ Module.finrank K (P ⧸ I) ≤ 3 := by
  intro I
  let A₀ := P ⧸ I
  let x (i : PlaneVar) : A₀ := Ideal.Quotient.mk I (X i - C (c i))
  let v : Fin 3 → A₀ := ![1, x .x, x .y]
  let L := Submodule.span K (Set.range v)
  have hx (i : PlaneVar) : x i ∈ L := by
    cases i
    · exact Submodule.subset_span ⟨1, rfl⟩
    · exact Submodule.subset_span ⟨2, rfl⟩
  have hOne : (1 : A₀) ∈ L := Submodule.subset_span ⟨0, rfl⟩
  have hSq (i j : PlaneVar) : x i * x j = 0 := by
    rw [← map_mul]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change (X i - C (c i)) * (X j - C (c j)) ∈ (RingHom.ker (aeval c : P →ₐ[K] K).toRingHom) ^ 2
    rw [pow_two]
    apply Ideal.mul_mem_mul <;> simp
  have hMul (a : A₀) (ha : a ∈ L) (i : PlaneVar) : a * x i ∈ L := by
    refine (Submodule.span_le (p := L.comap (LinearMap.mulRight K (x i)))).mpr ?_ ha
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · change 1 * x i ∈ L
      simpa only [one_mul] using hx i
    · change x .x * x i ∈ L
      rw [hSq]
      exact L.zero_mem
    · change x .y * x i ∈ L
      rw [hSq]
      exact L.zero_mem
  have hGen : Function.Surjective (aeval x : P →ₐ[K] A₀) := by
    have he : x = fun i ↦ Ideal.Quotient.mk I (X i) - algebraMap K A₀ (c i) := by
      funext i
      change Ideal.Quotient.mk I (X i - C (c i)) = _
      rw [map_sub, ← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap]
    rw [he]
    exact planeQuotient_shifted_aeval_surjective I c
  have hL : L = ⊤ := by
    apply top_unique
    intro a ha
    clear ha
    obtain ⟨p, rfl⟩ := hGen a
    induction p using MvPolynomial.induction_on with
    | C r =>
      rw [aeval_C, Algebra.algebraMap_eq_smul_one]
      exact L.smul_mem r hOne
    | add p p' hp hp' =>
      rw [map_add]
      exact L.add_mem hp hp'
    | mul_X p i hp =>
      rw [map_mul, aeval_X]
      exact hMul _ hp i
  have hFinite : Module.Finite K A₀ :=
    ⟨hL ▸ Submodule.fg_span (Set.finite_range v)⟩
  refine ⟨hFinite, ?_⟩
  simpa only [Fintype.card_fin] using finrank_le_of_span_eq_top (R := K) (v := v) hL

/-- The only length-three family with a two-dimensional residual socle
is the double point cut out by the square of the maximal ideal. -/
theorem ideal_eq_pointIdeal_sq_of_lengthThree_residualSocle_finrank_two
    (hW : Module.finrank K W = 2) :
    G.ideal = (RingHom.ker (ev).toRingHom) ^ 2 := by
  let I := (RingHom.ker (ev).toRingHom) ^ 2
  have hLe : I ≤ G.ideal := pointIdeal_sq_le_of_lengthThree_residualSocle_finrank_two G c hW
  obtain ⟨hFin, hDim⟩ := squaredPlanePointIdeal_finite_finrank_le c
  change Module.finrank K (P ⧸ I) ≤ 3 at hDim
  let hFinite : Module.Finite K (P ⧸ I) := hFin
  let f := Ideal.Quotient.factorₐ K hLe
  have hSurj : Function.Surjective f := Ideal.Quotient.factor_surjective hLe
  have hInj : Function.Injective f := by
    have hRank := LinearMap.finrank_range_add_finrank_ker f.toLinearMap
    rw [LinearMap.range_eq_top.mpr hSurj, finrank_top, G.finrank_quotient] at hRank
    have hZero : Module.finrank K (LinearMap.ker f.toLinearMap) = 0 := by omega
    exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hZero)
  apply le_antisymm _ hLe
  intro p hp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply hInj
  rw [map_zero, Ideal.Quotient.factorₐ_apply_mk]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hp

universe u

/-- A squared plane point family descends to any subfield containing its
two centre coordinates. -/
theorem lengthThree_residualSocle_exists_baseChange_of_finrank_two
    {L E : Type u} [Field L] [Field E] [Algebra E L]
    (F : AffineFamily PlaneVar L 3) (p : PlaneVar → L) (p₀ : PlaneVar → E)
    (hp : ∀ i, algebraMap E L (p₀ i) = p i)
    (hSocle : Module.finrank L (residualPointSocle F p) = 2) :
    ∃ F₀ : AffineFamily PlaneVar E 3, F₀.baseChange (algebraMap E L) = F := by
  let J := RingHom.ker (aeval p₀ : MvPolynomial PlaneVar E →ₐ[E] E).toRingHom
  let e : MvPolynomial PlaneVar E →+* MvPolynomial PlaneVar L :=
    MvPolynomial.map (algebraMap E L)
  have hJ : J.map e = RingHom.ker (aeval p : MvPolynomial PlaneVar L →ₐ[L] L).toRingHom := by
    change (RingHom.ker (aeval p₀ : MvPolynomial PlaneVar E →ₐ[E] E).toRingHom).map e = _
    rw [ker_aeval_eq_span, ker_aeval_eq_span, Ideal.map_span, ← Set.range_comp']
    apply congrArg Ideal.span
    apply congrArg Set.range
    funext i
    simp [e, hp]
  have hMap : (J ^ 2).map e = F.ideal := by
    rw [pow_two, Ideal.map_mul, hJ, ← pow_two]
    exact (ideal_eq_pointIdeal_sq_of_lengthThree_residualSocle_finrank_two F p hSocle).symm
  let A₀ := MvPolynomial PlaneVar E ⧸ (J ^ 2)
  let hFinite : Module.Finite E A₀ := (squaredPlanePointIdeal_finite_finrank_le p₀).1
  let eqBaseChange :=
    (quotientBaseChangeEquiv (S := L) (J ^ 2)).trans (Ideal.quotientEquivAlgOfEq L hMap)
  have hRank : Module.finrank E A₀ = 3 := by
    rw [← Module.finrank_baseChange (R := L) (S := E), eqBaseChange.toLinearEquiv.finrank_eq]
    exact F.finrank_quotient
  let F₀ : AffineFamily PlaneVar E 3 :=
    { ideal := J ^ 2
      finite_quotient := hFinite
      projective_quotient := inferInstance
      rankAtStalk_eq := by
        intro x
        change Module.rankAtStalk (R := E) A₀ x = 3
        rw [Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, hRank]
        norm_num }
  exact ⟨F₀, AffineFamily.ext hMap⟩

end QtSelection.Geometry.MonomialChart.Atlas
