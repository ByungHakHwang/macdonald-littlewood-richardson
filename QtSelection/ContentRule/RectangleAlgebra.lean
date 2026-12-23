import QtSelection.ContentRule.UnionArc
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Residual ideals in deformed rectangles

Let `f` and `g` be polynomials in `x` and `y` over the power series in `t` that reduce to
`x ^ d` and `y ^ n` modulo `t`. We show that the monomials in the rectangle with `n` rows of
length `d` are a basis of the quotient by the `t`-adic closure `J` of the ideal `(f, g)`.
The coefficient at the opposite corner of the rectangle gives a perfect pairing on this
quotient. So if the monomials of a diagram are a basis of the quotient by an ideal `I` that
contains `J`, then the monomials of the complementary diagram are a basis of the quotient by
the residual ideal `J : I`. For the three ideals of an arc in the union graph, we choose `J`
such that the residual ideals again have the properties of an arc in the union graph.
-/

noncomputable section

namespace QtSelection.ContentRule

open MvPolynomial Geometry Geometry.MonomialTangent

local notation "O" => PowerSeries ℂ

section Standard

/-- The monomial at a cell. -/
def arcMonomial (c : ℕ × ℕ) : ArcPlane := X 0 ^ c.2 * X 1 ^ c.1

theorem arcMonomial_eq (c : ℕ × ℕ) : arcMonomial c = monomial (cellExponent c) 1 := by
  rw [arcMonomial, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul,
    cellExponent]

theorem arcMonomial_mul (c c' : ℕ × ℕ) :
    arcMonomial c * arcMonomial c' = arcMonomial (c + c') := by
  simp only [arcMonomial, Prod.fst_add, Prod.snd_add]
  ring

/-- The combinations of the monomials at the cells of a finite set. -/
def arcSum (S : Finset (ℕ × ℕ)) : (S → O) →ₗ[O] ArcPlane :=
  Fintype.linearCombination O fun c : S ↦ arcMonomial c

private theorem arcSum_apply (S : Finset (ℕ × ℕ)) (v : S → O) :
    arcSum S v = ∑ c, v c • arcMonomial c := Fintype.linearCombination_apply ..

private theorem coeff_arcSum (S : Finset (ℕ × ℕ)) (v : S → O) (e : Exponent) :
    (arcSum S v).coeff e = if h : (e 1, e 0) ∈ S then v ⟨_, h⟩ else 0 := by
  classical
  have key (c : S) : (arcMonomial c).coeff e = if c.1 = (e 1, e 0) then 1 else 0 := by
    rw [arcMonomial_eq, coeff_monomial]
    refine if_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩ rfl rfl
    · exact cellExponent_injective (h.trans (cellExponent_roundTrip e).symm)
    · rw [h, cellExponent_roundTrip]
  simp only [arcSum_apply, coeff_sum, coeff_smul, key, smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨_, h⟩ (fun c _ hc ↦ ite_eq_right fun he ↦ hc (Subtype.ext he))
      (by simp), ite_eq_left rfl]
  · refine Finset.sum_eq_zero fun c _ ↦ ite_eq_right fun he ↦ h ?_
    rw [← he]
    exact c.2

/-- The monomials at the cells of `S` form a basis of the quotient by `I`. -/
structure HasMonomialBasis (I : Ideal ArcPlane) (S : Finset (ℕ × ℕ)) : Prop where
  independent : LinearIndependent O fun c : S ↦
    Ideal.Quotient.mk I (X 0 ^ c.1.2 * X 1 ^ c.1.1)
  span : Submodule.span O (Set.range fun c : S ↦
    Ideal.Quotient.mk I (X 0 ^ c.1.2 * X 1 ^ c.1.1 : ArcPlane)) = ⊤

variable {I : Ideal ArcPlane} {S : Finset (ℕ × ℕ)}

private theorem mk_arcSum (v : S → O) : Ideal.Quotient.mk I (arcSum S v) =
    ∑ c, v c • Ideal.Quotient.mk I (X 0 ^ c.1.2 * X 1 ^ c.1.1 : ArcPlane) := by
  rw [arcSum_apply, map_sum]
  exact Finset.sum_congr rfl fun c _ ↦ map_smul (Ideal.Quotient.mkₐ O I) _ _

/-- A linear map with kernel `I` that is bijective on the combinations of the monomials
at the cells of `S` proves that these monomials are a basis of the quotient. -/
theorem HasMonomialBasis.of_linearMap {M : Type*} [AddCommGroup M] [Module O M]
    (N : ArcPlane →ₗ[O] M) (hker : ∀ p, N p = 0 ↔ p ∈ I) (hN : Function.Bijective (N ∘ₗ arcSum S)) :
    HasMonomialBasis I S := by
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro v hv
    rw [← mk_arcSum, Ideal.Quotient.eq_zero_iff_mem, ← hker] at hv
    exact fun c ↦ congrFun (hN.injective (hv.trans (map_zero (N ∘ₗ arcSum S)).symm)) c
  · rw [eq_top_iff]
    rintro q -
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨v, hv⟩ := hN.surjective (N p)
    have h : p - arcSum S v ∈ I := by
      rw [← hker, map_sub, sub_eq_zero]
      exact hv.symm
    rw [Ideal.Quotient.eq.mpr h, mk_arcSum]
    exact sum_mem fun c _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)

/-- The coefficients of the remainder modulo `I` in the basis of monomials. -/
theorem HasMonomialBasis.exists_normalForm (h : HasMonomialBasis I S) :
    ∃ N : ArcPlane →ₗ[O] (S → O),
      (∀ p, p - arcSum S (N p) ∈ I) ∧ (∀ p, N p = 0 ↔ p ∈ I) ∧ ∀ v, N (arcSum S v) = v := by
  let B := Module.Basis.mk h.independent h.span.ge
  let N : ArcPlane →ₗ[O] (S → O) := B.equivFun.toLinearMap ∘ₗ (Ideal.Quotient.mkₐ O I).toLinearMap
  have hN (p) : N p = B.equivFun (Ideal.Quotient.mk I p) := rfl
  refine ⟨N, fun p ↦ ?_, fun p ↦ ?_, fun v ↦ ?_⟩
  · rw [← Ideal.Quotient.eq, mk_arcSum, hN]
    conv_lhs => rw [← B.sum_equivFun (Ideal.Quotient.mk I p)]
    simp only [B, Module.Basis.coe_mk]
  · rw [hN, LinearEquiv.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  · rw [hN, mk_arcSum]
    have := B.equivFun_symm_apply v
    simp only [B, Module.Basis.coe_mk] at this
    rw [← this]
    exact B.equivFun.apply_symm_apply v

theorem X_smul_eq (p : ArcPlane) : (PowerSeries.X : O) • p = arcParameter * p := smul_eq_C_mul ..

theorem X_pow_smul_eq {k : ℕ} {p : ArcPlane} :
    (PowerSeries.X ^ k : O) • p = arcParameter ^ k * p := by
  rw [arcParameter, smul_eq_C_mul, map_pow]

theorem mem_span_arcParameter {k : ℕ} {p : ArcPlane} :
    p ∈ Ideal.span {arcParameter ^ k} ↔ ∃ q, p = (PowerSeries.X ^ k : O) • q := by
  rw [Ideal.mem_span_singleton]
  simp only [arcParameter, ← map_pow, dvd_def, ← smul_eq_C_mul]

theorem mem_sup_arcParameter {k : ℕ} {p : ArcPlane} :
    p ∈ I ⊔ Ideal.span {arcParameter ^ k} ↔ ∃ q, p - (PowerSeries.X ^ k : O) • q ∈ I := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    obtain ⟨q, rfl⟩ := mem_span_arcParameter.mp hb
    exact ⟨q, by simpa using ha⟩
  · rintro ⟨q, hq⟩
    exact ⟨_, hq, _, mem_span_arcParameter.mpr ⟨q, rfl⟩, by ring⟩

/-- An element lies in `I` modulo `t ^ k` if `t ^ k` divides the coefficients of its remainder. -/
theorem HasMonomialBasis.mem_sup_iff {N : ArcPlane →ₗ[O] (S → O)} (hN : ∀ p, p - arcSum S (N p) ∈ I)
    (hker : ∀ p, N p = 0 ↔ p ∈ I) {k : ℕ} {p : ArcPlane} :
    p ∈ I ⊔ Ideal.span {arcParameter ^ k} ↔ ∀ c, PowerSeries.X ^ k ∣ N p c := by
  rw [mem_sup_arcParameter]
  constructor
  · rintro ⟨q, hq⟩ c
    rw [← hker, map_sub, map_smul, sub_eq_zero] at hq
    exact ⟨N q c, by rw [hq]; rfl⟩
  · intro h
    choose v hv using h
    refine ⟨arcSum S v, ?_⟩
    rw [← map_smul]
    convert hN p using 3
    exact funext fun c ↦ (hv c).symm

/-- An ideal that is closed for the `t`-adic topology. -/
def IsArcClosed (I : Ideal ArcPlane) : Prop :=
  ∀ p, (∀ k, p ∈ I ⊔ Ideal.span {arcParameter ^ k}) → p ∈ I

private theorem eq_zero_of_forall_X_pow_dvd {a : O} (h : ∀ k, PowerSeries.X ^ k ∣ a) : a = 0 :=
  PowerSeries.ext fun n ↦ PowerSeries.X_pow_dvd_iff.mp (h (n + 1)) n n.lt_succ_self

/-- An ideal whose quotient has a monomial basis is closed. -/
theorem HasMonomialBasis.isArcClosed (h : HasMonomialBasis I S) : IsArcClosed I := by
  obtain ⟨N, hN, hker, -⟩ := h.exists_normalForm
  exact fun p hp ↦ (hker p).mp <| funext fun c ↦
    eq_zero_of_forall_X_pow_dvd fun k ↦ (HasMonomialBasis.mem_sup_iff hN hker).mp (hp k) c

/-- The quotient by `I` has no `t`-torsion. -/
theorem HasMonomialBasis.mem_of_smul_mem (h : HasMonomialBasis I S) {k : ℕ} {p : ArcPlane}
    (hp : (PowerSeries.X ^ k : O) • p ∈ I) : p ∈ I := by
  obtain ⟨N, hN, hker, -⟩ := h.exists_normalForm
  rw [← hker, map_smul] at hp
  exact (hker p).mp ((smul_eq_zero.mp hp).resolve_left (pow_ne_zero _ PowerSeries.X_ne_zero))

theorem IsArcClosed.colon (h : IsArcClosed I) (q : ArcPlane) :
    IsArcClosed (I.colon {q}) := by
  intro p hp
  rw [Submodule.mem_colon_singleton, smul_eq_mul]
  refine h _ fun k ↦ ?_
  obtain ⟨r, hr⟩ := mem_sup_arcParameter.mp (hp k)
  rw [Submodule.mem_colon_singleton, smul_eq_mul, sub_mul, smul_mul_assoc] at hr
  exact mem_sup_arcParameter.mpr ⟨_, hr⟩

/-- The equation `N p = N₀ p + t N (ε p)` has a linear solution. -/
private theorem exists_linearMap_add_X_mul {M : Type*} [AddCommGroup M] [Module O M]
    (N₀ : M →ₗ[O] O) (ε : M →ₗ[O] M) :
    ∃ N : M →ₗ[O] O, ∀ p, N p = N₀ p + PowerSeries.X * N (ε p) := by
  let S : ℕ → M →ₗ[O] O := Nat.rec 0 fun _ s ↦ N₀ + (PowerSeries.X : O) • s ∘ₗ ε
  have hS (k p) : S (k + 1) p = N₀ p + PowerSeries.X * S k (ε p) := rfl
  have hstep (k) : ∀ p, PowerSeries.X ^ k ∣ S (k + 1) p - S k p := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro p
      rw [hS (k + 1) p, hS k p, add_sub_add_left_eq_sub, ← mul_sub, pow_succ']
      exact mul_dvd_mul_left _ (ih _)
  have hdiff (k m p) : PowerSeries.X ^ k ∣ S (k + m) p - S k p := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← sub_add_sub_cancel _ (S (k + m) p)]
      exact dvd_add ((pow_dvd_pow _ (Nat.le_add_right _ _)).trans (hstep _ p)) ih
  let F (p : M) : O := PowerSeries.mk fun s ↦ (S (s + 1) p).coeff s
  have hF (k p) : PowerSeries.X ^ k ∣ F p - S k p := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro s hs
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hs)
    have h := PowerSeries.X_pow_dvd_iff.mp (hdiff (s + 1) m p) s s.lt_succ_self
    rw [map_sub, sub_eq_zero] at h ⊢
    rw [PowerSeries.coeff_mk]
    exact h.symm
  have hzero {a b : O} (h : ∀ k, PowerSeries.X ^ k ∣ a - b) : a = b :=
    sub_eq_zero.mp (eq_zero_of_forall_X_pow_dvd h)
  refine ⟨{ toFun := F, map_add' := fun p q ↦ hzero fun k ↦ ?_,
            map_smul' := fun a p ↦ hzero fun k ↦ ?_ }, fun p ↦ hzero fun k ↦ ?_⟩
  · have h := dvd_sub (hF k (p + q)) (dvd_add (hF k p) (hF k q))
    rw [map_add] at h
    convert h using 1
    ring
  · have h := dvd_sub (hF k (a • p)) ((hF k p).mul_left a)
    rw [map_smul, smul_eq_mul] at h
    rw [RingHom.id_apply, smul_eq_mul]
    convert h using 1
    ring
  · have h := dvd_sub ((pow_dvd_pow _ k.le_succ).trans (hF (k + 1) p))
      ((hF k (ε p)).mul_left PowerSeries.X)
    rw [hS] at h
    change _ ∣ F p - (N₀ p + PowerSeries.X * F (ε p))
    convert h using 1
    ring

end Standard

section Rectangle

variable {d n : ℕ}

/-- The cells of the rectangle with `n` rows of length `d`. -/
def rectangleCells (n d : ℕ) : Finset (ℕ × ℕ) := Finset.range n ×ˢ Finset.range d

theorem mem_rectangleCells {c : ℕ × ℕ} : c ∈ rectangleCells n d ↔ c.1 < n ∧ c.2 < d := by
  simp [rectangleCells]

/-- The quotient of the division by `x ^ d`. -/
private def quotX (d : ℕ) : ArcPlane →ₗ[O] ArcPlane where
  toFun p := divMonomial p (Finsupp.single 0 d)
  map_add' _ _ := add_divMonomial ..
  map_smul' a p := by ext e; simp [coeff_divMonomial]

/-- The remainder of the division by `x ^ d`. -/
private def remX (d : ℕ) : ArcPlane →ₗ[O] ArcPlane :=
  LinearMap.id - LinearMap.mulLeft O (X 0 ^ d) ∘ₗ quotX d

/-- The quotient of the division by `y ^ n`. -/
private def quotY (n : ℕ) : ArcPlane →ₗ[O] ArcPlane where
  toFun p := divMonomial p (Finsupp.single 1 n)
  map_add' _ _ := add_divMonomial ..
  map_smul' a p := by ext e; simp [coeff_divMonomial]

/-- The coefficients of the monomials in the rectangle. -/
private def coeffRect (n d : ℕ) : ArcPlane →ₗ[O] (rectangleCells n d → O) :=
  LinearMap.pi fun c ↦ lcoeff O (cellExponent c)

private theorem coeff_X_pow_mul (i : Fin 2) (k : ℕ) (p : ArcPlane) (e : Exponent) :
    (X i ^ k * p).coeff e = if k ≤ e i then p.coeff (e - Finsupp.single i k) else 0 := by
  rw [X_pow_eq_monomial, coeff_monomial_mul', one_mul]
  exact if_congr Finsupp.single_le_iff rfl rfl

private theorem coeff_remX (p : ArcPlane) (e : Exponent) :
    (remX d p).coeff e = if d ≤ e 0 then 0 else p.coeff e := by
  change (p - X 0 ^ d * quotX d p).coeff e = _
  rw [coeff_sub, coeff_X_pow_mul]
  split_ifs with h
  · change _ - p.coeff (Finsupp.single 0 d + (e - Finsupp.single 0 d)) = 0
    rw [add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr h), sub_self]
  · exact sub_zero _

private theorem quotX_mul (p : ArcPlane) : quotX d (X 0 ^ d * p) = p := by
  rw [X_pow_eq_monomial]
  exact divMonomial_monomial_mul ..

private theorem quotY_mul (p : ArcPlane) : quotY n (X 1 ^ n * p) = p := by
  rw [X_pow_eq_monomial]
  exact divMonomial_monomial_mul ..

private theorem remX_mul (p : ArcPlane) : remX d (X 0 ^ d * p) = 0 := by
  change X 0 ^ d * p - X 0 ^ d * quotX d (X 0 ^ d * p) = 0
  rw [quotX_mul, sub_self]

private theorem remX_mul_Y (p : ArcPlane) : remX d (X 1 ^ n * p) = X 1 ^ n * remX d p := by
  ext e : 1
  simp only [coeff_remX, coeff_X_pow_mul, Finsupp.coe_tsub, Pi.sub_apply]
  have h : (Finsupp.single (1 : Fin 2) n : Exponent) 0 = 0 := by simp
  simp only [h, tsub_zero]
  split_ifs <;> rfl

private theorem remX_add (p : ArcPlane) : remX d p + X 0 ^ d * quotX d p = p :=
  sub_add_cancel _ _

private theorem quotX_mul_Y (p : ArcPlane) : quotX d (X 1 ^ n * p) = X 1 ^ n * quotX d p := by
  have h := remX_add (d := d) (X 1 ^ n * p)
  rw [remX_mul_Y] at h
  have h' : X 0 ^ d * quotX d (X 1 ^ n * p) = X 0 ^ d * (X 1 ^ n * quotX d p) := by
    linear_combination h - X 1 ^ n * remX_add (d := d) p
  exact mul_left_cancel₀ (pow_ne_zero _ (X_ne_zero _)) h'

private theorem coeffRect_mul_X (p : ArcPlane) : coeffRect n d (X 0 ^ d * p) = 0 := by
  funext c
  change (X 0 ^ d * p).coeff (cellExponent c) = 0
  rw [coeff_X_pow_mul, cellExponent_zero, ite_eq_right]
  exact not_le_of_gt (mem_rectangleCells.mp c.2).2

private theorem coeffRect_mul_Y (p : ArcPlane) : coeffRect n d (X 1 ^ n * p) = 0 := by
  funext c
  change (X 1 ^ n * p).coeff (cellExponent c) = 0
  rw [coeff_X_pow_mul, cellExponent_one, ite_eq_right]
  exact not_le_of_gt (mem_rectangleCells.mp c.2).1

/-- Division with remainder by `x ^ d` and `y ^ n`. -/
private theorem rectangle_division (p : ArcPlane) :
    arcSum _ (coeffRect n d p) + X 0 ^ d * quotX d p + X 1 ^ n * quotY n (remX d p) = p := by
  suffices h : arcSum _ (coeffRect n d p) + X 1 ^ n * quotY n (remX d p) = remX d p by
    rw [add_right_comm, h, remX_add]
  ext e : 1
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_arcSum, coeff_X_pow_mul]
  simp only [mem_rectangleCells]
  have h₁ (h) : coeffRect n d p ⟨(e 1, e 0), h⟩ = p.coeff e := by
    change p.coeff (cellExponent (e 1, e 0)) = _
    rw [cellExponent_roundTrip]
  have h₂ (h : n ≤ e 1) : (quotY n (remX d p)).coeff (e - Finsupp.single 1 n) =
      (remX d p).coeff e := by
    change (remX d p).coeff (Finsupp.single 1 n + (e - Finsupp.single 1 n)) = _
    rw [add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr h)]
  rw [coeff_remX] at h₂ ⊢
  simp only [h₁]
  split_ifs with h h' h'' h'' <;> first | omega | simp_all

/-- The ideal generated by `f` and `g`, closed for the `t`-adic topology. -/
def arcClosure (f g : ArcPlane) : Ideal ArcPlane :=
  ⨅ k : ℕ, Ideal.span {f, g} ⊔ Ideal.span {arcParameter ^ k}

theorem left_mem_arcClosure (f g : ArcPlane) : f ∈ arcClosure f g :=
  Ideal.mem_iInf.mpr fun _ ↦ Ideal.mem_sup_left (Ideal.subset_span (by simp))

theorem right_mem_arcClosure (f g : ArcPlane) : g ∈ arcClosure f g :=
  Ideal.mem_iInf.mpr fun _ ↦ Ideal.mem_sup_left (Ideal.subset_span (by simp))

/-- The ideal `arcClosure f g` is the smallest closed ideal that contains `f` and `g`. -/
theorem arcClosure_le {f g : ArcPlane} {I : Ideal ArcPlane} (hI : IsArcClosed I) (hf : f ∈ I)
    (hg : g ∈ I) : arcClosure f g ≤ I := fun p hp ↦ hI p fun k ↦
  sup_le_sup (Ideal.span_le.mpr (Set.pair_subset hf hg)) le_rfl (Ideal.mem_iInf.mp hp k)

/-- If `f` and `g` reduce to `x ^ d` and `y ^ n` modulo `t`, the monomials in the rectangle
with `n` rows of length `d` are a basis of the quotient by the closed ideal of `f` and `g`. -/
theorem hasMonomialBasis_arcClosure {f g : ArcPlane}
    (hf : ∃ q, X 0 ^ d - f = (PowerSeries.X : O) • q)
    (hg : ∃ q, X 1 ^ n - g = (PowerSeries.X : O) • q) :
    HasMonomialBasis (arcClosure f g) (rectangleCells n d) := by
  obtain ⟨f₁, hf⟩ := hf
  obtain ⟨g₁, hg⟩ := hg
  let ε : ArcPlane →ₗ[O] ArcPlane := LinearMap.mulLeft O f₁ ∘ₗ quotX d +
    LinearMap.mulLeft O g₁ ∘ₗ quotY n ∘ₗ remX d
  have hε (p) : ε p = f₁ * quotX d p + g₁ * quotY n (remX d p) := rfl
  choose N' hN' using fun c ↦ exists_linearMap_add_X_mul (LinearMap.proj c ∘ₗ coeffRect n d) ε
  let N : ArcPlane →ₗ[O] (rectangleCells n d → O) := LinearMap.pi N'
  have hN (p) : N p = coeffRect n d p + (PowerSeries.X : O) • N (ε p) := funext fun c ↦ hN' c p
  have hfN (p) : N (f * p) = 0 := by
    have h : f * p = X 0 ^ d * p - (PowerSeries.X : O) • (f₁ * p) := by
      rw [← smul_mul_assoc, ← hf]; ring
    rw [h, map_sub, hN, hε, coeffRect_mul_X, quotX_mul, remX_mul, map_zero, mul_zero, add_zero,
      map_smul, zero_add, sub_self]
  have hgN (p) : N (g * p) = (PowerSeries.X : O) • N (g * (f₁ * quotX d p)) := by
    have h : g * p = X 1 ^ n * p - (PowerSeries.X : O) • (g₁ * p) := by
      rw [← smul_mul_assoc, ← hg]; ring
    have h' : ε (X 1 ^ n * p) - g₁ * p = g * (f₁ * quotX d p) - f * (g₁ * quotX d p) := by
      rw [hε, quotX_mul_Y, remX_mul_Y, quotY_mul]
      have h₁ : X 1 ^ n * f₁ - X 0 ^ d * g₁ = g * f₁ - f * g₁ := by
        rw [smul_eq_C_mul] at hf hg
        linear_combination f₁ * hg - g₁ * hf
      linear_combination quotX d p * h₁ + g₁ * remX_add (d := d) p
    rw [h, map_sub, hN, coeffRect_mul_Y, zero_add, map_smul, ← smul_sub, ← map_sub, h', map_sub,
      hfN, sub_zero]
  have hgN' (p) : N (g * p) = 0 := by
    refine funext fun c ↦ eq_zero_of_forall_X_pow_dvd fun k ↦ ?_
    induction k generalizing p with
    | zero => simp
    | succ k ih =>
      rw [hgN, pow_succ']
      exact mul_dvd_mul_left _ (ih _)
  have hker (p) : N p = 0 ↔ p ∈ arcClosure f g := by
    constructor
    · intro hp
      rw [arcClosure, Ideal.mem_iInf]
      intro k
      suffices ∀ q, q - arcSum _ (N q) ∈ Ideal.span {f, g} ⊔ Ideal.span {arcParameter ^ k} by
        simpa [hp] using this p
      induction k with
      | zero => simp [Ideal.span_singleton_one]
      | succ k ih =>
        intro q
        obtain ⟨r, hr⟩ := mem_sup_arcParameter.mp (ih (ε q))
        refine mem_sup_arcParameter.mpr ⟨r, ?_⟩
        obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hr
        refine Ideal.mem_span_pair.mpr ⟨quotX d q + (PowerSeries.X : O) • a,
          quotY n (remX d q) + (PowerSeries.X : O) • b, ?_⟩
        have h := rectangle_division (n := n) (d := d) q
        rw [hN q, map_add, map_smul]
        rw [hε] at hab ⊢
        simp only [smul_eq_C_mul, pow_succ, map_mul] at hf hg hab ⊢
        linear_combination C PowerSeries.X * hab + h - quotX d q * hf - quotY n (remX d q) * hg
    · intro hp
      refine funext fun c ↦ eq_zero_of_forall_X_pow_dvd fun k ↦ ?_
      obtain ⟨q, hq⟩ := mem_sup_arcParameter.mp (Ideal.mem_iInf.mp hp k)
      obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hq
      have h : N (p - (PowerSeries.X ^ k : O) • q) = 0 := by
        rw [← hab, mul_comm a, mul_comm b, map_add, hfN, hgN', add_zero]
      rw [map_sub, map_smul, sub_eq_zero] at h
      rw [h]
      exact ⟨_, rfl⟩
  refine .of_linearMap N hker ?_
  convert Function.bijective_id
  funext v
  have hrem : remX d (arcSum _ v) = arcSum _ v := by
    ext e : 1
    rw [coeff_remX, coeff_arcSum]
    simp only [mem_rectangleCells]
    split_ifs <;> first | omega | rfl
  have hX : quotX d (arcSum _ v) = 0 := by
    have h := remX_add (d := d) (arcSum _ v)
    rw [hrem, add_eq_left] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (X_ne_zero _))
  have hY : quotY n (arcSum (rectangleCells n d) v) = 0 := by
    ext e : 1
    change (arcSum _ v).coeff (Finsupp.single 1 n + e) = 0
    rw [coeff_arcSum, dite_eq_right]
    simp [mem_rectangleCells]
  change N (arcSum _ v) = v
  rw [hN, hε, hrem, hX, hY, mul_zero, mul_zero, add_zero, map_zero, smul_zero, add_zero]
  funext c
  change (arcSum _ v).coeff (cellExponent c) = v c
  rw [coeff_arcSum]
  simp

end Rectangle

section Residual

/-- A square matrix that is the identity modulo `t` is invertible. -/
private theorem mulVec_bijective {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι O)
    (h : ∀ a b, PowerSeries.constantCoeff (M a b) = if a = b then 1 else 0) :
    Function.Bijective M.mulVec := by
  have hdet : IsUnit M.det := by
    have hM : PowerSeries.constantCoeff.mapMatrix M = 1 := by
      ext a b
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, h, Matrix.one_apply]
    rw [PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det, hM, Matrix.det_one]
    exact isUnit_one
  refine Function.bijective_iff_has_inverse.mpr ⟨M⁻¹.mulVec, fun v ↦ ?_, fun v ↦ ?_⟩
  · rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

variable {I J : Ideal ArcPlane} {S S' : Finset (ℕ × ℕ)} {n d : ℕ}

theorem arcSum_single (c : S) : arcSum S (Pi.single c 1) = arcMonomial c := by
  rw [arcSum, Fintype.linearCombination_apply_single, one_smul]

private theorem arcMonomial_mem_sup {k : ℕ} (hd : X 0 ^ d ∈ J ⊔ Ideal.span {arcParameter ^ k})
    (hn : X 1 ^ n ∈ J ⊔ Ideal.span {arcParameter ^ k}) {c : ℕ × ℕ} (hc : c ∉ rectangleCells n d) :
    arcMonomial c ∈ J ⊔ Ideal.span {arcParameter ^ k} := by
  rw [mem_rectangleCells, not_and_or, not_lt, not_lt] at hc
  rcases hc with h | h
  · exact Ideal.mul_mem_left _ _ (Ideal.mem_of_dvd _ (pow_dvd_pow _ h) hn)
  · exact Ideal.mul_mem_right _ _ (Ideal.mem_of_dvd _ (pow_dvd_pow _ h) hd)

/-- Let `J ≤ I`, let the monomials of a rectangle be a basis of the quotient by `J`, and let
the monomials at `S` be a basis of the quotient by `I`. Then the monomials at the opposite
cells of the complement of `S` are a basis of the quotient by the residual ideal `J : I`. An
element that multiplies `I` into `J` modulo `t ^ k` lies in the residual ideal modulo `t ^ k`. -/
theorem HasMonomialBasis.residual (hJ : HasMonomialBasis J (rectangleCells n d))
    (hI : HasMonomialBasis I S) (hJI : J ≤ I) (hn0 : 0 < n) (hd0 : 0 < d)
    (hd : X 0 ^ d ∈ J ⊔ Ideal.span {arcParameter ^ 1})
    (hn : X 1 ^ n ∈ J ⊔ Ideal.span {arcParameter ^ 1})
    (hS : ∀ c ∉ S, arcMonomial c ∈ I ⊔ Ideal.span {arcParameter ^ 1})
    (hS' : ∀ c, c ∈ S' ↔ c ∈ rectangleCells n d ∧ (n - 1 - c.1, d - 1 - c.2) ∉ S) :
    HasMonomialBasis (J.colon I) S' ∧ ∀ k p, (∀ q ∈ I, p * q ∈ J ⊔ Ideal.span {arcParameter ^ k}) →
      p ∈ J.colon I ⊔ Ideal.span {arcParameter ^ k} := by
  classical
  obtain ⟨N, hN, hkerN, hNsum⟩ := hJ.exists_normalForm
  obtain ⟨P, hP, hkerP, hPsum⟩ := hI.exists_normalForm
  have hdvd {k p} : p ∈ J ⊔ Ideal.span {arcParameter ^ k} ↔ ∀ c, PowerSeries.X ^ k ∣ N p c :=
    HasMonomialBasis.mem_sup_iff hN hkerN
  let corner : rectangleCells n d := ⟨(n - 1, d - 1), by rw [mem_rectangleCells]; omega⟩
  let τ : ArcPlane →ₗ[O] O := LinearMap.proj corner ∘ₗ N
  let opp (c : ℕ × ℕ) : ℕ × ℕ := (n - 1 - c.1, d - 1 - c.2)
  have hopp {c} (hc : c ∈ rectangleCells n d) : opp c ∈ rectangleCells n d := by
    rw [mem_rectangleCells] at hc ⊢
    exact ⟨by dsimp [opp]; omega, by dsimp [opp]; omega⟩
  have hopp' {c} (hc : c ∈ rectangleCells n d) : opp (opp c) = c := by
    rw [mem_rectangleCells] at hc
    ext <;> dsimp [opp] <;> omega
  have hτmon (c c' : ℕ × ℕ) (hc : c ∈ rectangleCells n d) :
      PowerSeries.constantCoeff (τ (arcMonomial c' * arcMonomial (opp c))) =
        if c = c' then 1 else 0 := by
    have hiff : c' + opp c = (n - 1, d - 1) ↔ c = c' := by
      rw [mem_rectangleCells] at hc
      simp only [opp, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
      omega
    rw [arcMonomial_mul]
    by_cases h : c' + opp c ∈ rectangleCells n d
    · change PowerSeries.constantCoeff (N _ corner) = _
      rw [← arcSum_single ⟨_, h⟩, hNsum, Pi.single_apply]
      simp only [corner, Subtype.mk.injEq, eq_comm (a := (n - 1, d - 1)), hiff]
      split_ifs <;> simp
    · rw [ite_eq_right fun he ↦ h (hiff.mpr he ▸ corner.2), ← PowerSeries.X_dvd_iff,
        ← pow_one PowerSeries.X]
      exact hdvd.mp (arcMonomial_mem_sup hd hn h) corner
  have hnondeg {z} (hz : ∀ c ∈ rectangleCells n d, τ (z * arcMonomial c) = 0) : z ∈ J := by
    let M : Matrix (rectangleCells n d) (rectangleCells n d) O :=
      fun c c' ↦ τ (arcMonomial c' * arcMonomial (opp c))
    have hM : M.mulVec (N z) = 0 := by
      funext c
      have h : (z - arcSum _ (N z)) * arcMonomial (opp c) ∈ J := J.mul_mem_right _ (hN z)
      rw [← hkerN, sub_mul, map_sub, sub_eq_zero] at h
      have h' := hz (opp c) (hopp c.2)
      change N _ corner = 0 at h'
      rw [h, arcSum_apply, Finset.sum_mul, map_sum, Finset.sum_apply] at h'
      rw [Pi.zero_apply, ← h']
      refine Finset.sum_congr rfl fun c' _ ↦ ?_
      rw [smul_mul_assoc, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
      rfl
    rw [← hkerN]
    exact (mulVec_bijective M fun c c' ↦ by
      simpa only [Subtype.ext_iff] using hτmon c c' c.2).injective
        (hM.trans (Matrix.mulVec_zero M).symm)
  let E : ArcPlane →ₗ[O] ArcPlane := LinearMap.id - arcSum S ∘ₗ P
  have hE (q) : E q = q - arcSum S (P q) := rfl
  have hEmem (q) : E q ∈ I := hP q
  have hEid {q} (hq : q ∈ I) : E q = q := by rw [hE, (hkerP q).mpr hq, map_zero, sub_zero]
  have hEmon {c} (hc : c ∈ S) : E (arcMonomial c) = 0 := by
    rw [hE, ← arcSum_single ⟨c, hc⟩, hPsum, sub_self]
  let Φ : ArcPlane →ₗ[O] (S' → O) := LinearMap.pi fun c ↦
    τ ∘ₗ LinearMap.mulRight O (E (arcMonomial (opp c)))
  have hΦ (p c) : Φ p c = τ (p * E (arcMonomial (opp c))) := rfl
  have hker (p) : Φ p = 0 ↔ p ∈ J.colon I := by
    rw [Submodule.mem_colon]
    constructor
    · intro hp
      have hτ : ∀ q ∈ I, τ (p * q) = 0 := by
        intro q hq
        have h : q - E (arcSum _ (N q)) ∈ J := by
          rw [← hEid hq, ← map_sub, hEid hq, hEid (hJI (hN q))]
          exact hN q
        have h' := (hkerN _).mpr (J.mul_mem_left p h)
        rw [mul_sub, map_sub, sub_eq_zero] at h'
        change N _ corner = 0
        rw [h', arcSum_apply, map_sum, Finset.mul_sum, map_sum, Finset.sum_apply]
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        rw [map_smul, mul_smul_comm, map_smul, Pi.smul_apply]
        by_cases hc : c.1 ∈ S
        · rw [hEmon hc, mul_zero, map_zero, Pi.zero_apply, smul_zero]
        · have h₁ : opp c ∈ S' := (hS' _).mpr ⟨hopp c.2, by
            change opp (opp c) ∉ S
            rwa [hopp' c.2]⟩
          have h₂ := congrFun hp ⟨_, h₁⟩
          rw [hΦ, hopp' c.2] at h₂
          change _ • τ _ = 0
          rw [h₂, Pi.zero_apply, smul_zero]
      intro q hq
      refine hnondeg fun c _ ↦ ?_
      rw [smul_eq_mul, mul_assoc]
      exact hτ _ (I.mul_mem_right _ hq)
    · intro hp
      funext c
      have h := (hkerN _).mpr (hp _ (hEmem (arcMonomial (opp c))))
      exact congrFun h corner
  have hbij : Function.Bijective (Φ ∘ₗ arcSum S') := by
    let M : Matrix S' S' O := fun c c' ↦ τ (arcMonomial c' * E (arcMonomial (opp c)))
    have hM : ⇑(Φ ∘ₗ arcSum S') = M.mulVec := by
      funext v c
      rw [LinearMap.comp_apply, hΦ, arcSum_apply, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun c' _ ↦ ?_
      rw [smul_mul_assoc, map_smul, smul_eq_mul, mul_comm]
    rw [hM]
    refine mulVec_bijective M fun c c' ↦ ?_
    obtain ⟨hc, hcS⟩ := (hS' c).mp c.2
    obtain ⟨q, hq⟩ := mem_sup_arcParameter.mp (hS _ hcS)
    have h : E (arcMonomial (opp c)) = arcMonomial (opp c) - (PowerSeries.X : O) •
        (q - E q) := by
      have := hEid hq
      rw [map_sub, map_smul, pow_one] at this
      rw [smul_sub]
      linear_combination this
    change PowerSeries.constantCoeff (τ _) = _
    rw [h, mul_sub, map_sub, map_sub, hτmon c c' hc, mul_smul_comm, map_smul, smul_eq_mul, map_mul,
      PowerSeries.constantCoeff_X, zero_mul, sub_zero]
    simp only [Subtype.ext_iff]
  refine ⟨.of_linearMap Φ hker hbij, fun k p hp ↦ ?_⟩
  have h (c) : PowerSeries.X ^ k ∣ Φ p c := hdvd.mp (hp _ (hEmem _)) corner
  choose w hw using h
  obtain ⟨v, hv⟩ := hbij.surjective w
  refine mem_sup_arcParameter.mpr ⟨arcSum S' v, (hker _).mp ?_⟩
  change Φ (arcSum S' v) = w at hv
  rw [map_sub, map_smul, hv, sub_eq_zero]
  exact funext hw

end Residual

section Union

variable {I : Ideal ArcPlane} {S : Finset (ℕ × ℕ)}

/-- After adding a high power of `t`, an element generates with `I` a power of `t`. -/
private theorem HasMonomialBasis.exists_arcParameter_pow_mem (hI : HasMonomialBasis I S)
    (g : ArcPlane) (m : ℕ) :
    ∃ k ≥ m, ∃ N, arcParameter ^ N ∈ I ⊔ Ideal.span {g + arcParameter ^ k} := by
  have : Module.Finite O (ArcPlane ⧸ I) :=
    .of_basis (Module.Basis.mk hI.independent hI.span.ge)
  obtain ⟨χ, hχ, hg⟩ := Algebra.IsIntegral.isIntegral (R := O) (Ideal.Quotient.mk I g)
  have hg' : Polynomial.aeval g χ ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← hg]
    exact (Polynomial.hom_eval₂ χ (algebraMap O ArcPlane) (Ideal.Quotient.mk I) g)
  obtain ⟨k, hk, hroot⟩ : ∃ k ≥ m, χ.eval (-PowerSeries.X ^ k) ≠ 0 := by
    by_contra! h
    refine hχ.ne_zero (χ.eq_zero_of_infinite_isRoot (Set.infinite_of_injective_forall_mem
      (f := fun k ↦ (-PowerSeries.X ^ (m + k) : O)) (fun a b hab ↦ ?_)
      fun k ↦ h _ (Nat.le_add_right _ _)))
    have h := congrArg (PowerSeries.coeff (m + a)) (neg_injective hab)
    simpa [PowerSeries.coeff_X_pow] using h
  obtain ⟨N, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hroot
    PowerSeries.X_irreducible
  refine ⟨k, hk, N, ?_⟩
  have hdvd := Polynomial.sub_dvd_eval_sub g (C (-PowerSeries.X ^ k)) (χ.map C)
  rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.eval₂_at_apply, map_neg, map_pow,
    sub_neg_eq_add] at hdvd
  have h : C (χ.eval (-PowerSeries.X ^ k)) ∈ I ⊔ Ideal.span {g + arcParameter ^ k} := by
    rw [← sub_sub_cancel (Polynomial.eval₂ C g χ) (C _)]
    exact sub_mem (Ideal.mem_sup_left hg')
      (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr hdvd))
  have hN : arcParameter ^ N = C (χ.eval (-PowerSeries.X ^ k)) * C u.1 := by
    rw [arcParameter, ← map_pow, ← hu, map_mul]
  exact hN ▸ Ideal.mul_mem_right _ _ h

/-- If `b` is a power of `t` modulo `I`, then a multiple of `t ^ 2 * b` can be added to `g`
such that the result generates with `I` a power of `t`. -/
private theorem HasMonomialBasis.exists_perturbation (hI : HasMonomialBasis I S) (g : ArcPlane)
    {b b' : ArcPlane} {M : ℕ} (hb' : b' ∈ I) (hb : b + b' = arcParameter ^ M) :
    ∃ e N, arcParameter ^ N ∈ I ⊔ Ideal.span {g + arcParameter ^ (e + 2) * b} := by
  obtain ⟨k, hk, N, hN⟩ := hI.exists_arcParameter_pow_mem g (M + 2)
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hk
  refine ⟨e, N, IsConcreteLE.le_iff.mp
    (sup_le le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr ?_)) hN⟩
  have h : g + arcParameter ^ (M + 2 + e) =
      arcParameter ^ (e + 2) * b' + (g + arcParameter ^ (e + 2) * b) := by
    rw [show M + 2 + e = (e + 2) + M by ring, pow_add _ (e + 2), ← hb]
    ring
  rw [h]
  exact Submodule.add_mem_sup (I.mul_mem_left _ hb') (Ideal.mem_span_singleton_self _)

/-- An inclusion of residual ideals. A power of `t` lies in the sum of `J` and the closed ideal
of `f` and `G`, so `G` is not a zero divisor modulo `J`. -/
private theorem colon_le_colon {f G : ArcPlane} {J K I' : Ideal ArcPlane} {S₁ : Finset (ℕ × ℕ)}
    (hJ : HasMonomialBasis J S₁) (hN : ∃ N, arcParameter ^ N ∈ J ⊔ arcClosure f G) (hf : f ∈ J)
    (hK : K ≤ J) (hG : ∀ q ∈ I, q * G ∈ I') : K.colon I' ≤ J.colon I := by
  intro p hp
  rw [Submodule.mem_colon] at hp ⊢
  intro q hq
  obtain ⟨N, hN⟩ := hN
  refine hJ.mem_of_smul_mem (k := N) ?_
  have h : arcClosure f G ≤ J.colon {p • q} := by
    refine arcClosure_le (hJ.isArcClosed.colon _) ?_ ?_ <;> rw [Submodule.mem_colon_singleton]
    · exact J.mul_mem_right _ hf
    · rw [smul_smul, mul_comm, mul_smul, smul_eq_mul (a := G), mul_comm G]
      exact hK (hp _ (hG q hq))
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hN
  rw [X_pow_smul_eq, ← hab, add_mul]
  exact add_mem (J.mul_mem_right _ ha) (Submodule.mem_colon_singleton.mp (h hb))

/-- If a power of `t` lies in the sum of the closed ideals of `(f, g)` and `(f, g')`, then the
three residual ideals have the properties of an arc in the union graph. -/
private theorem residual_union {I : Role → Ideal ArcPlane} {S : Role → Finset (ℕ × ℕ)}
    {f g g' : ArcPlane} (h₁ : HasMonomialBasis (arcClosure f g) (S .left))
    (h₂ : HasMonomialBasis (arcClosure f g') (S .right))
    (h₃ : HasMonomialBasis (arcClosure f (g * g')) (S .output))
    (hN : ∃ N, arcParameter ^ N ∈ arcClosure f g ⊔ arcClosure f g')
    (hg : g ∈ I .left) (hg' : g' ∈ I .right) (hmul : I .left * I .right ≤ I .output)
    (hle : I .output ≤ I .left ⊓ I .right) :
    (∃ N, arcParameter ^ N ∈
      (arcClosure f g).colon (I .left) ⊔ (arcClosure f g').colon (I .right)) ∧
    (arcClosure f g).colon (I .left) * (arcClosure f g').colon (I .right) ≤
      (arcClosure f (g * g')).colon (I .output) ∧
    (arcClosure f (g * g')).colon (I .output) ≤
      (arcClosure f g).colon (I .left) ⊓ (arcClosure f g').colon (I .right) := by
  have hcolon (J K : Ideal ArcPlane) : J ≤ J.colon K := fun p hp ↦
    Submodule.mem_colon.mpr fun _ _ ↦ J.mul_mem_right _ hp
  have hprod {a b} (ha : a ∈ arcClosure f g) (hb : b ∈ arcClosure f g') :
      a * b ∈ arcClosure f (g * g') := by
    have hf := left_mem_arcClosure f (g * g')
    have h : arcClosure f g' ≤ (arcClosure f (g * g')).colon {g} := by
      refine arcClosure_le (h₃.isArcClosed.colon _) ?_ ?_ <;>
        rw [Submodule.mem_colon_singleton, smul_eq_mul]
      · exact Ideal.mul_mem_right _ _ hf
      · exact mul_comm g g' ▸ right_mem_arcClosure f (g * g')
    have h' : arcClosure f g ≤ (arcClosure f (g * g')).colon {b} := by
      refine arcClosure_le (h₃.isArcClosed.colon _) ?_ ?_ <;>
        rw [Submodule.mem_colon_singleton, smul_eq_mul]
      · exact Ideal.mul_mem_right _ _ hf
      · exact mul_comm b g ▸ Submodule.mem_colon_singleton.mp (h hb)
    exact Submodule.mem_colon_singleton.mp (h' ha)
  refine ⟨?_, ?_, le_inf ?_ ?_⟩
  · obtain ⟨N, hN⟩ := hN
    exact ⟨N, IsConcreteLE.le_iff.mp (sup_le_sup (hcolon _ _) (hcolon _ _)) hN⟩
  · rw [Ideal.mul_le]
    intro r hr s hs
    rw [Submodule.mem_colon] at hr hs ⊢
    intro q hq
    obtain ⟨N, hN⟩ := hN
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hN
    refine h₃.mem_of_smul_mem (k := N) ?_
    rw [X_pow_smul_eq, ← hab, add_mul]
    refine add_mem ?_ ?_
    · have h := hprod ha (Ideal.mul_mem_left _ r (hs q (hle hq).2))
      simpa only [smul_eq_mul, mul_assoc] using h
    · have h := hprod (Ideal.mul_mem_left _ s (hr q (hle hq).1)) hb
      convert h using 1
      simp only [smul_eq_mul]
      ring
  · exact colon_le_colon h₁ hN (left_mem_arcClosure f g)
      (arcClosure_le h₁.isArcClosed (left_mem_arcClosure f g)
        (Ideal.mul_mem_right _ _ (right_mem_arcClosure f g)))
      fun q hq ↦ hmul (Ideal.mul_mem_mul hq hg')
  · exact colon_le_colon h₂ (sup_comm (arcClosure f g) _ ▸ hN) (left_mem_arcClosure f g')
      (arcClosure_le h₂.isArcClosed (left_mem_arcClosure f g')
        (Ideal.mul_mem_left _ _ (right_mem_arcClosure f g')))
      fun q hq ↦ hmul (mul_comm g q ▸ Ideal.mul_mem_mul hg hq)

/-- Let `I r` be the ideals of an arc in the union graph. Let `f` in the ideal of the output
reduce to `x ^ d` modulo `t`, and let `y ^ m r` lie in the ideals of the inputs modulo `t ^ 2`.
Then there are ideals `J r` in `I r` such that the monomials of the rectangles are bases of the
quotients and the residual ideals have the properties of an arc in the union graph. -/
theorem exists_rectangleIdeals {I : Role → Ideal ArcPlane} {S : Role → Finset (ℕ × ℕ)}
    {m : Role → ℕ} {d : ℕ} {f : ArcPlane} (hI : ∀ r, HasMonomialBasis (I r) (S r))
    (hcop : ∃ N, arcParameter ^ N ∈ I .left ⊔ I .right)
    (hmul : I .left * I .right ≤ I .output) (hle : I .output ≤ I .left ⊓ I .right)
    (hm : m .output = m .left + m .right) (hf : f ∈ I .output)
    (hfd : ∃ q, X 0 ^ d - f = (PowerSeries.X : O) • q)
    (hg : ∀ r, r ≠ .output → X 1 ^ m r ∈ I r ⊔ Ideal.span {arcParameter ^ 2}) :
    ∃ J : Role → Ideal ArcPlane, (∀ r, HasMonomialBasis (J r) (rectangleCells (m r) d) ∧ J r ≤ I r ∧
      f ∈ J r ∧ X 1 ^ m r ∈ J r ⊔ Ideal.span {arcParameter ^ 2}) ∧
      (∃ N, arcParameter ^ N ∈ (J .left).colon (I .left) ⊔ (J .right).colon (I .right)) ∧
      (J .left).colon (I .left) * (J .right).colon (I .right) ≤ (J .output).colon (I .output) ∧
      (J .output).colon (I .output) ≤
        (J .left).colon (I .left) ⊓ (J .right).colon (I .right) := by
  have hstd {k : ℕ} {g q : ArcPlane} (h : X 1 ^ k - g = (PowerSeries.X ^ 2 : O) • q) :
      HasMonomialBasis (arcClosure f g) (rectangleCells k d) :=
    hasMonomialBasis_arcClosure hfd ⟨(PowerSeries.X : O) • q, by rw [h, smul_smul, sq]⟩
  obtain ⟨M, hM⟩ := hcop
  obtain ⟨b, hb, b', hb', hbM⟩ := Submodule.mem_sup.mp hM
  obtain ⟨q₁, hq₁⟩ := mem_sup_arcParameter.mp (hg .left (by decide))
  obtain ⟨q₂, hq₂⟩ := mem_sup_arcParameter.mp (hg .right (by decide))
  set g₁ := X 1 ^ m .left - (PowerSeries.X ^ 2 : O) • q₁
  set g₂ := X 1 ^ m .right - (PowerSeries.X ^ 2 : O) • q₂
  obtain ⟨e₁, N₁, hN₁⟩ := (hI .right).exists_perturbation g₁ hb' hbM
  let G₁ := g₁ + arcParameter ^ (e₁ + 2) * b
  have hG₁ : G₁ ∈ I .left := add_mem hq₁ (Ideal.mul_mem_left _ _ hb)
  have hG₁' : X 1 ^ m .left - G₁ = (PowerSeries.X ^ 2 : O) • (q₁ - arcParameter ^ e₁ * b) := by
    simp only [G₁, g₁, smul_sub, X_pow_smul_eq]
    ring
  obtain ⟨a, ha, a', ha', haN⟩ := Submodule.mem_sup.mp hN₁
  have ha'' : a' ∈ arcClosure f G₁ :=
    (Ideal.span_singleton_le_iff_mem _).mpr (right_mem_arcClosure f G₁) ha'
  obtain ⟨e₂, N₂, hN₂⟩ := (hstd hG₁').exists_perturbation g₂ ha'' haN
  let G₂ := g₂ + arcParameter ^ (e₂ + 2) * a
  have hG₂ : G₂ ∈ I .right := add_mem hq₂ (Ideal.mul_mem_left _ _ ha)
  have hG₂' : X 1 ^ m .right - G₂ = (PowerSeries.X ^ 2 : O) • (q₂ - arcParameter ^ e₂ * a) := by
    simp only [G₂, g₂, smul_sub, X_pow_smul_eq]
    ring
  have hG₃' : X 1 ^ m .output - G₁ * G₂ = (PowerSeries.X ^ 2 : O) •
      ((q₁ - arcParameter ^ e₁ * b) * X 1 ^ m .right + G₁ * (q₂ - arcParameter ^ e₂ * a)) := by
    rw [smul_add, ← smul_mul_assoc, ← hG₁', ← mul_smul_comm, ← hG₂', hm, pow_add]
    ring
  have hle' : ∀ r, f ∈ I r := by
    rintro (_ | _ | _)
    exacts [(hle hf).1, (hle hf).2, hf]
  have hJ {r : Role} {g q : ArcPlane} (h : X 1 ^ m r - g = (PowerSeries.X ^ 2 : O) • q)
      (hg : g ∈ I r) : HasMonomialBasis (arcClosure f g) (rectangleCells (m r) d) ∧
        arcClosure f g ≤ I r ∧ f ∈ arcClosure f g ∧
          X 1 ^ m r ∈ arcClosure f g ⊔ Ideal.span {arcParameter ^ 2} :=
    ⟨hstd h, arcClosure_le (hI r).isArcClosed (hle' r) hg, left_mem_arcClosure f g,
      mem_sup_arcParameter.mpr ⟨q, by rw [← h, sub_sub_cancel]; exact right_mem_arcClosure f g⟩⟩
  refine ⟨fun
    | .left => arcClosure f G₁
    | .right => arcClosure f G₂
    | .output => arcClosure f (G₁ * G₂), ?_, ?_⟩
  · rintro (_ | _ | _)
    exacts [hJ hG₁' hG₁, hJ hG₂' hG₂, hJ hG₃' (hmul (Ideal.mul_mem_mul hG₁ hG₂))]
  · exact residual_union (S := fun r ↦ rectangleCells (m r) d) (hstd hG₁') (hstd hG₂')
      (hstd hG₃') ⟨N₂, IsConcreteLE.le_iff.mp (sup_le_sup le_rfl
        ((Ideal.span_singleton_le_iff_mem _).mpr (right_mem_arcClosure f G₂))) hN₂⟩
      hG₁ hG₂ hmul hle

end Union

end QtSelection.ContentRule
