import QtSelection.ContentRule.RowSumsFamily
import QtSelection.Geometry.AffineFamily.Containment

/-!
# Degeneration of tangent vectors of a disjoint union to a row sum

Let `S` be the row sum of `U` and `V`. Tangent vectors of the union graphs of `U` and `V`, with
first-order parts `G i` of the row generators of the union at `0` and `1` compatible with both,
give a family over the polynomials in `c`. Its fibre at `c ≠ 0` is a tangent vector of the union
graph of the disjoint union of `U` at `0` and `V` at `c`. Its fibre at `c = 0` is a tangent vector
of the union graph of `S` whose row generators have the top parts in `x` of the `G i` as
first-order parts.
-/

noncomputable section

namespace QtSelection.ContentRule

open MvPolynomial TrivSqZeroExt Geometry Geometry.MonomialTangent Geometry.Replication
  DualPolynomial RowPolynomials

local notation "P" => MvPolynomial (Fin 2) ℂ
local notation "R" => Polynomial ℂ

section Role

private theorem dualScale_symm_apply {B : Type*} [CommRing B] [Algebra ℂ B] {t : ℂ} {ht : t ≠ 0}
    (z : DualNumber B) : (dualScale B t ht).toRingEquiv.symm z = inl z.fst + inr (t⁻¹ • z.snd) :=
  rfl

private theorem dualNumberCongr_symm_apply {B C : Type*} [CommRing B] [CommRing C] (e : B ≃+* C)
    (v : DualNumber C) : (dualNumberCongr e).symm v = ⟨e.symm v.fst, e.symm v.snd⟩ := rfl

private theorem mem_map_ringEquiv {A B : Type*} [CommRing A] [CommRing B] (f : A ≃+* B)
    (K : Ideal A)
    (x : B) : x ∈ K.map f.toRingHom ↔ f.symm x ∈ K := by
  change x ∈ K.map (f : A →+* B) ↔ _
  rw [Ideal.map_comap_of_equiv]
  rfl

private theorem inr_mem_idealOfHom {I : Ideal P} (φ : I →ₗ[P] P ⧸ I) (q : P) :
    (inr q : DualNumber P) ∈ idealOfHom I φ ↔ q ∈ I :=
  (IsTangentLift.idealOfHom I φ).inr_mem_iff q

private theorem xAffine_congr {a b a' b' : ℂ} {ha : a ≠ 0} {ha' : a' ≠ 0} (h : a = a') (h' : b = b')
    (p : P) : xAffine a b ha p = xAffine a' b' ha' p := by
  subst h h'
  rfl

variable (μ ν : YoungDiagram) (φμ : diagramIdeal ℂ μ →ₗ[P] P ⧸ diagramIdeal ℂ μ)
  (φν : diagramIdeal ℂ ν →ₗ[P] P ⧸ diagramIdeal ℂ ν)

/-- The translation `x ↦ x - 1`. -/
private abbrev shiftBack : P ≃ₐ[ℂ] P := (xAffine 1 1 one_ne_zero).symm

/-- The split ideal of the union of the tangent families at `0` and at `1`. -/
private def unionSplit : Ideal (DualNumber P) :=
  idealOfHom (diagramIdeal ℂ μ) φμ ⊓
    (idealOfHom (diagramIdeal ℂ ν) φν).map (dualNumberCongr shiftBack.toRingEquiv).toRingHom

/-- The split ideal of the union after moving the second point to `c₀` and scaling the first
order part by `c₀ ^ N`. -/
private def scaledSplit (N : ℤ) {c₀ : ℂ} (hc : c₀ ≠ 0) : Ideal (DualNumber P) :=
  ((unionSplit μ ν φμ φν).map (dualScale P (c₀ ^ N) (zpow_ne_zero N hc)).toRingHom).map
    (dualNumberCongr (xAffine c₀ 0 hc).symm.toRingEquiv).toRingHom

variable {μ ν φμ φν} (N : ℤ) (G : ℕ → P)

/-- The conditions on the first-order parts `G i` of the row generators of the union. -/
structure UnionData : Prop where
  left (i : ℕ) : components (unionRowGen 1 μ ν i) (G i) ∈ idealOfHom (diagramIdeal ℂ μ) φμ
  right (i : ℕ) : components (xAffine 1 1 one_ne_zero (unionRowGen 1 μ ν i))
    (xAffine 1 1 one_ne_zero (G i)) ∈ idealOfHom (diagramIdeal ℂ ν) φν
  degree (i : ℕ) : ∀ d ∈ (G i).support, (d 0 : ℤ) ≤ μ.rowLen i + ν.rowLen i + N

variable {N G}

private theorem UnionData.mem_unionSplit (h : UnionData (φμ := φμ) (φν := φν) N G) (i : ℕ) :
    components (unionRowGen 1 μ ν i) (G i) ∈ unionSplit μ ν φμ φν := by
  refine ⟨h.left i, ?_⟩
  have he : components (unionRowGen 1 μ ν i) (G i) = dualNumberCongr shiftBack.toRingEquiv
      (components (xAffine 1 1 one_ne_zero (unionRowGen 1 μ ν i))
        (xAffine 1 1 one_ne_zero (G i))) := by
    apply TrivSqZeroExt.ext
    · exact ((xAffine 1 1 one_ne_zero).symm_apply_apply _).symm
    · exact ((xAffine 1 1 one_ne_zero).symm_apply_apply _).symm
  rw [he]
  exact Ideal.mem_map_of_mem _ (h.right i)

private theorem UnionData.mem_scaledSplit (h : UnionData (φμ := φμ) (φν := φν) N G) {c₀ : ℂ}
    (hc : c₀ ≠ 0) (i : ℕ) :
    components (unionRowGen c₀ μ ν i)
      (MvPolynomial.map (Polynomial.evalRingHom c₀) (homog (μ.rowLen i + ν.rowLen i + N) (G i))) ∈
        scaledSplit μ ν φμ φν N hc := by
  have hm := Ideal.mem_map_of_mem (dualNumberCongr (xAffine c₀ 0 hc).symm.toRingEquiv).toRingHom
    (Ideal.mem_map_of_mem (dualScale P (c₀ ^ N) (zpow_ne_zero N hc)).toRingHom
      (h.mem_unionSplit i))
  have he : components (unionRowGen c₀ μ ν i)
      (MvPolynomial.map (Polynomial.evalRingHom c₀) (homog (μ.rowLen i + ν.rowLen i + N) (G i))) =
        inl (C (c₀ ^ (μ.rowLen i + ν.rowLen i))) *
      dualNumberCongr (xAffine c₀ 0 hc).symm.toRingEquiv
        (dualScale P (c₀ ^ N) (zpow_ne_zero N hc) (components (unionRowGen 1 μ ν i) (G i))) := by
    apply TrivSqZeroExt.ext
    · simp only [fst_mul, fst_inl, dualNumberCongr_fst, dualScale_fst, AlgEquiv.coe_toRingEquiv,
        components_fst]
      exact unionRowGen_eq_scale hc μ ν i
    · simp only [snd_mul, fst_inl, snd_inl, dualNumberCongr_snd, dualNumberCongr_fst,
        dualScale_fst, dualScale_snd, AlgEquiv.coe_toRingEquiv, components_snd, components_fst]
      rw [map_homog hc (h.degree i)]
      have hC : (xAffine c₀ 0 hc).symm (C (c₀ ^ N)) = C (c₀ ^ N) :=
        (xAffine c₀ 0 hc).symm.commutes _
      simp only [smul_eq_C_mul, map_mul, hC, zpow_add₀ hc, zpow_natCast, C_pow, pow_add,
        smul_zero, add_zero]
      ring
  rw [he]
  exact (scaledSplit μ ν φμ φν N hc).mul_mem_left _ hm

private theorem mem_planeIdeal_of_inr_mem {N : ℤ} {c₀ : ℂ} (hc : c₀ ≠ 0) {q : P}
    (hq : (inr q : DualNumber P) ∈ scaledSplit μ ν φμ φν N hc) :
    q ∈ (productAtCentres ℂ 0 c₀ μ ν).planeIdeal := by
  set t := c₀ ^ N
  have ht : t ≠ 0 := zpow_ne_zero N hc
  have he : (inr q : DualNumber P) = (dualNumberCongr (xAffine c₀ 0 hc).symm.toRingEquiv)
      ((dualScale P t ht).toRingEquiv (inr (t⁻¹ • xAffine c₀ 0 hc q))) := by
    apply TrivSqZeroExt.ext
    · simp
    · simp [smul_smul, inv_mul_cancel₀ ht]
  rw [he, scaledSplit, mem_map_ringEquiv, RingEquiv.symm_apply_apply, mem_map_ringEquiv,
    RingEquiv.symm_apply_apply, unionSplit, Submodule.mem_inf] at hq
  obtain ⟨h1, h2⟩ := hq
  rw [inr_mem_idealOfHom] at h1
  have he2 : (inr (t⁻¹ • xAffine c₀ 0 hc q) : DualNumber P) =
      dualNumberCongr shiftBack.toRingEquiv (inr (t⁻¹ • xAffine c₀ c₀ hc q)) := by
    apply TrivSqZeroExt.ext
    · simp
    · have hx : xAffine 1 1 one_ne_zero (xAffine c₀ 0 hc q) = xAffine c₀ c₀ hc q := by
        rw [xAffine_xAffine]
        exact xAffine_congr (by ring) (by ring) q
      simp only [snd_inr, dualNumberCongr_snd, AlgEquiv.coe_toRingEquiv]
      rw [eq_comm, AlgEquiv.symm_apply_eq, map_smul, hx]
  rw [he2, mem_map_ringEquiv, RingEquiv.symm_apply_apply, inr_mem_idealOfHom] at h2
  have hs {I : Ideal P} {p : P} (hp : t⁻¹ • p ∈ I) : p ∈ I := by
    have := I.mul_mem_left (C t) hp
    rwa [smul_eq_C_mul, ← mul_assoc, ← C_mul, mul_inv_cancel₀ ht, C_1, one_mul] at this
  exact mem_productAtCentres hc (hs h1) (hs h2)

end Role

section Family

variable {μ ν : YoungDiagram} {φμ : diagramIdeal ℂ μ →ₗ[P] P ⧸ diagramIdeal ℂ μ}
  {φν : diagramIdeal ℂ ν →ₗ[P] P ⧸ diagramIdeal ℂ ν} (N : ℤ) (G : ℕ → P)

variable (μ ν) in
/-- The ideal of the first-order family over the polynomials in `c`. -/
private def familySplit : Ideal (DualNumber (MvPolynomial (Fin 2) R)) :=
  Ideal.span (Set.range fun i ↦ components (unionRowGen (Polynomial.X : R) μ ν i)
    (homog (μ.rowLen i + ν.rowLen i + N) (G i)))

private theorem map_familySplit (c₀ : ℂ) :
    (familySplit μ ν N G).map (mapDualRingHom (MvPolynomial.map (Polynomial.evalRingHom c₀))) =
      Ideal.span (Set.range fun i ↦ components (unionRowGen c₀ μ ν i)
        (MvPolynomial.map (Polynomial.evalRingHom c₀) (homog (μ.rowLen i + ν.rowLen i + N)
          (G i)))) := by
  rw [familySplit, Ideal.map_span, ← Set.range_comp]
  refine congrArg Ideal.span (congrArg Set.range (funext fun i ↦ ?_))
  simp [map_unionRowGen]

variable {N G}

private theorem UnionData.familySplit_map_le (h : UnionData (φμ := φμ) (φν := φν) N G) {c₀ : ℂ}
    (hc : c₀ ≠ 0) :
    (familySplit μ ν N G).map (mapDualRingHom (MvPolynomial.map (Polynomial.evalRingHom c₀))) ≤
      scaledSplit μ ν φμ φν N hc := by
  rw [map_familySplit, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  exact h.mem_scaledSplit hc i

private theorem isTangentLift_span {B : Type*} [CommRing B] (g h : ℕ → B)
    (hinr : ∀ c, inr c ∈ Ideal.span (Set.range fun i ↦ components (g i) (h i)) →
      c ∈ Ideal.span (Set.range g)) :
    IsTangentLift (Ideal.span (Set.range g))
      (Ideal.span (Set.range fun i ↦ components (g i) (h i))) where
  exists_mem_iff b := by
    have key (z : DualNumber B) (hz : z ∈ Ideal.span (Set.range fun i ↦ components (g i) (h i))) :
        z.fst ∈ Ideal.span (Set.range g) := by
      induction hz using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        exact Ideal.subset_span ⟨i, rfl⟩
      | zero => exact Ideal.zero_mem _
      | add x y _ _ hx hy => exact Ideal.add_mem _ hx hy
      | smul a x _ hx => exact Ideal.mul_mem_left _ a.fst hx
    constructor
    · rintro ⟨c, hc⟩
      exact key _ hc
    · intro hb
      suffices ∃ c, components b c ∈ Ideal.span (Set.range fun i ↦ components (g i) (h i)) from
        this
      induction hb using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        exact ⟨h i, Ideal.subset_span ⟨i, rfl⟩⟩
      | zero => exact ⟨0, Ideal.zero_mem _⟩
      | add x y _ _ hx hy =>
        obtain ⟨c, hc⟩ := hx
        obtain ⟨d, hd⟩ := hy
        exact ⟨c + d, Ideal.add_mem _ hc hd⟩
      | smul a x _ hx =>
        obtain ⟨c, hc⟩ := hx
        refine ⟨a * c, ?_⟩
        have he : components (a • x) (a * c) = inl a * components x c := by
          apply TrivSqZeroExt.ext <;> simp
        rw [he]
        exact Ideal.mul_mem_left _ _ hc
  inr_mem_iff c := by
    refine ⟨hinr c, fun hc ↦ ?_⟩
    induction hc using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      have he : (inr (g i) : DualNumber B) = inr 1 * components (g i) (h i) := by
        apply TrivSqZeroExt.ext <;> simp
      rw [he]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    | zero =>
      rw [TrivSqZeroExt.inr_zero]
      exact Ideal.zero_mem _
    | add x y _ _ hx hy =>
      rw [TrivSqZeroExt.inr_add]
      exact Ideal.add_mem _ hx hy
    | smul a x _ hx =>
      have he : (inr (a • x) : DualNumber B) = inl a * inr x := by
        apply TrivSqZeroExt.ext <;> simp
      rw [he]
      exact Ideal.mul_mem_left _ _ hx

private theorem UnionData.isTangentLift (h : UnionData (φμ := φμ) (φν := φν) N G) :
    IsTangentLift (productAtCentres R 0 Polynomial.X μ ν).planeIdeal (familySplit μ ν N G) := by
  rw [planeIdeal_productAtCentres]
  refine isTangentLift_span _ _ fun c hc ↦ ?_
  rw [← planeIdeal_productAtCentres]
  apply mem_planeIdeal_of_eval
  intro c₀ hc₀
  have hm := h.familySplit_map_le hc₀ (Ideal.mem_map_of_mem _ hc)
  have he : mapDualRingHom (MvPolynomial.map (Polynomial.evalRingHom c₀)) (inr c) =
      inr (MvPolynomial.map (Polynomial.evalRingHom c₀) c) := by
    apply TrivSqZeroExt.ext <;> simp
  rw [he] at hm
  have hp := mem_planeIdeal_of_inr_mem hc₀ hm
  rwa [productAtCentres_map, map_zero, Polynomial.coe_evalRingHom, Polynomial.eval_X]

private theorem card_index :
    Fintype.card (Σ i : Fin (max (μ.colLen 0) (ν.colLen 0)),
      Fin ((productAtCentres R 0 Polynomial.X μ ν).polynomial i).natDegree) = μ.card + ν.card := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact length_productAtCentres R 0 Polynomial.X μ ν

/-- The first-order family over the polynomials in `c` whose fibre at `c₀ ≠ 0` is the union of
the tangent families at `0` and `c₀`, and whose fibre at `0` has the top parts of the `G i`. -/
private def UnionData.family (h : UnionData (φμ := φμ) (φν := φν) N G) {n : ℕ}
    (hn : μ.card + ν.card = n) :
    AffineFamily (Fin 2) (DualNumber R) n :=
  liftFamily (productAtCentres R 0 Polynomial.X μ ν).planeQuotientBasis
    (fun k ↦ X 0 ^ (k.2 : ℕ) * X 1 ^ (k.1 : ℕ))
    (fun k ↦ ((productAtCentres R 0 Polynomial.X μ ν).planeQuotientBasis_apply k.1 k.2).symm)
    (familySplit μ ν N G) h.isTangentLift (card_index.trans hn)

private theorem UnionData.splitIdeal_family (h : UnionData (φμ := φμ) (φν := φν) N G) {n : ℕ}
    (hn : μ.card + ν.card = n) : splitIdeal (h.family hn) = familySplit μ ν N G :=
  liftFamily_split ..

private theorem UnionData.family_eval_le (h : UnionData (φμ := φμ) (φν := φν) N G) {n : ℕ}
    (hn : μ.card + ν.card = n) {c₀ : ℂ} (hc : c₀ ≠ 0) :
    splitIdeal ((h.family hn).baseChange (mapDualRingHom (Polynomial.evalRingHom c₀))) ≤
      scaledSplit μ ν φμ φν N hc := by
  rw [splitIdeal_baseChange, h.splitIdeal_family]
  exact h.familySplit_map_le hc

private theorem UnionData.family_eval_zero (h : UnionData (φμ := φμ) (φν := φν) N G) {n : ℕ}
    (hn : μ.card + ν.card = n) :
    splitIdeal ((h.family hn).baseChange (mapDualRingHom (Polynomial.evalRingHom 0))) =
      Ideal.span (Set.range fun i ↦ components (X 0 ^ (μ.rowLen i + ν.rowLen i) * X 1 ^ i)
        (topPart (μ.rowLen i + ν.rowLen i + N) (G i))) := by
  rw [splitIdeal_baseChange, h.splitIdeal_family, map_familySplit]
  refine congrArg Ideal.span (congrArg Set.range (funext fun i ↦ ?_))
  rw [unionRowGen_zero, map_homog_zero (h.degree i)]

end Family

section Assembly

/-- The row generators of a diagram ideal lie in it, at every row. -/
theorem X_pow_mul_X_pow_mem_diagramIdeal (μ : YoungDiagram) (i : ℕ) :
    (X 0 ^ μ.rowLen i * X 1 ^ i : P) ∈ diagramIdeal ℂ μ := by
  rw [mem_diagramIdeal_iff]
  intro d hd
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul, coeff_monomial]
  split_ifs with h
  · subst h
    simp [YoungDiagram.mem_iff_lt_rowLen] at hd
  · rfl

private theorem card_eq_add (lam mu nu : YoungDiagram)
    (hrow : ∀ i, nu.rowLen i = lam.rowLen i + mu.rowLen i) : nu.card = lam.card + mu.card := by
  let H := max (lam.colLen 0) (mu.colLen 0)
  have hl : lam.colLen 0 ≤ H := le_max_left _ _
  have hm : mu.colLen 0 ≤ H := le_max_right _ _
  have hn : nu.colLen 0 ≤ H := by
    by_contra! hBad
    have hp : 0 < nu.rowLen H :=
      YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hBad)
    rw [hrow, YoungDiagram.rowLen_eq_zero_of_colLen_le hl,
      YoungDiagram.rowLen_eq_zero_of_colLen_le hm, Nat.add_zero] at hp
    exact (Nat.lt_irrefl 0) hp
  rw [YoungDiagram.card_eq_sum_range_rowLen nu hn, YoungDiagram.card_eq_sum_range_rowLen lam hl,
    YoungDiagram.card_eq_sum_range_rowLen mu hm]
  simp only [hrow, Finset.sum_add_distrib]

private theorem fst_mem_span {B : Type*} [CommRing B] (g h : ℕ → B) (z : DualNumber B)
    (hz : z ∈ Ideal.span (Set.range fun i ↦ components (g i) (h i))) :
    z.fst ∈ Ideal.span (Set.range g) := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact Ideal.subset_span ⟨i, rfl⟩
  | zero => exact Ideal.zero_mem _
  | add x y _ _ hx hy => exact Ideal.add_mem _ hx hy
  | smul a x _ hx => exact Ideal.mul_mem_left _ a.fst hx

private theorem shiftBack_X_zero : shiftBack (X 0) = X 0 - 1 := by
  rw [AlgEquiv.symm_apply_eq, map_sub, xAffine_X_zero, map_one]
  simp

private theorem isCoprime_families {a b : ℕ} {μ ν : YoungDiagram}
    {φ : diagramIdeal ℂ μ →ₗ[P] P ⧸ diagramIdeal ℂ μ}
    {ψ : diagramIdeal ℂ ν →ₗ[P] P ⧸ diagramIdeal ℂ ν}
    (F : AffineFamily (Fin 2) (DualNumber ℂ) a) (G : AffineFamily (Fin 2) (DualNumber ℂ) b)
    (hF : splitIdeal F = idealOfHom (diagramIdeal ℂ μ) φ)
    (hG : splitIdeal G =
      (idealOfHom (diagramIdeal ℂ ν) ψ).map (dualNumberCongr shiftBack.toRingEquiv).toRingHom) :
    IsCoprime F.ideal G.ideal := by
  have hb : Function.Bijective (splitDualCoefficients (σ := Fin 2) (K := ℂ)) :=
    ⟨splitDualCoefficients_injective, splitDualCoefficients_surjective⟩
  obtain ⟨u, hu⟩ := ((IsTangentLift.idealOfHom _ φ).exists_mem_iff (X 0 ^ μ.rowLen 0)).mpr
    (by simpa using X_pow_mul_X_pow_mem_diagramIdeal μ 0)
  obtain ⟨v, hv⟩ := ((IsTangentLift.idealOfHom _ ψ).exists_mem_iff (X 0 ^ ν.rowLen 0)).mpr
    (by simpa using X_pow_mul_X_pow_mem_diagramIdeal ν 0)
  have hc : IsCoprime (splitIdeal F) (splitIdeal G) := by
    rw [hF, hG]
    refine isCoprime_of_fst hu (Ideal.mem_map_of_mem _ hv) ?_
    change IsCoprime (X 0 ^ μ.rowLen 0) (shiftBack (X 0 ^ ν.rowLen 0))
    rw [map_pow, shiftBack_X_zero]
    exact (show IsCoprime (X 0 : P) (X 0 - 1) from ⟨1, -1, by ring⟩).pow
  rw [Ideal.isCoprime_iff_sup_eq] at hc ⊢
  rw [splitIdeal, splitIdeal, ← Ideal.map_sup] at hc
  rw [← Ideal.comap_map_of_bijective _ hb (I := F.ideal ⊔ G.ideal), hc, Ideal.comap_top]

private theorem splitIdeal_scaled {a : ℕ} {μ ν : YoungDiagram}
    {φ : diagramIdeal ℂ μ →ₗ[P] P ⧸ diagramIdeal ℂ μ}
    {ψ : diagramIdeal ℂ ν →ₗ[P] P ⧸ diagramIdeal ℂ ν} (N : ℤ) {c₀ : ℂ} (hc : c₀ ≠ 0)
    (F : AffineFamily (Fin 2) (DualNumber ℂ) a) (hF : splitIdeal F = unionSplit μ ν φ ψ) :
    splitIdeal ((F.baseChange
      (dualScale ℂ (c₀ ^ N) (zpow_ne_zero N hc)).toAlgHom.toRingHom).coordinateChange
      (PolynomialCoordinateChange.extend (algebraMap ℂ (DualNumber ℂ)) (xAffine c₀ 0 hc).symm)) =
        scaledSplit μ ν φ ψ N hc := by
  rw [splitIdeal_coordinateChange, splitIdeal_dualScale, hF]
  rfl

private theorem ideal_family_eval {a : ℕ} {μ ν : YoungDiagram}
    {φ : diagramIdeal ℂ μ →ₗ[P] P ⧸ diagramIdeal ℂ μ}
    {ψ : diagramIdeal ℂ ν →ₗ[P] P ⧸ diagramIdeal ℂ ν} {N : ℤ} {G : ℕ → P}
    (h : UnionData (φμ := φ) (φν := ψ) N G) (hn : μ.card + ν.card = a) {c₀ : ℂ} (hc : c₀ ≠ 0)
    (F : AffineFamily (Fin 2) (DualNumber ℂ) a) (hF : splitIdeal F = unionSplit μ ν φ ψ) :
    ((h.family hn).baseChange (dualEval c₀).toRingHom).ideal =
      ((F.baseChange (dualScale ℂ (c₀ ^ N) (zpow_ne_zero N hc)).toAlgHom.toRingHom).coordinateChange
        (PolynomialCoordinateChange.extend (algebraMap ℂ (DualNumber ℂ))
          (xAffine c₀ 0 hc).symm)).ideal :=
  congrArg AffineFamily.ideal (AffineFamily.eq_of_ideal_le _ _ (ideal_le_of_splitIdeal_le
    ((h.family_eval_le hn hc).trans (splitIdeal_scaled N hc F hF).ge)))

private theorem polynomialDualAlgEquiv_toRingHom :
    (polynomialDualAlgEquiv : MvPolynomial (Fin 2) (DualNumber ℂ) ≃ₐ[DualNumber ℂ]
      DualNumber P).toRingHom = splitDualCoefficients :=
  RingHom.ext fun p ↦ polynomialDualEquiv_apply p

private theorem dualEval_toRingHom (c₀ : ℂ) :
    (dualEval c₀).toRingHom = mapDualRingHom (Polynomial.evalRingHom c₀) := rfl

private theorem dualEval_injective (a : DualNumber R)
    (h : ∀ k : {c₀ : ℂ // c₀ ≠ 0}, dualEval k.1 a = 0) : a = 0 := by
  have hz (p : R) (hp : ∀ c₀ : ℂ, c₀ ≠ 0 → p.eval c₀ = 0) : p = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot p
      ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun c₀ hc ↦ hp c₀ hc)
  apply TrivSqZeroExt.ext
  · exact hz _ fun c₀ hc ↦ congrArg TrivSqZeroExt.fst (h ⟨c₀, hc⟩)
  · exact hz _ fun c₀ hc ↦ congrArg TrivSqZeroExt.snd (h ⟨c₀, hc⟩)

/-- Tangent vectors of the union graphs of `U` and `V`, together with compatible first-order
parts `G` of the row generators of the union at `0` and `1`, degenerate to a tangent vector of the
union graph of the row sum `S` whose row generators have the top parts of `G` as first-order
parts. -/
theorem exists_graphTangent_of_rowSum {S U V : DiagramTriple}
    (hS : ∀ r i, (S.diagram r).rowLen i = (U.diagram r).rowLen i + (V.diagram r).rowLen i)
    {φU : DiagramTangentFamily ℂ U.diagram} {φV : DiagramTangentFamily ℂ V.diagram}
    (hU : GraphTangent U φU) (hV : GraphTangent V φV) {N : ℤ} {G : Role → ℕ → P}
    (hG : ∀ r, UnionData (φμ := φU r) (φν := φV r) N (G r)) :
    ∃ φS, GraphTangent S φS ∧ ∀ r i,
      components (X 0 ^ (S.diagram r).rowLen i * X 1 ^ i)
        (topPart ((S.diagram r).rowLen i + N) (G r i)) ∈
          idealOfHom (diagramIdeal ℂ (S.diagram r)) (φS r) := by
  obtain ⟨hUc, hU'⟩ := graphTangent_iff.mp hU
  obtain ⟨hVc, hV'⟩ := graphTangent_iff.mp hV
  have hcard (r : Role) : (U.diagram r).card + (V.diagram r).card = (S.diagram r).card :=
    (card_eq_add _ _ _ (hS r)).symm
  set τ := PolynomialCoordinateChange.extend (algebraMap ℂ (DualNumber ℂ)) shiftBack
  have sUl := splitIdeal_tangentAffineFamily U.left (φU .left)
  have sUr := splitIdeal_tangentAffineFamily U.right (φU .right)
  have sUo : splitIdeal (hUc ▸ tangentAffineFamily ℂ U.output (φU .output)) = _ :=
    (splitIdeal_cast _ _).trans (splitIdeal_tangentAffineFamily U.output (φU .output))
  have sV (r : Role) :
      splitIdeal ((tangentAffineFamily ℂ (V.diagram r) (φV r)).coordinateChange τ) =
        (idealOfHom _ (φV r)).map (dualNumberCongr shiftBack.toRingEquiv).toRingHom := by
    rw [splitIdeal_coordinateChange, splitIdeal_tangentAffineFamily]
  have sVl := sV .left
  have sVr := sV .right
  have sVo : splitIdeal ((hVc ▸ tangentAffineFamily ℂ V.output (φV .output)).coordinateChange τ) =
      (idealOfHom _ (φV .output)).map (dualNumberCongr shiftBack.toRingEquiv).toRingHom := by
    rw [splitIdeal_coordinateChange, splitIdeal_cast]
    exact congrArg _ (splitIdeal_tangentAffineFamily V.output (φV .output))
  have hc : ∀ i j : Fin 3, IsCoprime
      (![(tangentAffineFamily ℂ U.left (φU .left)).ideal,
        (tangentAffineFamily ℂ U.right (φU .right)).ideal,
        (hUc ▸ tangentAffineFamily ℂ U.output (φU .output)).ideal] i)
      (![((tangentAffineFamily ℂ V.left (φV .left)).coordinateChange τ).ideal,
        ((tangentAffineFamily ℂ V.right (φV .right)).coordinateChange τ).ideal,
        ((hVc ▸ tangentAffineFamily ℂ V.output (φV .output)).coordinateChange τ).ideal] j) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    · exact isCoprime_families _ _ sUl sVl
    · exact isCoprime_families _ _ sUl sVr
    · exact isCoprime_families _ _ sUl sVo
    · exact isCoprime_families _ _ sUr sVl
    · exact isCoprime_families _ _ sUr sVr
    · exact isCoprime_families _ _ sUr sVo
    · exact isCoprime_families _ _ sUo sVl
    · exact isCoprime_families _ _ sUo sVr
    · exact isCoprime_families _ _ sUo sVo
  have hE := ClosurePoint.disjointUnion hU' (hV'.coordinateChange shiftBack) hc
  have sEl : splitIdeal ((tangentAffineFamily ℂ U.left (φU .left)).disjointUnion _ (hc 0 0)) =
      unionSplit U.left V.left (φU .left) (φV .left) :=
    (splitIdeal_disjointUnion _ _ _).trans (congrArg₂ (· ⊓ ·) sUl sVl)
  have sEr : splitIdeal ((tangentAffineFamily ℂ U.right (φU .right)).disjointUnion _ (hc 1 1)) =
      unionSplit U.right V.right (φU .right) (φV .right) :=
    (splitIdeal_disjointUnion _ _ _).trans (congrArg₂ (· ⊓ ·) sUr sVr)
  have sEo : splitIdeal (add_add_add_comm U.left.card U.right.card V.left.card V.right.card ▸
      (hUc ▸ tangentAffineFamily ℂ U.output (φU .output)).disjointUnion _ (hc 2 2)) =
      unionSplit U.output V.output (φU .output) (φV .output) :=
    (splitIdeal_cast _ _).trans
      ((splitIdeal_disjointUnion _ _ _).trans (congrArg₂ (· ⊓ ·) sUo sVo))
  have hno : (U.diagram .output).card + (V.diagram .output).card =
      U.left.card + V.left.card + (U.right.card + V.right.card) := by
    simp only [DiagramTriple.diagram_output]
    omega
  have h𝔈 : ClosurePoint ((hG .left).family (n := U.left.card + V.left.card) rfl)
      ((hG .right).family (n := U.right.card + V.right.card) rfl) ((hG .output).family hno) := by
    refine ClosurePoint.of_baseChange (fun k : {c₀ : ℂ // c₀ ≠ 0} ↦ dualEval k.1)
      dualEval_injective fun k ↦ ?_
    refine ((hE.baseChange (dualScale ℂ (k.1 ^ N) (zpow_ne_zero N k.2)).toAlgHom).coordinateChange
      (xAffine k.1 0 k.2).symm).of_ideal_eq rfl rfl ?_ ?_ ?_
    · exact ideal_family_eval (hG .left) rfl k.2 _ sEl
    · exact ideal_family_eval (hG .right) rfl k.2 _ sEr
    · exact ideal_family_eval (hG .output) hno k.2 _ sEo
  have h𝔈0 := h𝔈.baseChange (dualEval 0)
  have hred (r : Role) : (((hG r).family (hcard r)).baseChange (dualEval 0).toRingHom).baseChange
      (fstHom ℂ ℂ ℂ).toRingHom = diagramAffineFamily ℂ (S.diagram r) := by
    apply AffineFamily.eq_of_ideal_le
    rw [dualEval_toRingHom, AffineFamily.baseChange_ideal, Ideal.map_le_iff_le_comap]
    intro p hp
    rw [Ideal.mem_comap, ← splitDualCoefficients_fst]
    have hs := Ideal.mem_map_of_mem splitDualCoefficients hp
    change _ ∈ splitIdeal _ at hs
    rw [(hG r).family_eval_zero] at hs
    refine Ideal.span_le.mpr ?_ (fst_mem_span _ _ _ hs)
    rintro _ ⟨i, rfl⟩
    change X 0 ^ ((U.diagram r).rowLen i + (V.diagram r).rowLen i) * X 1 ^ i ∈
      diagramIdeal ℂ (S.diagram r)
    rw [← hS r i]
    exact X_pow_mul_X_pow_mem_diagramIdeal _ i
  let φS : DiagramTangentFamily ℂ S.diagram := fun r ↦
    (diagramAffineFamily ℂ (S.diagram r)).tangentEquiv ⟨_, hred r⟩
  have hφS (r : Role) : idealOfHom (diagramIdeal ℂ (S.diagram r)) (φS r) =
      Ideal.span (Set.range fun i ↦ components
        (X 0 ^ ((U.diagram r).rowLen i + (V.diagram r).rowLen i) * X 1 ^ i)
        (topPart ((U.diagram r).rowLen i + (V.diagram r).rowLen i + N) (G r i))) := by
    have h1 := AffineFamily.idealOfHom_tangentEquiv (diagramAffineFamily ℂ (S.diagram r))
      ⟨_, hred r⟩
    rw [polynomialDualAlgEquiv_toRingHom] at h1
    have h2 : splitIdeal (((hG r).family (hcard r)).baseChange (dualEval 0).toRingHom) =
        Ideal.span (Set.range fun i ↦ components
          (X 0 ^ ((U.diagram r).rowLen i + (V.diagram r).rowLen i) * X 1 ^ i)
          (topPart ((U.diagram r).rowLen i + (V.diagram r).rowLen i + N) (G r i))) := by
      rw [dualEval_toRingHom]
      exact (hG r).family_eval_zero (hcard r)
    exact h1.trans h2
  have hSc : S.output.card = S.left.card + S.right.card := by
    have h1 := hcard .output
    have h2 := hcard .left
    have h3 := hcard .right
    simp only [DiagramTriple.diagram_output, DiagramTriple.diagram_left,
      DiagramTriple.diagram_right] at h1 h2 h3
    omega
  refine ⟨φS, graphTangent_iff.mpr ⟨hSc, h𝔈0.of_ideal_eq (hcard .left) (hcard .right)
    ?_ ?_ ?_⟩, fun r i ↦ ?_⟩
  · rw [dualEval_toRingHom]
    exact ideal_eq_of_splitIdeal_eq ((splitIdeal_tangentAffineFamily _ _).trans
      ((hφS .left).trans ((hG .left).family_eval_zero rfl).symm))
  · rw [dualEval_toRingHom]
    exact ideal_eq_of_splitIdeal_eq ((splitIdeal_tangentAffineFamily _ _).trans
      ((hφS .right).trans ((hG .right).family_eval_zero rfl).symm))
  · rw [dualEval_toRingHom]
    exact ideal_eq_of_splitIdeal_eq ((splitIdeal_cast _ _).trans
      ((splitIdeal_tangentAffineFamily _ _).trans
        ((hφS .output).trans ((hG .output).family_eval_zero hno).symm)))
  · rw [hφS r]
    refine Ideal.subset_span ⟨i, ?_⟩
    simp only [hS r i, Nat.cast_add]

end Assembly

end QtSelection.ContentRule
