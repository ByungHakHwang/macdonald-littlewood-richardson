import QtSelection.Geometry.MonomialTangent.Grading

/-!
# Transposition of a diagram tangent module

Exchanging the two variables transposes the monomial ideal, transports
the quotient algebra, and intertwines the corresponding modules of maps
from the ideal to its quotient.
-/

noncomputable section

namespace QtSelection.Geometry.MonomialTangent

open MvPolynomial

private def variableSwap : Fin 2 ≃ Fin 2 := Equiv.swap 0 1

private theorem variableSwap_symm : variableSwap.symm = variableSwap := by
  simp [variableSwap]

variable (k : Type*) [CommRing k]

local notation "A" => MvPolynomial (Fin 2) k

/-- The involution of the plane that interchanges the two variables. -/
def planeSwap : A ≃ₐ[k] A := renameEquiv k variableSwap

@[simp] theorem planeSwap_symm : (planeSwap k).symm = planeSwap k := by
  rw [planeSwap, renameEquiv_symm, variableSwap_symm]

@[simp] theorem planeSwap_apply_apply (p : A) :
    planeSwap k (planeSwap k p) = p := by
  conv_lhs => rw [← planeSwap_symm k]
  exact (planeSwap k).symm_apply_apply p

private theorem swap_cellExponent (c : ℕ × ℕ) :
    Finsupp.mapDomain variableSwap (cellExponent c) = cellExponent c.swap := by
  ext i
  rw [Finsupp.mapDomain_equiv_apply, variableSwap_symm]
  fin_cases i <;> simp [variableSwap]

@[simp] theorem planeSwap_monomial (c : ℕ × ℕ) (a : k) :
    planeSwap k (monomial (cellExponent c) a) = monomial (cellExponent c.swap) a := by
  rw [planeSwap, renameEquiv_apply, rename_monomial, swap_cellExponent]

@[simp] theorem planeSwap_coeff (p : A) (c : ℕ × ℕ) :
    (planeSwap k p).coeff (cellExponent c.swap) = p.coeff (cellExponent c) := by
  rw [planeSwap, renameEquiv_apply, ← swap_cellExponent,
    coeff_rename_mapDomain _ variableSwap.injective]

variable (μ : YoungDiagram)

theorem planeSwap_mem_diagramIdeal (p : A) :
    planeSwap k p ∈ diagramIdeal k μ.transpose ↔ p ∈ diagramIdeal k μ := by
  rw [mem_diagramIdeal_iff, mem_diagramIdeal_iff]
  constructor
  · intro hp d hd
    let c := (d 1, d 0)
    have hc : c.swap ∈ μ.transpose := YoungDiagram.mem_transpose.mpr hd
    have h := hp (cellExponent c.swap) (by simpa using hc)
    rw [planeSwap_coeff] at h
    simpa [c] using h
  · intro hp d hd
    let c := (d 0, d 1)
    have hc : c ∈ μ := YoungDiagram.mem_transpose.mp hd
    have h := hp (cellExponent c) (by simpa using hc)
    rw [← planeSwap_coeff k p c] at h
    simpa [c] using h

/-- Variable exchange carries the whole ideal to the transposed diagram ideal. -/
theorem diagramIdeal_transpose_eq_map :
    diagramIdeal k μ.transpose = (diagramIdeal k μ).map (planeSwap k).toRingHom := by
  have hcomap : (diagramIdeal k μ.transpose).comap (planeSwap k).toRingHom = diagramIdeal k μ := by
    ext p
    exact planeSwap_mem_diagramIdeal k μ p
  rw [← hcomap]
  exact (Ideal.map_comap_of_surjective (planeSwap k).toRingHom
    (planeSwap k).surjective _).symm

local notation "I" => diagramIdeal k μ
local notation "J" => diagramIdeal k μ.transpose

/-- Variable exchange on the ideal, viewed as a linear map over the coefficient ring. -/
def diagramIdealSwap : I ≃ₗ[k] J where
  toFun x := ⟨planeSwap k x, (planeSwap_mem_diagramIdeal k μ x).mpr x.prop⟩
  invFun x := ⟨planeSwap k x, (planeSwap_mem_diagramIdeal k μ _).mp (by simp)⟩
  left_inv x := Subtype.ext (planeSwap_apply_apply k x)
  right_inv x := Subtype.ext (planeSwap_apply_apply k x)
  map_add' x y := Subtype.ext (map_add (planeSwap k) x.val y.val)
  map_smul' a x := Subtype.ext ((planeSwap k).toLinearEquiv.map_smul a x.val)

@[simp] theorem diagramIdealSwap_coe (x : I) :
    ((diagramIdealSwap k μ x : J) : A) = planeSwap k x :=
  rfl

@[simp] theorem diagramIdealSwap_symm_coe (x : J) :
    (((diagramIdealSwap k μ).symm x : I) : A) = planeSwap k x :=
  rfl

theorem diagramIdealSwap_smul (a : A) (x : I) :
    diagramIdealSwap k μ (a • x) = planeSwap k a • diagramIdealSwap k μ x :=
  Subtype.ext (map_mul (planeSwap k) a x.val)

theorem diagramIdealSwap_symm_smul (a : A) (x : J) :
    (diagramIdealSwap k μ).symm (a • x) = planeSwap k a • (diagramIdealSwap k μ).symm x :=
  Subtype.ext (map_mul (planeSwap k) a x.val)

/-- Variable exchange descends to the coefficient algebra of the diagram. -/
def diagramQuotientSwap : (A ⧸ I) ≃ₐ[k] (A ⧸ J) :=
  Ideal.quotientEquivAlg I J (planeSwap k) (diagramIdeal_transpose_eq_map k μ)

@[simp] theorem diagramQuotientSwap_mk (p : A) :
    diagramQuotientSwap k μ (Ideal.Quotient.mk I p) =
      Ideal.Quotient.mk J (planeSwap k p) :=
  rfl

@[simp] theorem diagramQuotientSwap_symm_mk (p : A) :
    (diagramQuotientSwap k μ).symm (Ideal.Quotient.mk J p) =
      Ideal.Quotient.mk I (planeSwap k p) := by
  apply (diagramQuotientSwap k μ).injective
  simp

theorem diagramQuotientSwap_smul (a : A) (x : A ⧸ I) :
    diagramQuotientSwap k μ (a • x) = planeSwap k a • diagramQuotientSwap k μ x := by
  change diagramQuotientSwap k μ (Ideal.Quotient.mk I a * x) =
    Ideal.Quotient.mk J (planeSwap k a) * diagramQuotientSwap k μ x
  rw [map_mul, diagramQuotientSwap_mk]

theorem diagramQuotientSwap_symm_smul (a : A) (x : A ⧸ J) :
    (diagramQuotientSwap k μ).symm (a • x) =
      planeSwap k a • (diagramQuotientSwap k μ).symm x := by
  change (diagramQuotientSwap k μ).symm (Ideal.Quotient.mk J a * x) =
    Ideal.Quotient.mk I (planeSwap k a) * (diagramQuotientSwap k μ).symm x
  rw [map_mul, diagramQuotientSwap_symm_mk]

private def swapTangentMap (φ : I →ₗ[A] A ⧸ I) : J →ₗ[A] A ⧸ J where
  toFun x := diagramQuotientSwap k μ (φ ((diagramIdealSwap k μ).symm x))
  map_add' x y := by simp
  map_smul' a x := by
    rw [diagramIdealSwap_symm_smul, map_smul, diagramQuotientSwap_smul,
      planeSwap_apply_apply, RingHom.id_apply]

private def swapTangentMapBack (φ : J →ₗ[A] A ⧸ J) : I →ₗ[A] A ⧸ I where
  toFun x := (diagramQuotientSwap k μ).symm (φ (diagramIdealSwap k μ x))
  map_add' x y := by simp
  map_smul' a x := by
    rw [diagramIdealSwap_smul, map_smul, diagramQuotientSwap_symm_smul,
      planeSwap_apply_apply, RingHom.id_apply]

/-- Conjugation by the variable exchange on the ideal and its quotient. -/
def transposeTangent : (I →ₗ[A] A ⧸ I) ≃ₗ[k] (J →ₗ[A] A ⧸ J) where
  toFun := swapTangentMap k μ
  invFun := swapTangentMapBack k μ
  left_inv φ := by
    apply LinearMap.ext
    intro x
    change (diagramQuotientSwap k μ).symm
      (diagramQuotientSwap k μ (φ ((diagramIdealSwap k μ).symm (diagramIdealSwap k μ x)))) = φ x
    simp
  right_inv φ := by
    apply LinearMap.ext
    intro x
    change diagramQuotientSwap k μ
      ((diagramQuotientSwap k μ).symm
        (φ (diagramIdealSwap k μ ((diagramIdealSwap k μ).symm x)))) = φ x
    simp
  map_add' φ ψ := by
    apply LinearMap.ext
    intro x
    exact map_add (diagramQuotientSwap k μ) (φ ((diagramIdealSwap k μ).symm x))
      (ψ ((diagramIdealSwap k μ).symm x))
  map_smul' a φ := by
    apply LinearMap.ext
    intro x
    exact (diagramQuotientSwap k μ).toLinearEquiv.map_smul a (φ ((diagramIdealSwap k μ).symm x))

@[simp] theorem transposeTangent_apply (φ : I →ₗ[A] A ⧸ I) (x : J) :
    transposeTangent k μ φ x = diagramQuotientSwap k μ (φ ((diagramIdealSwap k μ).symm x)) :=
  rfl

@[simp] theorem transposeTangent_symm_apply (φ : J →ₗ[A] A ⧸ J) (x : I) :
    (transposeTangent k μ).symm φ x =
      (diagramQuotientSwap k μ).symm (φ (diagramIdealSwap k μ x)) :=
  rfl

/-- Transposition interchanges the row and column coordinates of every standard cell. -/
def standardCellSwap : StandardCell μ ≃ StandardCell μ.transpose where
  toFun c := ⟨c.val.swap, YoungDiagram.mem_transpose.mpr c.prop⟩
  invFun c := ⟨c.val.swap, YoungDiagram.mem_transpose.mp c.prop⟩
  left_inv _ := Subtype.ext (Prod.swap_swap _)
  right_inv _ := Subtype.ext (Prod.swap_swap _)

@[simp] theorem standardCellSwap_val (c : StandardCell μ) :
    (standardCellSwap μ c).val = c.val.swap :=
  rfl

@[simp] theorem quotientCoefficients_swap (p : A ⧸ I) (c : StandardCell μ) :
    quotientCoefficients k μ.transpose (diagramQuotientSwap k μ p) (standardCellSwap μ c) =
      quotientCoefficients k μ p c := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
  rw [diagramQuotientSwap_mk, quotientCoefficients_mk, quotientCoefficients_mk,
    standardCellSwap_val, planeSwap_coeff]

theorem transposed_monomial_mem (s : ℕ × ℕ) (hs : monomial (cellExponent s) (1 : k) ∈ I) :
    monomial (cellExponent s.swap) (1 : k) ∈ J := by
  rw [← planeSwap_monomial]
  exact (planeSwap_mem_diagramIdeal k μ _).mpr hs

private theorem transposeTangent_monomial_coeff (φ : I →ₗ[A] A ⧸ I)
    (s : ℕ × ℕ) (hs : monomial (cellExponent s) (1 : k) ∈ I) (c : StandardCell μ) :
    quotientCoefficients k μ.transpose
      (transposeTangent k μ φ
        ⟨monomial (cellExponent s.swap) 1, transposed_monomial_mem k μ s hs⟩)
      (standardCellSwap μ c) =
    quotientCoefficients k μ (φ ⟨monomial (cellExponent s) 1, hs⟩) c := by
  have hmon :
      (⟨monomial (cellExponent s.swap) 1, transposed_monomial_mem k μ s hs⟩ : J) =
        diagramIdealSwap k μ ⟨monomial (cellExponent s) 1, hs⟩ := by
    apply Subtype.ext
    rw [diagramIdealSwap_coe, planeSwap_monomial]
  rw [hmon, transposeTangent_apply, LinearEquiv.symm_apply_apply, quotientCoefficients_swap]

/-- The induced map interchanges the two entries of each homogeneous bidegree. -/
theorem transposeTangent_mem_homogeneousSector_iff [IsDomain k] (u v : ℤ)
    (φ : I →ₗ[A] A ⧸ I) :
    transposeTangent k μ φ ∈ homogeneousSector k μ.transpose v u ↔
      φ ∈ homogeneousSector k μ u v := by
  rw [homogeneousSector_iff_monomials k μ.transpose v u,
    homogeneousSector_iff_monomials k μ u v]
  constructor
  · intro hφ e he c hwrong
    let s : ℕ × ℕ := (e 1, e 0)
    have hs : monomial (cellExponent s) (1 : k) ∈ I := by
      simpa only [s, cellExponent_roundTrip] using he
    have hwrong' : ¬ (((standardCellSwap μ c).val.2 : ℤ) = (cellExponent s.swap 0 : ℤ) + v ∧
        ((standardCellSwap μ c).val.1 : ℤ) = (cellExponent s.swap 1 : ℤ) + u) := by
      intro h
      apply hwrong
      simpa only [standardCellSwap_val, s, Prod.snd_swap, Prod.fst_swap,
        cellExponent_zero, cellExponent_one] using And.symm h
    have hz := hφ (cellExponent s.swap) (transposed_monomial_mem k μ s hs)
      (standardCellSwap μ c) hwrong'
    rw [transposeTangent_monomial_coeff k μ φ s hs c] at hz
    simpa only [s, cellExponent_roundTrip] using hz
  · intro hφ e he c hwrong
    let s : ℕ × ℕ := (e 0, e 1)
    let c' := (standardCellSwap μ).symm c
    have hc' : standardCellSwap μ c' = c := (standardCellSwap μ).apply_symm_apply c
    have hs : monomial (cellExponent s) (1 : k) ∈ I :=
      (planeSwap_mem_diagramIdeal k μ _).mp (by
        rw [planeSwap_monomial]
        simpa only [s, Prod.swap_prod_mk, cellExponent_roundTrip] using he)
    have hwrong' : ¬ ((c'.val.2 : ℤ) = (cellExponent s 0 : ℤ) + u ∧
        (c'.val.1 : ℤ) = (cellExponent s 1 : ℤ) + v) := by
      intro h
      apply hwrong
      rw [← hc']
      simpa only [standardCellSwap_val, s, Prod.snd_swap, Prod.fst_swap,
        cellExponent_zero, cellExponent_one] using And.symm h
    have hz := hφ (cellExponent s) hs c' hwrong'
    rw [← transposeTangent_monomial_coeff k μ φ s hs c', hc'] at hz
    simpa only [s, Prod.swap_prod_mk, cellExponent_roundTrip] using hz

/-- Transposing narrows the map on the tangent module to an equivalence of homogeneous sectors. -/
def transposeHomogeneousSector [IsDomain k] (u v : ℤ) :
    homogeneousSector k μ u v ≃ₗ[k] homogeneousSector k μ.transpose v u :=
  (transposeTangent k μ).ofSubmodules _ _ (by
    ext ψ
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      exact (transposeTangent_mem_homogeneousSector_iff k μ u v φ).mpr hφ
    · intro hψ
      let φ := (transposeTangent k μ).symm ψ
      have he : transposeTangent k μ φ = ψ := (transposeTangent k μ).apply_symm_apply ψ
      refine ⟨φ, (transposeTangent_mem_homogeneousSector_iff k μ u v φ).mp ?_, he⟩
      rw [he]
      exact hψ)

/-- The interchange of arm and leg under transposition preserves hook multiplicity. -/
theorem hookMultiplicity_transpose (a l : ℕ) :
    hookMultiplicity μ.transpose l a = hookMultiplicity μ a l := by
  have hfilter (c : ℕ × ℕ) :
      c ∈ μ.cells.filter (fun c => hook μ c = (a, l)) ↔
        c.swap ∈ μ.transpose.cells.filter (fun c => hook μ.transpose c = (l, a)) := by
    simp only [Finset.mem_filter, YoungDiagram.mem_cells, YoungDiagram.mem_transpose,
      Prod.swap_swap, hook, Prod.mk.injEq, arm_transpose, leg_transpose]
    exact and_congr_right fun _ => and_comm
  symm
  unfold hookMultiplicity
  refine Finset.card_bij (fun c _ => c.swap) (fun c hc => (hfilter c).mp hc) ?_ ?_
  · intro c _ d _ h
    exact congrArg Prod.swap h
  · intro c hc
    refine ⟨c.swap, (hfilter c.swap).mpr ?_, Prod.swap_swap c⟩
    simpa only [Prod.swap_swap] using hc

/-- The upper bidegree `(a,-l-1)` has the multiplicity of hook `(a,l)`. -/
theorem finrank_homogeneousSector_upper (K : Type*) [Field K] (μ : YoungDiagram) (a l : ℕ) :
    Module.finrank K (homogeneousSector K μ (a : ℤ) (-((l + 1 : ℕ) : ℤ))) =
      hookMultiplicity μ a l := by
  rw [(transposeHomogeneousSector K μ (a : ℤ) (-((l + 1 : ℕ) : ℤ))).finrank_eq,
    finrank_homogeneousSector_lower K μ.transpose (l + 1) a (Nat.zero_lt_succ _),
    Nat.add_sub_cancel, hookMultiplicity_transpose]

end QtSelection.Geometry.MonomialTangent
