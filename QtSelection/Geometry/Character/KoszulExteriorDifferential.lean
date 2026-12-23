import QtSelection.Geometry.Character.ExteriorContraction
import QtSelection.Geometry.Character.KoszulExterior

/-!
# The subset Koszul differential in the exterior basis

Under the identification of a basis subset with the wedge of its ordered
coordinate vectors, the Koszul differential is contraction by the covector
of coordinate equations.
-/

noncomputable section

namespace QtSelection.Geometry.Koszul

open Character

universe u

variable {R ι : Type u} [CommRing R] [LinearOrder ι]

private theorem lowerCard_orderEmbOfFin {s : Finset ι} {p : ℕ} (hs : s.card = p)
    (i : Fin p) : lowerCard s (s.orderEmbOfFin hs i) = i.val := by
  let e := s.orderEmbOfFin hs
  have h : s.filter (fun j ↦ j < e i) = (Finset.Iio i).map e.toEmbedding := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iio, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hmem, hlt⟩
      have hj : j ∈ Set.range e := by
        change j ∈ Set.range (s.orderEmbOfFin hs)
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_coe.mpr hmem
      obtain ⟨k, rfl⟩ := hj
      exact ⟨k, e.lt_iff_lt.mp hlt, rfl⟩
    · rintro ⟨k, hlt, rfl⟩
      exact ⟨s.orderEmbOfFin_mem hs k, e.strictMono hlt⟩
  rw [lowerCard, h, Finset.card_map, Fin.card_Iio]

private theorem orderEmbOfFin_erase {s : Finset ι} {p : ℕ} (hs : s.card = p + 1)
    (i : Fin (p + 1)) (h : (s.erase (s.orderEmbOfFin hs i)).card = p) :
    ((s.erase (s.orderEmbOfFin hs i)).orderEmbOfFin h : Fin p → ι) =
      s.orderEmbOfFin hs ∘ i.succAbove := by
  symm
  apply Finset.orderEmbOfFin_unique h
  · intro j
    apply Finset.mem_erase.mpr
    refine ⟨fun he ↦ Fin.succAbove_ne i j ((s.orderEmbOfFin hs).injective he), ?_⟩
    exact s.orderEmbOfFin_mem hs (i.succAbove j)
  · exact (s.orderEmbOfFin hs).strictMono.comp (Fin.strictMono_succAbove i)

private def erasedSubset {p : ℕ} (s : {s : Finset ι // s.card = p + 1}) (i : s.val) :
    {s : Finset ι // s.card = p} :=
  ⟨s.val.erase i.val, by rw [Finset.card_erase_of_mem i.property, s.property, Nat.add_sub_cancel]⟩

private theorem gradeBoundary_basis (a : ι → R) {p : ℕ} (s : {s : Finset ι // s.card = p + 1}) :
    gradeBoundary a p (gradeBasis R ι (p + 1) s) =
      ∑ i : s.val, deleteCoefficient a s.val i.val • gradeBasis R ι p (erasedSubset s i) := by
  apply Subtype.ext
  simp only [gradeBoundary_coe, gradeBasis_val, boundary_single, one_smul, basisBoundary,
    Submodule.coe_sum, Submodule.coe_smul, erasedSubset, Finsupp.smul_single, smul_eq_mul, mul_one]
  simpa only [Finset.univ_eq_attach] using
    (Finset.sum_attach s.val (fun i ↦ Finsupp.single (s.val.erase i) (deleteCoefficient a s.val i))).symm

variable [Fintype ι]

/-- The covector with the given coordinate equations on the standard basis. -/
def coordinateCovector (a : ι → R) : (ι → R) →ₗ[R] R :=
  (Pi.basisFun R ι).constr R a

omit [LinearOrder ι] in
@[simp]
theorem coordinateCovector_apply_basis (a : ι → R) (i : ι) :
    coordinateCovector a (Pi.basisFun R ι i) = a i :=
  Module.Basis.constr_basis _ _ _ i

private theorem exteriorGradeBasis_coe {p : ℕ} (s : {s : Finset ι // s.card = p}) :
    (exteriorGradeBasis R ι p s : ExteriorAlgebra R (ι → R)) =
      ExteriorAlgebra.ιMulti R p (Pi.basisFun R ι ∘ s.val.orderEmbOfFin s.property) := by
  change ((((Pi.basisFun R ι).exteriorPower p).reindex (Equiv.refl (Set.powersetCard ι p)))
    (⟨s.val, s.property⟩ : Set.powersetCard ι p) : ExteriorAlgebra R (ι → R)) = _
  rw [Module.Basis.reindex_refl, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    exteriorPower.ιMulti_apply_coe]
  rfl

/-- The standard subset/exterior comparison intertwines the Koszul boundary
with contraction by the equations. -/
theorem gradeExteriorEquiv_gradeBoundary (a : ι → R) (p : ℕ) (z : grade R ι (p + 1)) :
    gradeExteriorEquiv R ι p (gradeBoundary a p z) =
      exteriorPowerContraction (coordinateCovector a) p (gradeExteriorEquiv R ι (p + 1) z) := by
  suffices h : (gradeExteriorEquiv R ι p).toLinearMap.comp (gradeBoundary a p) =
      (exteriorPowerContraction (coordinateCovector a) p).comp (gradeExteriorEquiv R ι (p + 1)).toLinearMap by
    exact DFunLike.congr_fun h z
  apply (gradeBasis R ι (p + 1)).ext
  intro s
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, gradeBoundary_basis,
    map_sum, map_smul, gradeExteriorEquiv_basis]
  apply Subtype.ext
  simp only [Submodule.coe_sum, Submodule.coe_smul, exteriorPowerContraction_apply,
    exteriorGradeBasis_coe, exteriorContraction_ιMulti, Function.comp_apply, coordinateCovector_apply_basis]
  symm
  apply Fintype.sum_equiv (s.val.orderIsoOfFin s.property).toEquiv
  intro i
  rw [show ((s.val.orderIsoOfFin s.property).toEquiv i : ι) = s.val.orderEmbOfFin s.property i from rfl,
    deleteCoefficient, lowerCard_orderEmbOfFin s.property i]
  congr 2
  exact congrArg (fun e : Fin p → ι ↦ (Pi.basisFun R ι) ∘ e)
    (orderEmbOfFin_erase s.property i (erasedSubset s ((s.val.orderIsoOfFin s.property).toEquiv i)).property).symm

/-- The subset-basis action agrees with the intrinsic exterior-power action. -/
theorem gradeExteriorEquiv_gradeMap (p : ℕ) (f : (ι → R) →ₗ[R] ι → R) (z : grade R ι p) :
    gradeExteriorEquiv R ι p (gradeMap R ι p f z) =
      exteriorPower.map p f (gradeExteriorEquiv R ι p z) := by
  let b := gradeBasis R ι p
  let c := exteriorGradeBasis R ι p
  let e := gradeExteriorEquiv R ι p
  suffices h : e.toLinearMap.comp (gradeMap R ι p f) = (exteriorPower.map p f).comp e.toLinearMap by
    exact DFunLike.congr_fun h z
  have he : LinearMap.toMatrix b c e.toLinearMap = 1 := LinearMap.toMatrix_basis_equiv c b
  apply (LinearMap.toMatrix b c).injective
  rw [LinearMap.toMatrix_comp b b c, LinearMap.toMatrix_comp b c c, he, one_mul, mul_one]
  exact LinearMap.toMatrix_toLin _ _ _

omit [Fintype ι] [LinearOrder ι] in
private theorem exteriorPower_map_coe (p : ℕ) (f : (ι → R) →ₗ[R] ι → R)
    (w : ⋀[R]^p (ι → R)) :
    (exteriorPower.map p f w : ExteriorAlgebra R (ι → R)) = ExteriorAlgebra.map f w := by
  let P := ⋀[R]^p (ι → R)
  suffices h : P.subtype.comp (exteriorPower.map p f) = (ExteriorAlgebra.map f).toLinearMap.comp P.subtype by
    exact DFunLike.congr_fun h w
  apply exteriorPower.linearMap_ext
  ext v
  simp [P, exteriorPower.ιMulti_apply_coe]

/-- An exterior action that respects the equation covectors respects the Koszul differential. -/
theorem gradeBoundary_gradeMap_of_covector (a a' : ι → R) (p : ℕ) (f : (ι → R) →ₗ[R] ι → R)
    (h : (coordinateCovector a').comp f = coordinateCovector a) (z : grade R ι (p + 1)) :
    gradeBoundary a' p (gradeMap R ι (p + 1) f z) = gradeMap R ι p f (gradeBoundary a p z) := by
  apply (gradeExteriorEquiv R ι p).injective
  simp only [gradeExteriorEquiv_gradeBoundary, gradeExteriorEquiv_gradeMap]
  apply Subtype.ext
  simp only [exteriorPowerContraction_apply, exteriorPower_map_coe]
  rw [exteriorContraction_natural, h]

end QtSelection.Geometry.Koszul
