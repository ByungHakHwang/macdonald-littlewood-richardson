import Mathlib.LinearAlgebra.Quotient.Pi
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Quotients of split sectors

A submodule preserved by all coordinate projections in a finite sector
decomposition splits by the same sectors. The quotient inherits that
decomposition and its coordinatewise scalar operators.
-/

noncomputable section

namespace QtSelection.Geometry.Character

variable {K M J : Type*} [CommRing K] [AddCommGroup M] [Module K M]
  [Fintype J] [DecidableEq J]
variable (S : J → Submodule K M) (e : ((j : J) → S j) ≃ₗ[K] M)
variable (he : ∀ v : (j : J) → S j, e v = ∑ j, (v j : M))
variable (V : Submodule K M)
variable (hV : ∀ x ∈ V, ∀ j, (e.symm x j : M) ∈ V)

omit [DecidableEq J] in
include he hV in
private theorem map_eq_pi_of_splitSector :
    V.map e.symm.toLinearMap = Submodule.pi Set.univ (fun j => V.comap (S j).subtype) := by
  ext v
  constructor
  · intro hv
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hv
    exact Submodule.mem_pi.mpr fun i _ => hV x hx i
  · intro hv
    apply Submodule.mem_map.mpr
    refine ⟨e v, ?_, e.symm_apply_apply v⟩
    rw [he]
    exact V.sum_mem fun i _ => Submodule.mem_pi.mp hv i (Set.mem_univ _)

/-- The quotient of a split submodule decomposes as the product of its sector quotients. -/
def splitSectorQuotientEquiv :
    (M ⧸ V) ≃ₗ[K] ((j : J) → S j ⧸ V.comap (S j).subtype) :=
  (Submodule.Quotient.equiv V _ e.symm (map_eq_pi_of_splitSector S e he V hV)).trans
    (Submodule.quotientPi fun j => V.comap (S j).subtype)

@[simp]
theorem splitSectorQuotientEquiv_mkQ (x : M) (j : J) :
    splitSectorQuotientEquiv S e he V hV (V.mkQ x) j =
      (V.comap (S j).subtype).mkQ (e.symm x j) :=
  rfl

/-- A vector from one sector is supported in that coordinate of the quotient. -/
@[simp]
theorem splitSectorQuotientEquiv_sector_mkQ (j : J) (x : S j) :
    splitSectorQuotientEquiv S e he V hV (V.mkQ (x : M)) =
      Pi.single j ((V.comap (S j).subtype).mkQ x) := by
  have hx : e (Pi.single j x) = (x : M) := by
    rw [he, Finset.sum_eq_single j]
    · rw [Pi.single_eq_same]
    · intro i _ hij
      rw [Pi.single_eq_of_ne hij]
      rfl
    · simp
  have hsymm : e.symm (x : M) = Pi.single j x := by
    rw [← hx, e.symm_apply_apply]
  funext i
  rw [splitSectorQuotientEquiv_mkQ, hsymm]
  by_cases hij : i = j
  · subst i
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij, map_zero]

@[simp]
theorem splitSectorQuotientEquiv_symm_single_mkQ (j : J) (x : S j) :
    (splitSectorQuotientEquiv S e he V hV).symm
      (Pi.single j ((V.comap (S j).subtype).mkQ x)) = V.mkQ (x : M) :=
  by
    apply (splitSectorQuotientEquiv S e he V hV).injective
    rw [LinearEquiv.apply_symm_apply, splitSectorQuotientEquiv_sector_mkQ]

variable (F : M →ₗ[K] M) (w : J → K)
variable (hF : ∀ j (x : S j), F (x : M) = w j • (x : M))

omit [DecidableEq J] in
include he hF in
private theorem scale_eq_of_splitSector (v : (j : J) → S j) :
    F (e v) = e (fun j => w j • v j) := by
  rw [he, he, map_sum]
  exact Finset.sum_congr rfl fun i _ => hF i (v i)

omit [DecidableEq J] in
include he hV hF in
/-- A scalar operator on each sector preserves a submodule that splits by those sectors. -/
theorem splitSector_le_comap_of_scalar : V ≤ V.comap F := by
  intro x hx
  change F x ∈ V
  rw [← e.apply_symm_apply x, scale_eq_of_splitSector S e he F w hF, he]
  exact V.sum_mem fun i _ => V.smul_mem (w i) (hV x hx i)

include hF in
/-- An operator acting by a scalar on each sector acts by those scalars on the quotient. -/
theorem splitSectorQuotientEquiv_mapQ (hFV : V ≤ V.comap F) (x : M ⧸ V) (j : J) :
    splitSectorQuotientEquiv S e he V hV (V.mapQ V F hFV x) j =
      w j • splitSectorQuotientEquiv S e he V hV x j := by
  refine Submodule.Quotient.induction_on V x fun y => ?_
  change splitSectorQuotientEquiv S e he V hV (V.mkQ (F y)) j =
    w j • splitSectorQuotientEquiv S e he V hV (V.mkQ y) j
  rw [splitSectorQuotientEquiv_mkQ, splitSectorQuotientEquiv_mkQ]
  have hcoord : e.symm (F y) = fun i => w i • e.symm y i := by
    calc
      e.symm (F y) = e.symm (F (e (e.symm y))) := by rw [e.apply_symm_apply]
      _ = fun i => w i • e.symm y i := by
        rw [scale_eq_of_splitSector S e he F w hF, e.symm_apply_apply]
  rw [hcoord, map_smul]

/-- A functional on the normal quotient is a sum of functionals on its quotient sectors. -/
def splitSectorQuotientDualEquiv :
    ((j : J) → Module.Dual K (S j ⧸ V.comap (S j).subtype)) ≃ₗ[K] Module.Dual K (M ⧸ V) :=
  (LinearMap.lsum K (fun j => S j ⧸ V.comap (S j).subtype) K).trans
    (splitSectorQuotientEquiv S e he V hV).dualMap

theorem splitSectorQuotientDualEquiv_apply
    (l : (j : J) → Module.Dual K (S j ⧸ V.comap (S j).subtype)) (x : M ⧸ V) :
    splitSectorQuotientDualEquiv S e he V hV l x =
      ∑ j, l j (splitSectorQuotientEquiv S e he V hV x j) := by
  simp only [splitSectorQuotientDualEquiv, LinearEquiv.trans_apply, LinearEquiv.dualMap_apply,
    LinearMap.lsum_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]

@[simp]
theorem splitSectorQuotientDualEquiv_single_apply (j : J)
    (l : Module.Dual K (S j ⧸ V.comap (S j).subtype)) (x : M ⧸ V) :
    splitSectorQuotientDualEquiv S e he V hV (Pi.single j l) x =
      l (splitSectorQuotientEquiv S e he V hV x j) := by
  rw [splitSectorQuotientDualEquiv_apply, Finset.sum_eq_single j, Pi.single_eq_same]
  · intro i _ hij
    rw [Pi.single_eq_of_ne hij, LinearMap.zero_apply]
  · simp

include hF in
/-- A functional supported in one quotient sector is an eigenvector for the dual operator. -/
theorem splitSectorQuotientDualEquiv_single_mapQ (hFV : V ≤ V.comap F) (j : J)
    (l : Module.Dual K (S j ⧸ V.comap (S j).subtype)) :
    (V.mapQ V F hFV).dualMap (splitSectorQuotientDualEquiv S e he V hV (Pi.single j l)) =
      w j • splitSectorQuotientDualEquiv S e he V hV (Pi.single j l) := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.dualMap_apply, splitSectorQuotientDualEquiv_single_apply,
    LinearMap.smul_apply, splitSectorQuotientEquiv_mapQ S e he V hV F w hF hFV, map_smul]

end QtSelection.Geometry.Character
