module

public import QtSelection.Macdonald.Duality.Omega
public import QtSelection.Macdonald.PowerSumPairing.Orthogonality

/-!
# Multiplicativity of degreewise power-sum scaling

Scaling a power sum by a prescribed function of its degree acts
multiplicatively on homogeneous products whenever their power-sum bases are
available in the same alphabet.
-/

@[expose] public section

noncomputable section

namespace QtSelection.Macdonald

open MvPolynomial

variable {K : Type*} [Field K]

/-- Multiplication as a bilinear map between finite homogeneous symmetric submodules. -/
def multiplyHomogeneous (N d e : ℕ) :
    TauCeti.symmetricHomogeneousSubmodule (Fin N) K d →ₗ[K]
      TauCeti.symmetricHomogeneousSubmodule (Fin N) K e →ₗ[K]
      TauCeti.symmetricHomogeneousSubmodule (Fin N) K (d + e) :=
  LinearMap.mk₂ K
    (fun x y ↦ ⟨x.1 * y.1, by
      have hx := TauCeti.mem_symmetricHomogeneousSubmodule.mp x.2
      have hy := TauCeti.mem_symmetricHomogeneousSubmodule.mp y.2
      exact TauCeti.mem_symmetricHomogeneousSubmodule.mpr ⟨hx.1.mul hy.1, hx.2.mul hy.2⟩⟩)
    (fun _ _ _ ↦ Subtype.ext (add_mul _ _ _))
    (fun _ _ _ ↦ Subtype.ext (Algebra.smul_mul_assoc _ _ _))
    (fun _ _ _ ↦ Subtype.ext (mul_add _ _ _))
    (fun _ _ _ ↦ Subtype.ext (Algebra.mul_smul_comm _ _ _))

/-- The multiset union of two partitions, with size given by their sum. -/
def concatenateParts {d e : ℕ} (rho : d.Partition) (tau : e.Partition) : (d + e).Partition where
  parts := rho.parts + tau.parts
  parts_pos := fun h ↦ (Multiset.mem_add.mp h).elim rho.parts_pos tau.parts_pos
  parts_sum := by rw [Multiset.sum_add, rho.parts_sum, tau.parts_sum]

@[simp]
theorem multiplyHomogeneous_powerSumVector (N : ℕ) {d e : ℕ} (rho : d.Partition)
    (tau : e.Partition) :
    multiplyHomogeneous N d e (powerSumVector (K := K) N rho) (powerSumVector N tau) =
      powerSumVector N (concatenateParts rho tau) := by
  apply Subtype.ext
  change psumPart (Fin N) K rho * psumPart (Fin N) K tau =
    psumPart (Fin N) K (concatenateParts rho tau)
  simp only [psumPart, concatenateParts, Multiset.map_add, Multiset.prod_add]

/-- Scaling the power-sum generators by (w) commutes with multiplication of homogeneous
symmetric polynomials in the stable range. The hypotheses identify the three bases with the
products of power sums, so any fixed construction of those bases can be used. -/
theorem diagonalBasisMap_mul_of_powerSumBasis (N d e : ℕ)
    (bd : Module.Basis d.Partition K (TauCeti.symmetricHomogeneousSubmodule (Fin N) K d))
    (be : Module.Basis e.Partition K (TauCeti.symmetricHomogeneousSubmodule (Fin N) K e))
    (bs : Module.Basis (d + e).Partition K
      (TauCeti.symmetricHomogeneousSubmodule (Fin N) K (d + e)))
    (hd : ∀ rho, bd rho = powerSumVector N rho)
    (he : ∀ tau, be tau = powerSumVector N tau)
    (hs : ∀ rho, bs rho = powerSumVector N rho)
    (w : ℕ → K)
    (x : TauCeti.symmetricHomogeneousSubmodule (Fin N) K d)
    (y : TauCeti.symmetricHomogeneousSubmodule (Fin N) K e) :
    diagonalBasisMap bs (fun rho ↦ (rho.parts.map w).prod) (multiplyHomogeneous N d e x y) =
      multiplyHomogeneous N d e
        (diagonalBasisMap bd (fun rho ↦ (rho.parts.map w).prod) x)
        (diagonalBasisMap be (fun tau ↦ (tau.parts.map w).prod) y) := by
  let Sd := diagonalBasisMap bd (fun rho ↦ (rho.parts.map w).prod)
  let Se := diagonalBasisMap be (fun tau ↦ (tau.parts.map w).prod)
  let Ss := diagonalBasisMap bs (fun rho ↦ (rho.parts.map w).prod)
  let M := multiplyHomogeneous (K := K) N d e
  have H : M.compr₂ Ss = M.compl₁₂ Sd Se := by
    apply LinearMap.ext_basis bd be
    intro rho tau
    rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply]
    dsimp only [Sd, Se]
    rw [diagonalBasisMap_apply_basis, diagonalBasisMap_apply_basis]
    change Ss (M (bd rho) (be tau)) =
      M ((rho.parts.map w).prod • bd rho) ((tau.parts.map w).prod • be tau)
    rw [LinearMap.map_smul₂, map_smul, smul_smul, hd rho, he tau]
    change Ss (multiplyHomogeneous N d e (powerSumVector N rho) (powerSumVector N tau)) =
      ((rho.parts.map w).prod * (tau.parts.map w).prod) •
        multiplyHomogeneous N d e (powerSumVector N rho) (powerSumVector N tau)
    rw [multiplyHomogeneous_powerSumVector, ← hs]
    dsimp only [Ss]
    rw [diagonalBasisMap_apply_basis]
    simp only [concatenateParts, Multiset.map_add, Multiset.prod_add]
  exact DFunLike.congr_fun (DFunLike.congr_fun H x) y

end QtSelection.Macdonald
