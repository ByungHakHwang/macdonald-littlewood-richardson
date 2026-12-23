import QtSelection.ContentRule.Readings
import QtSelection.Geometry.MonomialTangent.TracePairingFamilyWeights
import QtSelection.Geometry.Replication.TorusProjection

/-!
# Lagrangian subspaces for the signed trace form

The signed trace form on the tangent families of three diagrams is alternating and
pairs a bidegree only with the complementary one. So if a subspace is its own orthogonal
and contains the homogeneous components of its elements, then its parts of complementary
bidegrees are the annihilators of each other. If an input is empty, then the diagonal of
the other two factors is its own orthogonal.
-/

noncomputable section

namespace QtSelection.ContentRule

open MvPolynomial Geometry Geometry.MonomialTangent Geometry.Replication

section Bilinear

variable {K V : Type*} [Field K] [AddCommMonoid V] [Module K V] {B : LinearMap.BilinForm K V}

private theorem eq_of_nondegenerate (hB : B.Nondegenerate) {y z : V}
    (h : ∀ x, B x y = B x z) : y = z := by
  have h₀ : y + (-1 : K) • z = 0 := hB.2 _ fun x ↦ by simp [h]
  have h₁ : (-1 : K) • z + z = 0 := by simpa using (add_smul (-1 : K) 1 z).symm
  rw [← add_zero y, ← h₁, ← add_assoc, h₀, zero_add]

private theorem mem_iff_of_projections {W S : Submodule K V} (hW : W = B.orthogonal W)
    {ι : Type*} [Fintype ι] {p : ι → V → V} (hp : ∀ x, ∑ i, p i x = x) {y : V}
    (h : ∀ i, ∀ x ∈ W, p i x ∈ W ⊓ S ∨ B (p i x) y = 0) :
    y ∈ W ↔ ∀ x ∈ W ⊓ S, B x y = 0 := by
  refine ⟨fun hy x hx ↦ LinearMap.BilinForm.mem_orthogonal_iff.mp (hW.le hy) x hx.1,
    fun hy ↦ hW.ge (LinearMap.BilinForm.mem_orthogonal_iff.mpr fun x hx ↦ ?_)⟩
  rw [← hp x, LinearMap.map_sum₂]
  exact Finset.sum_eq_zero fun i _ ↦ (h i x hx).elim (hy _) id

private theorem lagrangian_of_diagonal {M : Type*} [AddCommMonoid M] [Module K M]
    {b : LinearMap.BilinForm K M} (hb : b.Nondegenerate) {p q : V → M} {W : Submodule K V}
    (hW : ∀ y, y ∈ W ↔ p y = q y) (hB : ∀ x y, b (p x) (p y) = b (q x) (q y) ↔ B x y = 0)
    (hd : ∀ m, ∃ x, p x = m ∧ q x = m) : W = B.orthogonal W := by
  ext y
  rw [LinearMap.BilinForm.mem_orthogonal_iff, hW]
  refine ⟨fun h x hx ↦ (hB x y).mp (by rw [(hW x).mp hx, h]),
    fun h ↦ eq_of_nondegenerate hb fun m ↦ ?_⟩
  obtain ⟨x, hp, hq⟩ := hd m
  have := (hB x y).mpr (h x ((hW x).mpr (hp.trans hq.symm)))
  rwa [hp, hq] at this

end Bilinear

variable {K : Type*} [Field K]

local notation "tangentAt" μ =>
  diagramIdeal K μ →ₗ[MvPolynomial (Fin 2) K] MvPolynomial (Fin 2) K ⧸ diagramIdeal K μ

section Family

variable {D : Role → YoungDiagram}

local notation "traceB" => familyTraceForm K D (roleTraceSign K)

private theorem traceForm_apply (φ ψ) : traceB φ ψ =
    monomialTraceForm K (D .left) (φ .left) (ψ .left) +
      monomialTraceForm K (D .right) (φ .right) (ψ .right) -
        monomialTraceForm K (D .output) (φ .output) (ψ .output) := by
  have h (f : Role → K) : ∑ r, f r = f .left + (f .right + f .output) := by
    change ∑ r ∈ Role.all, f r = _
    simp [Role.all]
  rw [familyTraceForm_apply, h, roleTraceSign, roleTraceSign, roleTraceSign]
  ring

open SymplecticReduction in
private theorem neg_of_model {ι : Type*} [Fintype ι] (μ : YoungDiagram) (X Y : Matrix ι ι K)
    (F : commutingDeformations X Y →ₗ[K] tangentAt μ) (hF : Function.Surjective F)
    (B : LinearMap.BilinForm K (tangentAt μ))
    (hB : ∀ p q, B (F p) (F q) = traceForm p.val q.val) (x y : tangentAt μ) :
    -B x y = B y x := by
  obtain ⟨p, rfl⟩ := hF x
  obtain ⟨q, rfl⟩ := hF y
  rw [hB, hB]
  exact LinearMap.BilinForm.IsAlt.neg_eq traceForm_isAlt _ _

private theorem monomialTraceForm_neg (μ : YoungDiagram) (x y : tangentAt μ) :
    -monomialTraceForm K μ x y = monomialTraceForm K μ y x :=
  neg_of_model μ (TraceBridge.diagramMatrixPoint K μ).x (TraceBridge.diagramMatrixPoint K μ).y _
    (monomialMatrixToTangent_surjective K μ) (monomialTraceForm K μ) (monomialTraceForm_mk K μ) x y

/-- The signed trace form is antisymmetric. -/
theorem familyTraceForm_neg (φ ψ) : -traceB φ ψ = traceB ψ φ := by
  rw [traceForm_apply, traceForm_apply, ← monomialTraceForm_neg _ (φ .left),
    ← monomialTraceForm_neg _ (φ .right), ← monomialTraceForm_neg _ (φ .output)]
  ring

private theorem mem_iff_of_pairing (B : LinearMap.BilinForm K (DiagramTangentFamily K D))
    (hB : ∀ (d e : ℤ × ℤ) (φ ψ), φ ∈ tangentFamilySector K D d.1 d.2 →
      ψ ∈ tangentFamilySector K D e.1 e.2 → d + e ≠ (-1, -1) → B φ ψ = 0)
    {V : Submodule K (DiagramTangentFamily K D)} (hV : V = B.orthogonal V)
    (hproj : ∀ d, ∀ φ ∈ V, tangentFamilyDegreeProject K D d φ ∈ V) {d e : ℤ × ℤ}
    (hd : d + e = (-1, -1)) {ψ} (hψ : ψ ∈ tangentFamilySector K D e.1 e.2) :
    ψ ∈ V ↔ ∀ φ ∈ V ⊓ tangentFamilySector K D d.1 d.2, B φ ψ = 0 := by
  refine mem_iff_of_projections hV (sum_tangentFamilyDegreeProject K D) fun c φ hφ ↦ ?_
  have hc := tangentFamilyDegreeProject_mem_sector K D c.1 φ
  by_cases hcd : c.1 = d
  · exact .inl ⟨hproj _ _ hφ, hcd ▸ hc⟩
  · exact .inr (hB _ _ _ _ hc hψ fun hs ↦ hcd (add_right_cancel (hs.trans hd.symm)))

/-- For a graded Lagrangian subspace, a homogeneous vector belongs to the subspace if
and only if it is orthogonal to the part of the complementary bidegree. -/
theorem mem_lagrangian_iff {V : Submodule K (DiagramTangentFamily K D)}
    (hV : V = (traceB).orthogonal V)
    (hproj : ∀ d, ∀ φ ∈ V, tangentFamilyDegreeProject K D d φ ∈ V) {d e : ℤ × ℤ}
    (hd : d + e = (-1, -1)) {ψ} (hψ : ψ ∈ tangentFamilySector K D e.1 e.2) :
    ψ ∈ V ↔ ∀ φ ∈ V ⊓ tangentFamilySector K D d.1 d.2, traceB φ ψ = 0 :=
  mem_iff_of_pairing traceB (fun _ _ _ _ ↦ familyTraceForm_eq_zero_of_weight K D _) hV hproj hd hψ

end Family

section Empty

private theorem monomialTraceForm_eq_zero {μ : YoungDiagram} (h : μ = ⊥) (x y : tangentAt μ) :
    monomialTraceForm K μ x y = 0 := by
  subst h
  let _ := finiteDimensional_monomialTangent K (⊥ : YoungDiagram)
  rw [(Module.finrank_zero_iff.mp (finrank_monomialTangent K (⊥ : YoungDiagram))).elim x 0,
    map_zero, LinearMap.zero_apply]

private theorem monomialTraceForm_congr {μ ν : YoungDiagram} (h : μ = ν) {x y : tangentAt μ}
    {x' y' : tangentAt ν} (hx : x' ≍ x) (hy : y' ≍ y) :
    monomialTraceForm K ν x' y' = monomialTraceForm K μ x y := by
  subst h
  rw [eq_of_heq hx, eq_of_heq hy]

private theorem heq_iff_cast {μ ν : YoungDiagram} (h : μ = ν) (x : tangentAt μ)
    (y : tangentAt ν) : y ≍ x ↔ y = h ▸ x := by
  subst h
  exact heq_iff_eq

variable {D : Role → YoungDiagram} {r s : Role}

private theorem lagrangian_of_pairing (h : D s = D .output)
    {b : LinearMap.BilinForm K (tangentAt (D .output))} (hb : b.Nondegenerate)
    {B : LinearMap.BilinForm K (DiagramTangentFamily K D)}
    (hB : ∀ φ ψ : DiagramTangentFamily K D,
      b (φ .output) (ψ .output) = b (h ▸ φ s) (h ▸ ψ s) ↔ B φ ψ = 0)
    (hd : ∀ x, ∃ φ : DiagramTangentFamily K D, φ .output = x ∧ h ▸ φ s = x)
    {V : Submodule K (DiagramTangentFamily K D)} (hV : ∀ φ, φ ∈ V ↔ φ .output ≍ φ s) :
    V = B.orthogonal V :=
  lagrangian_of_diagonal (p := fun φ ↦ φ .output) (q := fun φ ↦ h ▸ φ s) hb
    (fun φ ↦ (hV φ).trans (heq_iff_cast h _ _)) hB hd

variable (hr : r = .left ∧ s = .right ∨ r = .right ∧ s = .left) (h : D s = D .output)
include hr

private theorem traceForm_eq_zero_iff (h₀ : D r = ⊥) (φ ψ : DiagramTangentFamily K D) :
    monomialTraceForm K (D .output) (φ .output) (ψ .output) =
      monomialTraceForm K (D .output) (h ▸ φ s) (h ▸ ψ s) ↔
        familyTraceForm K D (roleTraceSign K) φ ψ = 0 := by
  have hzero := monomialTraceForm_eq_zero h₀ (φ r) (ψ r)
  rw [monomialTraceForm_congr h ((heq_iff_cast h _ _).mpr rfl) ((heq_iff_cast h _ _).mpr rfl),
    traceForm_apply]
  rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [hzero, sub_eq_zero, eq_comm]
  · rw [zero_add]
  · rw [add_zero]

private theorem exists_diagonal (x : tangentAt (D .output)) :
    ∃ φ : DiagramTangentFamily K D, φ .output = x ∧ h ▸ φ s = x := by
  have hx := ((heq_iff_cast h _ _).mp ((heq_iff_cast h.symm x _).mpr rfl).symm).symm
  rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨fun | .left => 0 | .right => h.symm ▸ x | .output => x, rfl, hx⟩
  · exact ⟨fun | .left => h.symm ▸ x | .right => 0 | .output => x, rfl, hx⟩

include h in
/-- If one input is empty, then the diagonal of the other two factors is Lagrangian. -/
theorem lagrangian_of_empty (h₀ : D r = ⊥)
    {V : Submodule K (DiagramTangentFamily K D)} (hV : ∀ φ, φ ∈ V ↔ φ .output ≍ φ s) :
    V = (familyTraceForm K D (roleTraceSign K)).orthogonal V :=
  lagrangian_of_pairing h (monomialTraceForm_nondegenerate K _) (traceForm_eq_zero_iff hr h h₀)
    (exists_diagonal hr h) hV

end Empty

end QtSelection.ContentRule
