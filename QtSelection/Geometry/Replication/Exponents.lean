import QtSelection.Geometry.Replication.TangentSubspace
import QtSelection.FirstOrder.Replication

/-!
# Replication of the Euler hook table

For a subspace of the three ambient tangent spaces, the exponent at a hook
is the rank of its lower bidegree sector less the two input hook counts.
This signed table is finitely supported and the sector comparison gives
horizontal replication of its exponents.
-/

noncomputable section

namespace QtSelection.Geometry.Replication

open MonomialTangent

variable (k : Type*) [Field k] (D : Role → YoungDiagram)

/-- The hook shapes occurring in at least one of the three diagrams. -/
def ambientHooks : Finset Hook :=
  Finset.univ.biUnion fun i : Role => (D i).cells.image (hook (D i))

theorem hook_mem_ambientHooks (i : Role) {c : ℕ × ℕ} (hc : c ∈ (D i).cells) :
    hook (D i) c ∈ ambientHooks D :=
  Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hc⟩

private theorem hookMultiplicity_zero_of_not_mem (a l : ℕ)
    (h : (a, l) ∉ ambientHooks D) (i : Role) : hookMultiplicity (D i) a l = 0 := by
  rw [hookMultiplicity, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c hc he
  apply h
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨c, hc, he⟩⟩

private theorem tangentFamilySector_lower_eq_bot_of_not_mem (a l : ℕ)
    (h : (a, l) ∉ ambientHooks D) :
    tangentFamilySector k D (-((a + 1 : ℕ) : ℤ)) (l : ℤ) = ⊥ := by
  apply le_antisymm _ bot_le
  intro φ hφ
  rw [Submodule.mem_bot]
  funext i
  have hr := finrank_homogeneousSector_lower k (D i) (a + 1) l (Nat.zero_lt_succ a)
  rw [Nat.add_sub_cancel, hookMultiplicity_zero_of_not_mem D a l h i] at hr
  let _ : FiniteDimensional k
      (diagramIdeal k (D i) →ₗ[Plane k] Plane k ⧸ diagramIdeal k (D i)) :=
    finiteDimensional_monomialTangent k (D i)
  have hbot := Submodule.finrank_eq_zero.mp hr
  have hi := (mem_tangentFamilySector k D _ _ φ).mp hφ i
  rwa [hbot, Submodule.mem_bot] at hi

/-- The dimension of a subspace in the lower bidegree of a hook. -/
def lowerHookSectorRank (V : Submodule k (DiagramTangentFamily k D)) (a l : ℕ) : ℕ :=
  Module.finrank k
    (V ⊓ tangentFamilySector k D (-((a + 1 : ℕ) : ℤ)) l : Submodule k (DiagramTangentFamily k D))

/-- The signed exponent of the Euler factor at the given arm and leg. -/
def eulerHookExponent (V : Submodule k (DiagramTangentFamily k D)) (a l : ℕ) : ℤ :=
  (lowerHookSectorRank k D V a l : ℤ) -
    (hookMultiplicity (D .left) a l : ℤ) -
    (hookMultiplicity (D .right) a l : ℤ)

/-- Lower-sector ranks and input hook counts give a finitely supported exponent table. -/
def eulerHookTable (V : Submodule k (DiagramTangentFamily k D)) : Hook →₀ ℤ :=
  Finsupp.onFinset (ambientHooks D) (fun h => eulerHookExponent k D V h.1 h.2) (by
    classical
    rintro ⟨a, l⟩ ha
    by_contra h
    apply ha
    change eulerHookExponent k D V a l = 0
    unfold eulerHookExponent lowerHookSectorRank
    rw [tangentFamilySector_lower_eq_bot_of_not_mem k D a l h, inf_bot_eq, finrank_bot,
      hookMultiplicity_zero_of_not_mem D a l h .left,
      hookMultiplicity_zero_of_not_mem D a l h .right]
    simp)

@[simp] theorem eulerHookTable_apply (V : Submodule k (DiagramTangentFamily k D)) (a l : ℕ) :
    eulerHookTable k D V (a, l) = eulerHookExponent k D V a l :=
  Finsupp.onFinset_apply

theorem eulerHookTable_support_subset (V : Submodule k (DiagramTangentFamily k D)) :
    (eulerHookTable k D V).support ⊆ ambientHooks D :=
  Finsupp.support_onFinset_subset

/-- The ambient lower bidegree has one basis vector per cell of that hook
across all three diagrams. -/
theorem finrank_tangentFamilySector_lower (a l : ℕ) :
    Module.finrank k (tangentFamilySector k D (-((a + 1 : ℕ) : ℤ)) l) =
      hookMultiplicity (D .left) a l + hookMultiplicity (D .right) a l +
        hookMultiplicity (D .output) a l := by
  let u : ℤ := -((a + 1 : ℕ) : ℤ)
  let e : tangentFamilySector k D u l ≃ₗ[k] (i : Role) → homogeneousSector k (D i) u l :=
    { toFun := fun x i => ⟨x.val i, (mem_tangentFamilySector k D u l x.val).mp x.prop i⟩
      invFun := fun f => ⟨fun i => (f i).val, (mem_tangentFamilySector k D u l _).mpr
        fun i => (f i).prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let _ (i : Role) : Module.Finite k (homogeneousSector k (D i) u l) := by
    let _ := finiteDimensional_monomialTangent k (D i)
    exact FiniteDimensional.finiteDimensional_submodule (homogeneousSector k (D i) u l)
  let _ (i : Role) : Module.Free k (homogeneousSector k (D i) u l) :=
    Module.Free.of_divisionRing k (homogeneousSector k (D i) u l)
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  simp only [u, finrank_homogeneousSector_lower k _ (a + 1) l (Nat.zero_lt_succ a),
    Nat.add_sub_cancel]
  change ∑ i ∈ Role.all, hookMultiplicity (D i) a l = _
  simp [Role.all, add_comm, add_left_comm]

theorem lowerHookSectorRank_le (V : Submodule k (DiagramTangentFamily k D)) (a l : ℕ) :
    lowerHookSectorRank k D V a l ≤ hookMultiplicity (D .left) a l +
      hookMultiplicity (D .right) a l + hookMultiplicity (D .output) a l := by
  let _ (i : Role) := finiteDimensional_monomialTangent k (D i)
  let hAmbient : Module.Finite k (DiagramTangentFamily k D) := Module.Finite.pi
  let _ : Module.Finite k (tangentFamilySector k D (-((a + 1 : ℕ) : ℤ)) l) :=
    @FiniteDimensional.finiteDimensional_submodule k (DiagramTangentFamily k D)
      _ _ _ hAmbient (tangentFamilySector k D (-((a + 1 : ℕ) : ℤ)) l)
  unfold lowerHookSectorRank
  rw [← finrank_tangentFamilySector_lower k D a l]
  apply Submodule.finrank_mono
  exact inf_le_right

/-- On a contained triple, every supported exponent has leg strictly less
than the output height. -/
theorem eulerHookTable_leg_lt_output (V : Submodule k (DiagramTangentFamily k D))
    (hContained : ∀ i, D i ≤ D .output) {h : Hook} (hh : h ∈ (eulerHookTable k D V).support) :
    h.2 < (D .output).colLen 0 := by
  have hAmbient := eulerHookTable_support_subset k D V hh
  obtain ⟨i, _, hc⟩ := Finset.mem_biUnion.mp hAmbient
  obtain ⟨c, hCell, he⟩ := Finset.mem_image.mp hc
  rw [← he]
  exact (leg_lt_height ((YoungDiagram.mem_cells c).mp hCell)).trans_le (colLen_mono (hContained i) 0)

/-- Restricting a contained triple's Euler table to the output height retains
every exponent. -/
theorem eulerHookTable_restrictLegs (V : Submodule k (DiagramTangentFamily k D))
    (hContained : ∀ i, D i ≤ D .output) :
    (restrictLegs ((D .output).colLen 0) (eulerHookTable k D V)).embDomain
      (finiteLegHook ((D .output).colLen 0)) = eulerHookTable k D V := by
  change embedLegs (restrictLegs ((D .output).colLen 0) (eulerHookTable k D V)) = _
  exact embedLegs_restrictLegs _ (fun _ h => eulerHookTable_leg_lt_output k D V hContained h)

variable {N : ℕ} (hN : 0 < N)
variable (V : Submodule k (DiagramTangentFamily k D))
  (W : Submodule k (DiagramTangentFamily k fun i => stretch N (D i)))

/-- Once all residue summands fill the stretched subspace, each stretched hook
has the same Euler exponent as its original hook. -/
theorem eulerHookTable_replication_apply (hW : replicatedTangentSubspace k D hN V = W)
    (a l : ℕ) (e : Fin N) :
    eulerHookTable k (fun i => stretch N (D i)) W (N * a + e.val, l) =
      eulerHookTable k D V (a, l) := by
  simp only [eulerHookTable_apply, eulerHookExponent, lowerHookSectorRank,
    finrank_lowerSector_replication k D hN V W hW a l e,
    hookMultiplicity_stretch _ e.isLt]

/-- A stretched tangent subspace filled by the residue summands has the
replicated Euler hook table. -/
theorem eulerHookTable_replication_of_subspace_eq
    (hW : replicatedTangentSubspace k D hN V = W) :
    eulerHookTable k (fun i => stretch N (D i)) W =
      replicateHookTable N (eulerHookTable k D V) := by
  apply Finsupp.ext
  rintro ⟨a, l⟩
  let e : Fin N := ⟨a % N, Nat.mod_lt a hN⟩
  have ha : N * (a / N) + e.val = a := Nat.div_add_mod a N
  rw [← ha]
  exact (eulerHookTable_replication_apply k D hN V W hW (a / N) l e).trans
    (replicateHookTable_apply_block e.isLt _ (a / N) l).symm

end QtSelection.Geometry.Replication
