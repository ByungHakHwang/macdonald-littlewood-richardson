import QtSelection.ContentRule.GraphTangents

/-!
# Coordinates of tangent families

The coefficients of the images of the row generators identify the tangent families of a triple
with functions on the triples of a diagram, a generator row and a standard cell. We prove a block
decomposition for spaces stable under the projections of a grading and a dimension bound from top
parts. The tangent space of an LR-one triple has one dimension for each cell, and its part of degree
`l` in `y` is the sum of the lower hook sectors of leg `l`.
-/

noncomputable section

namespace QtSelection.ContentRule

open Module MvPolynomial Geometry Geometry.MonomialTangent Geometry.Replication Finset

section Blocks

variable {Ω β : Type*} [DecidableEq β] (f : Ω → β)

/-- The projection onto the coordinates of a block. -/
def blockProj (b : β) : (Ω → ℂ) →ₗ[ℂ] (Ω → ℂ) where
  toFun e ω := if f ω = b then e ω else 0
  map_add' e e' := funext fun ω ↦ by by_cases h : f ω = b <;> simp [h]
  map_smul' c e := funext fun ω ↦ by by_cases h : f ω = b <;> simp [h]

theorem blockProj_apply (b : β) (e : Ω → ℂ) (ω : Ω) :
    blockProj f b e ω = if f ω = b then e ω else 0 := rfl

/-- The functions supported on a block. -/
def blockSpace (b : β) : Submodule ℂ (Ω → ℂ) where
  carrier := {e | ∀ ω, f ω ≠ b → e ω = 0}
  add_mem' ha hb ω h := by simp [ha ω h, hb ω h]
  zero_mem' _ _ := rfl
  smul_mem' c e he ω h := by simp [he ω h]

omit [DecidableEq β] in
private theorem mem_blockSpace {b : β} {e : Ω → ℂ} : e ∈ blockSpace f b ↔ ∀ ω, f ω ≠ b → e ω = 0 :=
  Iff.rfl

private theorem blockProj_mem_blockSpace (b : β) (e : Ω → ℂ) : blockProj f b e ∈ blockSpace f b :=
  fun ω h ↦ by simp [blockProj_apply, h]

/-- A space stable under the projections onto the blocks is the direct sum of its parts in the
blocks. -/
private theorem finrank_eq_sum_blocks [Fintype Ω] {W : Submodule ℂ (Ω → ℂ)}
    (hW : ∀ b, ∀ w ∈ W, blockProj f b w ∈ W)
    (F : Finset β) (hF : ∀ ω, f ω ∈ F) :
    finrank ℂ W = ∑ b ∈ F, finrank ℂ (W ⊓ blockSpace f b : Submodule ℂ (Ω → ℂ)) := by
  let e : W ≃ₗ[ℂ] ((b : F) → (W ⊓ blockSpace f b : Submodule ℂ (Ω → ℂ))) :=
    { toFun w b := ⟨blockProj f b w, hW b w w.2, blockProj_mem_blockSpace f b w⟩
      invFun g := ⟨∑ b, (g b : Ω → ℂ), W.sum_mem fun b _ ↦ (g b).2.1⟩
      left_inv w := by
        apply Subtype.ext
        funext ω
        simp only [Finset.sum_apply, blockProj_apply]
        rw [Fintype.sum_eq_single ⟨f ω, hF ω⟩ fun b hb ↦ ?_]
        · simp
        · rw [ite_eq_right fun h ↦ hb (Subtype.ext h.symm)]
      right_inv g := by
        funext b
        apply Subtype.ext
        funext ω
        simp only [blockProj_apply, Finset.sum_apply]
        split_ifs with h
        · rw [Fintype.sum_eq_single b fun b' hb' ↦ (g b').2.2 ω fun h' ↦ hb' (Subtype.ext
            (h'.symm.trans h))]
        · exact ((g b).2.2 ω h).symm
      map_add' w w' := by
        funext b
        exact Subtype.ext (map_add _ _ _)
      map_smul' c w := by
        funext b
        exact Subtype.ext (map_smul _ _ _) }
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  exact Finset.sum_coe_sort F fun b ↦ finrank ℂ (W ⊓ blockSpace f b : Submodule ℂ (Ω → ℂ))

end Blocks

section Graded

variable {Ω : Type*} [Fintype Ω] (deg : Ω → ℤ)

/-- The functions vanishing in degrees above `N`. -/
private def lowSpace (N : ℤ) : Submodule ℂ (Ω → ℂ) where
  carrier := {e | ∀ ω, N < deg ω → e ω = 0}
  add_mem' ha hb ω h := by simp [ha ω h, hb ω h]
  zero_mem' _ _ := rfl
  smul_mem' c e he ω h := by simp [he ω h]

/-- If the top degree parts of the vectors of `L` lie in `W`, then `L` is at most as large as
`W`. -/
theorem finrank_le_of_initial {L W : Submodule ℂ (Ω → ℂ)}
    (hL : ∀ e ∈ L, ∀ N : ℤ, (∀ ω, N < deg ω → e ω = 0) → blockProj deg N e ∈ W) :
    finrank ℂ L ≤ finrank ℂ W := by
  set B : ℤ := ∑ ω, |deg ω|
  have hB (ω : Ω) : |deg ω| ≤ B :=
    Finset.single_le_sum (f := fun ω ↦ |deg ω|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ ω)
  have step (n : ℕ) : finrank ℂ (L ⊓ lowSpace deg (-B - 1 + n) : Submodule ℂ (Ω → ℂ)) ≤
      finrank ℂ (W ⊓ lowSpace deg (-B - 1 + n) : Submodule ℂ (Ω → ℂ)) := by
    induction n with
    | zero =>
      have h0 : (L ⊓ lowSpace deg (-B - 1 + (0 : ℕ)) : Submodule ℂ (Ω → ℂ)) = ⊥ := by
        refine eq_bot_iff.mpr fun e he ↦ (Submodule.mem_bot ℂ).mpr (funext fun ω ↦ he.2 ω ?_)
        have := abs_le.mp (hB ω)
        push_cast
        linarith
      rw [h0, finrank_bot]
      exact Nat.zero_le _
    | succ n ih =>
      set N : ℤ := -B - 1 + (n + 1 : ℕ)
      have hN : -B - 1 + (n : ℕ) = N - 1 := by simp [N]; ring
      rw [hN] at ih
      set A := (L ⊓ lowSpace deg N : Submodule ℂ (Ω → ℂ))
      let g := (blockProj deg N).domRestrict A
      have hrange : LinearMap.range g ≤ W ⊓ blockSpace deg N := by
        rintro _ ⟨e, rfl⟩
        exact ⟨hL e e.2.1 N e.2.2, blockProj_mem_blockSpace deg N e⟩
      have hker : (LinearMap.ker g).map A.subtype ≤ L ⊓ lowSpace deg (N - 1) := by
        rintro _ ⟨e, he, rfl⟩
        refine ⟨e.2.1, fun ω hω ↦ ?_⟩
        by_cases h : deg ω = N
        · have := congrFun (LinearMap.mem_ker.mp he) ω
          simpa [g, blockProj_apply, h] using this
        · exact e.2.2 ω (by omega)
      have hdisj : (W ⊓ lowSpace deg (N - 1) : Submodule ℂ (Ω → ℂ)) ⊓
          (W ⊓ blockSpace deg N) = ⊥ := by
        refine eq_bot_iff.mpr fun e he ↦ (Submodule.mem_bot ℂ).mpr (funext fun ω ↦ ?_)
        by_cases h : deg ω = N
        · exact he.1.2 ω (by omega)
        · exact he.2.2 ω h
      have hsup : (W ⊓ lowSpace deg (N - 1) : Submodule ℂ (Ω → ℂ)) ⊔
          (W ⊓ blockSpace deg N) ≤ W ⊓ lowSpace deg N := by
        refine sup_le (inf_le_inf_left _ fun e he ω hω ↦ he ω (by omega))
          (inf_le_inf_left _ fun e he ω hω ↦ he ω (by omega))
      have h1 := LinearMap.finrank_range_add_finrank_ker g
      have h2 := Submodule.finrank_mono hrange
      have h3 := Submodule.finrank_mono hker
      rw [Submodule.finrank_map_subtype_eq] at h3
      have h4 := Submodule.finrank_sup_add_finrank_inf_eq
        (W ⊓ lowSpace deg (N - 1) : Submodule ℂ (Ω → ℂ)) (W ⊓ blockSpace deg N)
      rw [hdisj, finrank_bot] at h4
      have h5 := Submodule.finrank_mono hsup
      omega
  have htop : lowSpace deg (-B - 1 + ((2 * B + 1).toNat : ℕ)) = ⊤ := by
    refine eq_top_iff.mpr fun e _ ω hω ↦ ?_
    have := abs_le.mp (hB ω)
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB ω)
    rw [Int.toNat_of_nonneg (by omega)] at hω
    omega
  have := step (2 * B + 1).toNat
  rwa [htop, inf_top_eq, inf_top_eq] at this

end Graded

section Coordinates

variable (T : DiagramTriple)

/-- The coordinates of the tangent families of a triple: a diagram, a generator row and a
standard cell. -/
abbrev Coord := Σ r : Role, GeneratorRow (T.diagram r) × StandardCell (T.diagram r)

/-- The coefficients of the images of the row generators. -/
def coords : DiagramTangentFamily ℂ T.diagram →ₗ[ℂ] (Coord T → ℂ) where
  toFun φ ω := quotientCoefficients ℂ (T.diagram ω.1) (φ ω.1 (rowGenerator ℂ _ ω.2.1)) ω.2.2
  map_add' φ ψ := funext fun ω ↦ by simp
  map_smul' c φ := funext fun ω ↦ by simp

theorem coords_apply (φ : DiagramTangentFamily ℂ T.diagram) (ω : Coord T) :
    coords T φ ω =
      quotientCoefficients ℂ (T.diagram ω.1) (φ ω.1 (rowGenerator ℂ _ ω.2.1)) ω.2.2 := rfl

/-- The bidegree of a coordinate. -/
def bideg (ω : Coord T) : ℤ × ℤ := rowCellDegree (T.diagram ω.1) ω.2.1 ω.2.2

/-- A tangent family is determined by its coordinates. -/
theorem coords_injective : Function.Injective (coords T) := by
  intro φ ψ h
  funext r
  apply hom_ext_rows ℂ (T.diagram r)
  intro i
  apply (quotientCoefficients ℂ (T.diagram r)).injective
  funext c
  exact congrFun h ⟨r, i, c⟩

private theorem coords_degreeProject (d : ℤ × ℤ) (φ : DiagramTangentFamily ℂ T.diagram) :
    coords T (tangentFamilyDegreeProject ℂ T.diagram d φ) = blockProj (bideg T) d (coords T φ) := by
  funext ω
  rw [blockProj_apply, coords_apply, coords_apply]
  change quotientCoefficients ℂ _ ((degreeProject ℂ (T.diagram ω.1) d.1 d.2 (φ ω.1)).val
    (rowGenerator ℂ _ ω.2.1)) ω.2.2 = _
  simp only [degreeProject_rowGenerator, coefficient_projectRowValue,
    degreeTarget_iff_rowCellDegree, Prod.eta]
  rfl

private theorem mem_sector_iff (u v : ℤ) (φ : DiagramTangentFamily ℂ T.diagram) :
    φ ∈ tangentFamilySector ℂ T.diagram u v ↔ coords T φ ∈ blockSpace (bideg T) (u, v) := by
  rw [mem_tangentFamilySector, mem_blockSpace]
  constructor
  · intro h ω hω
    exact (mem_homogeneousSector ℂ _ u v _).mp (h ω.1) ω.2.1 ω.2.2
      fun ht ↦ hω ((degreeTarget_iff_rowCellDegree _ _ _ _ _).mp ht)
  · intro h r
    rw [mem_homogeneousSector]
    intro i c hc
    exact h ⟨r, i, c⟩ fun ht ↦ hc ((degreeTarget_iff_rowCellDegree _ _ _ _ _).mpr ht)

/-- The coordinates of the tangent space of the union graph. -/
def coordSpace : Submodule ℂ (Coord T → ℂ) := (graphTangentSpace T).map (coords T)

variable {T}

private theorem finrank_coordSpace_inf (X : Submodule ℂ (Coord T → ℂ)) :
    finrank ℂ (coordSpace T ⊓ X : Submodule ℂ (Coord T → ℂ)) =
      finrank ℂ (graphTangentSpace T ⊓ X.comap (coords T) :
        Submodule ℂ (DiagramTangentFamily ℂ T.diagram)) := by
  have h : coordSpace T ⊓ X = (graphTangentSpace T ⊓ X.comap (coords T)).map (coords T) := by
    ext e
    constructor
    · rintro ⟨⟨φ, hφ, rfl⟩, he⟩
      exact ⟨φ, ⟨hφ, he⟩, rfl⟩
    · rintro ⟨φ, ⟨hφ, he⟩, rfl⟩
      exact ⟨⟨φ, hφ, rfl⟩, he⟩
  rw [h]
  exact (Submodule.equivMapOfInjective _ (coords_injective T) _).finrank_eq.symm

variable (hOne : LR.coefficient T.left T.right T.output = 1)
include hOne

private theorem blockProj_mem_coordSpace (d : ℤ × ℤ) {e : Coord T → ℂ} (he : e ∈ coordSpace T) :
    blockProj (bideg T) d e ∈ coordSpace T := by
  obtain ⟨φ, hφ, rfl⟩ := he
  rw [← coords_degreeProject]
  exact ⟨_, degreeProject_mem_graphTangentSpace hOne d hφ, rfl⟩

/-- The dimension of the tangent space of the union graph is the number of cells. -/
private theorem finrank_graphTangentSpace :
    finrank ℂ (graphTangentSpace T) = ∑ r, (T.diagram r).cells.card := by
  have (r : Role) := finiteDimensional_monomialTangent ℂ (T.diagram r)
  have (r : Role) := Module.Free.of_divisionRing ℂ
    (diagramIdeal ℂ (T.diagram r) →ₗ[Plane ℂ] Plane ℂ ⧸ diagramIdeal ℂ (T.diagram r))
  have : FiniteDimensional ℂ (DiagramTangentFamily ℂ T.diagram) := Module.Finite.pi
  have h := LinearMap.BilinForm.finrank_orthogonal (K := ℂ)
    (V := DiagramTangentFamily ℂ T.diagram) (B := familyTraceForm ℂ T.diagram (roleTraceSign ℂ))
    (familyTraceForm_nondegenerate ℂ T.diagram _ (roleTraceSign_ne_zero ℂ))
    (graphTangentSpace T)
  rw [← graphTangentSpace_eq_orthogonal hOne, Module.finrank_pi_fintype] at h
  simp only [finrank_monomialTangent] at h
  rw [← Finset.mul_sum] at h
  omega

end Coordinates

section Grading

/-- The degree in `y` of a coordinate. -/
def ydeg (T : DiagramTriple) (ω : Coord T) : ℤ := (bideg T ω).2

/-- The degree in `x` of a coordinate. -/
def xdeg (T : DiagramTriple) (ω : Coord T) : ℤ := (bideg T ω).1

/-- A diagram with shorter rows has at most as many rows. -/
theorem colLen_le_of_rowLen_le {μ η : YoungDiagram} (h : ∀ i, μ.rowLen i ≤ η.rowLen i) :
    μ.colLen 0 ≤ η.colLen 0 := by
  by_contra hlt
  have h1 := YoungDiagram.mem_iff_lt_colLen.mpr (not_le.mp hlt)
  rw [YoungDiagram.mem_iff_lt_rowLen] at h1
  have h2 := YoungDiagram.rowLen_eq_zero_of_colLen_le (μ := η) le_rfl
  have := h (η.colLen 0)
  omega

private theorem blockProj_mem_of_comp {Ω β γ : Type*} [Fintype Ω] [DecidableEq β] [DecidableEq γ]
    (f : Ω → β) (π : β → γ) {W : Submodule ℂ (Ω → ℂ)} (hW : ∀ b, ∀ w ∈ W, blockProj f b w ∈ W)
    (c : γ) {w : Ω → ℂ} (hw : w ∈ W) : blockProj (π ∘ f) c w ∈ W := by
  have h : blockProj (π ∘ f) c w =
      ∑ b ∈ (Finset.univ.image f).filter (π · = c), blockProj f b w := by
    funext ω
    rw [Finset.sum_apply, blockProj_apply]
    simp only [blockProj_apply, Function.comp_apply]
    rw [Finset.sum_ite_eq]
    simp
  rw [h]
  exact Submodule.sum_mem _ fun b _ ↦ hW b w hw

variable {T : DiagramTriple} (hOne : LR.coefficient T.left T.right T.output = 1)

include hOne in
private theorem blockProj_ydeg_mem (v : ℤ) {e : Coord T → ℂ} (he : e ∈ coordSpace T) :
    blockProj (ydeg T) v e ∈ coordSpace T :=
  blockProj_mem_of_comp (bideg T) Prod.snd (fun d _ h ↦ blockProj_mem_coordSpace hOne d h) v he

private theorem abs_ydeg_le (ω : Coord T) : |ydeg T ω| ≤ (T.diagram ω.1).colLen 0 := by
  obtain ⟨r, i, ⟨k, m⟩, hc⟩ := ω
  have h1 := YoungDiagram.mem_iff_lt_colLen.mp ((T.diagram r).up_left_mem le_rfl (Nat.zero_le m) hc)
  have h2 := Nat.lt_succ_iff.mp i.2
  simp only [ydeg, bideg, rowCellDegree]
  rw [abs_le]
  constructor <;> omega

private theorem abs_xdeg_le (ω : Coord T) : |xdeg T ω| ≤ (T.diagram ω.1).rowLen 0 := by
  obtain ⟨r, i, ⟨k, m⟩, hc⟩ := ω
  have h1 := YoungDiagram.mem_iff_lt_rowLen.mp ((T.diagram r).up_left_mem (Nat.zero_le k) le_rfl hc)
  have h2 := (T.diagram r).rowLen_anti 0 i (Nat.zero_le _)
  simp only [xdeg, bideg, rowCellDegree]
  rw [abs_le]
  constructor <;> omega

include hOne in
/-- The dimensions of the parts of the tangent space in the degrees in `y` add up to the number of
cells. -/
theorem sum_finrank_ydeg {B : ℕ} (hB : ∀ r, (T.diagram r).colLen 0 ≤ B) :
    ∑ v ∈ Finset.Icc (-(B : ℤ)) B,
      finrank ℂ (coordSpace T ⊓ blockSpace (ydeg T) v : Submodule ℂ (Coord T → ℂ)) =
        ∑ r, (T.diagram r).cells.card := by
  rw [← finrank_graphTangentSpace hOne, ← finrank_eq_sum_blocks (ydeg T)
    (fun v w hw ↦ blockProj_ydeg_mem hOne v hw) _ fun ω ↦ ?_]
  · exact (Submodule.equivMapOfInjective _ (coords_injective T) _).finrank_eq.symm
  · have := abs_le.mp ((abs_ydeg_le ω).trans (Nat.cast_le.mpr (hB ω.1)))
    exact Finset.mem_Icc.mpr this

section Sums

private theorem tangentFamilySector_eq_bot {u v : ℤ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    tangentFamilySector ℂ T.diagram u v = ⊥ := by
  refine eq_bot_iff.mpr fun φ hφ ↦ (Submodule.mem_bot ℂ).mpr (funext fun r ↦ ?_)
  have h := (mem_tangentFamilySector ℂ T.diagram u v φ).mp hφ r
  rw [homogeneousSector_eq_bot_of_nonneg ℂ _ hu hv] at h
  exact (Submodule.mem_bot ℂ).mp h

/-- The sectors of degree in `x` below minus all row lengths vanish. -/
theorem tangentFamilySector_eq_bot_of_lt {M : ℕ} (hM : ∀ r, (T.diagram r).rowLen 0 ≤ M) {u : ℤ}
    (hu : u < -(M : ℤ)) (v : ℤ) : tangentFamilySector ℂ T.diagram u v = ⊥ := by
  refine eq_bot_iff.mpr fun φ hφ ↦ (Submodule.mem_bot ℂ).mpr (coords_injective T ?_)
  rw [map_zero]
  funext ω
  refine (mem_sector_iff T u v φ).mp hφ ω fun h ↦ ?_
  have := (abs_le.mp ((abs_xdeg_le ω).trans (Nat.cast_le.mpr (hM ω.1)))).1
  have h1 : xdeg T ω = u := congrArg Prod.fst h
  omega

include hOne in
/-- The part of degree `l` in `y` of the tangent space is the sum of the lower hook sectors. -/
theorem finrank_ydeg_eq_sum {M : ℕ} (hM : ∀ r, (T.diagram r).rowLen 0 ≤ M) (l : ℕ) :
    finrank ℂ (coordSpace T ⊓ blockSpace (ydeg T) l : Submodule ℂ (Coord T → ℂ)) =
      ∑ a ∈ range M, lowerHookSectorRank ℂ T.diagram (graphTangentSpace T) a l := by
  set W := (coordSpace T ⊓ blockSpace (ydeg T) l : Submodule ℂ (Coord T → ℂ))
  have hproj (u : ℤ) {w : Coord T → ℂ} (hw : w ∈ blockSpace (ydeg T) l) :
      blockProj (xdeg T) u w = blockProj (bideg T) (u, (l : ℤ)) w := by
    funext ω
    simp only [blockProj_apply]
    by_cases h : ydeg T ω = l
    · have : bideg T ω = (u, (l : ℤ)) ↔ xdeg T ω = u := by
        rw [Prod.ext_iff]
        exact and_iff_left h
      simp only [this]
    · rw [hw ω h]
      simp
  have hW (u : ℤ) (w) (hw : w ∈ W) : blockProj (xdeg T) u w ∈ W := by
    rw [hproj u hw.2]
    refine ⟨blockProj_mem_coordSpace hOne _ hw.1, fun ω hω ↦ ?_⟩
    rw [blockProj_apply]
    split_ifs
    · exact hw.2 ω hω
    · rfl
  have hblock (u : ℤ) : (W ⊓ blockSpace (xdeg T) u : Submodule ℂ (Coord T → ℂ)) =
      coordSpace T ⊓ blockSpace (bideg T) (u, (l : ℤ)) := by
    ext e
    simp only [Submodule.mem_inf, W, mem_blockSpace]
    constructor
    · rintro ⟨⟨he, hy⟩, hx⟩
      refine ⟨he, fun ω hω ↦ ?_⟩
      by_cases h : ydeg T ω = l
      · exact hx ω fun h' ↦ hω (Prod.ext h' h)
      · exact hy ω h
    · rintro ⟨he, h⟩
      exact ⟨⟨he, fun ω hω ↦ h ω fun h' ↦ hω (congrArg Prod.snd h')⟩,
        fun ω hω ↦ h ω fun h' ↦ hω (congrArg Prod.fst h')⟩
  have hrank (u : ℤ) : finrank ℂ (W ⊓ blockSpace (xdeg T) u : Submodule ℂ (Coord T → ℂ)) =
      finrank ℂ (graphTangentSpace T ⊓ tangentFamilySector ℂ T.diagram u l :
        Submodule ℂ (DiagramTangentFamily ℂ T.diagram)) := by
    have h : (blockSpace (bideg T) (u, (l : ℤ))).comap (coords T) =
        tangentFamilySector ℂ T.diagram u l :=
      Submodule.ext fun φ ↦ (mem_sector_iff T u l φ).symm
    rw [hblock, finrank_coordSpace_inf, h]
  set F := (range M).image (fun a : ℕ ↦ -((a + 1 : ℕ) : ℤ)) ∪ Icc 0 (M : ℤ)
  rw [finrank_eq_sum_blocks (xdeg T) hW F fun ω ↦ ?_]
  · rw [Finset.sum_union, Finset.sum_image, Finset.sum_eq_zero (s := Icc 0 (M : ℤ)), add_zero]
    · exact Finset.sum_congr rfl fun a _ ↦ hrank _
    · intro u hu
      rw [hrank, tangentFamilySector_eq_bot (mem_Icc.mp hu).1 (Nat.cast_nonneg l), inf_bot_eq,
        finrank_bot]
    · intro a _ b _ h
      simp only [neg_inj, Nat.cast_inj] at h
      omega
    · refine Finset.disjoint_left.mpr fun u hu hu' ↦ ?_
      obtain ⟨a, -, rfl⟩ := mem_image.mp hu
      have := (mem_Icc.mp hu').1
      omega
  · have := abs_le.mp ((abs_xdeg_le ω).trans (Nat.cast_le.mpr (hM ω.1)))
    rcases lt_or_ge (xdeg T ω) 0 with h | h
    · refine mem_union_left _ (mem_image.mpr ⟨(-xdeg T ω - 1).toNat, mem_range.mpr ?_, ?_⟩)
      · omega
      · push_cast
        omega
    · exact mem_union_right _ (mem_Icc.mpr ⟨h, this.2⟩)

/-- Counting the rows of length at least `a + 1` for all `a` gives the sum of the lengths. -/
theorem sum_card_le {ι : Type*} [Fintype ι] (L : ι → ℕ) {M : ℕ} (hL : ∀ p, L p ≤ M) :
    ∑ a ∈ range M, (univ.filter fun p ↦ a + 1 ≤ L p).card = ∑ p, L p := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.card_filter, show (range M).filter (fun a ↦ a + 1 ≤ L p) = range (L p) by
    ext a
    simp only [mem_filter, mem_range]
    have := hL p
    omega, card_range]

end Sums

end Grading

end QtSelection.ContentRule
