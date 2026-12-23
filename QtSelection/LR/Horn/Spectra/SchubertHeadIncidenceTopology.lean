import QtSelection.LR.Horn.Spectra.SchubertHeadFlagCount
import QtSelection.LR.Horn.Spectra.SchubertNormalizedTopologicalFrame

/-!
# Topology of the total head flag incidence

Intersecting a plane with a moving kernel is upper semicontinuous in the
Grassmannian topology. Consequently weak incidence is closed, and exact
positions form an open part of it at the terminal coordinate position.
-/

noncomputable section

open Set Topology
open scoped Matrix

namespace QtSelection.LR.Horn

section MovingKernel

variable {E F X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace X]

private theorem isOpen_finrank_range_ge_of_continuous_apply
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (P : X → V →ₗ[ℂ] F) (hP : ∀ v, Continuous (fun x ↦ P x v)) (k : ℕ) :
    IsOpen {x | k ≤ Module.finrank ℂ (P x).range} := by
  have hRank (x : X) : k ≤ Module.finrank ℂ (P x).range ↔ (k : Cardinal) ≤ (P x).rank := by
    rw [LinearMap.rank, ← Module.finrank_eq_rank]
    exact Nat.cast_le.symm
  simp only [hRank, LinearMap.le_rank_iff_exists_linearIndependent_finset, ofPred_exists, ← exists_prop]
  refine isOpen_biUnion fun t _ ↦ ?_
  exact isOpen_setOfPred_linearIndependent.preimage (continuous_pi fun v : t ↦ hP v)

private theorem finrank_range_comp_projector_add_finrank_inf_ker
    {r : ℕ} (W : GrassmannianSpace E r) (P : E →ₗ[ℂ] F) :
    Module.finrank ℂ (P.comp W.projector.toLinearMap).range +
      Module.finrank ℂ ↥(W.val ⊓ P.ker) = r := by
  have h := LinearMap.finrank_range_add_finrank_ker (P.domRestrict W.val)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, W.property] at h
  rw [LinearMap.range_comp, GrassmannianSpace.projector, Submodule.range_starProjection,
    ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  exact h

/-- Upper bounds on dimensions of intersections with a continuously
moving kernel are open in the product with the Grassmannian. -/
theorem isOpen_finrank_inf_moving_ker_le {r : ℕ} (P : X → E →ₗ[ℂ] F)
    (hP : Continuous (fun z : X × E ↦ P z.1 z.2)) (k : ℕ) :
    IsOpen {z : GrassmannianSpace E r × X | Module.finrank ℂ ↥(z.1.val ⊓ (P z.2).ker) ≤ k} := by
  let A (z : GrassmannianSpace E r × X) := (P z.2).comp z.1.projector.toLinearMap
  have hA (v : E) : Continuous (fun z ↦ A z v) :=
    hP.comp (continuous_snd.prodMk
      ((GrassmannianSpace.continuous_projector.comp continuous_fst).clm_apply continuous_const))
  have hEq : {z : GrassmannianSpace E r × X | Module.finrank ℂ ↥(z.1.val ⊓ (P z.2).ker) ≤ k} =
      {z | r-k ≤ Module.finrank ℂ (A z).range} := by
    ext z
    change Module.finrank ℂ ↥(z.1.val ⊓ (P z.2).ker) ≤ k ↔ r-k ≤ Module.finrank ℂ (A z).range
    have h := finrank_range_comp_projector_add_finrank_inf_ker z.1 (P z.2)
    change Module.finrank ℂ (A z).range + Module.finrank ℂ ↥(z.1.val ⊓ (P z.2).ker) = r at h
    omega
  rw [hEq]
  exact isOpen_finrank_range_ge_of_continuous_apply A hA (r-k)

/-- Lower bounds on dimensions of intersections with a continuously
moving kernel are closed in the product with the Grassmannian. -/
theorem isClosed_le_finrank_inf_moving_ker {r : ℕ} (P : X → E →ₗ[ℂ] F)
    (hP : Continuous (fun z : X × E ↦ P z.1 z.2)) (k : ℕ) :
    IsClosed {z : GrassmannianSpace E r × X | k ≤ Module.finrank ℂ ↥(z.1.val ⊓ (P z.2).ker)} := by
  cases k with
  | zero => simpa only [Nat.zero_le, ofPred_true] using isClosed_univ
  | succ k =>
    rw [← isOpen_compl_iff]
    have he : {z : GrassmannianSpace E r × X |
        k + 1 ≤ Module.finrank ℂ ↥(z.1.val ⊓ (P z.2).ker)}ᶜ =
        {z : GrassmannianSpace E r × X | Module.finrank ℂ ↥(z.1.val ⊓ (P z.2).ker) ≤ k} := by
      ext z
      simp only [mem_compl_iff, mem_ofPred_eq, not_le, Nat.lt_succ_iff]
    rw [he]
    exact isOpen_finrank_inf_moving_ker_le P hP k

end MovingKernel

section HeadFlags

variable {n r : ℕ} {ρ X : Type*} [TopologicalSpace X]

private abbrev Vectors (n : ℕ) := Fin n → ℂ
private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev Planes (n r : ℕ) := GrassmannianSpace (EuclideanSpace ℂ (Fin n)) r
private abbrev Parameters (ρ : Type*) (n : ℕ) := ρ × Fin n × Fin n → ℂ

private abbrev euclideanCoordinates (n : ℕ) : EuclideanSpace ℂ (Fin n) ≃ₗ[ℂ] Vectors n :=
  WithLp.linearEquiv 2 ℂ _

private def omittedCoordinates (S : Finset (Fin n)) (M : Square n) :
    EuclideanSpace ℂ (Fin n) →ₗ[ℂ] ({i : Fin n // i ∉ S} → ℂ) :=
  LinearMap.pi fun i ↦
    (LinearMap.proj i.val).comp (M.mulVecLin.comp (euclideanCoordinates n).toLinearMap)

private theorem continuous_omittedCoordinates (S : Finset (Fin n)) (M : X → Square n)
    (hM : Continuous M) :
    Continuous (fun z : X × EuclideanSpace ℂ (Fin n) ↦ omittedCoordinates S (M z.1) z.2) := by
  apply continuous_pi
  intro i
  change Continuous (fun z : X × EuclideanSpace ℂ (Fin n) ↦
    (M z.1 *ᵥ euclideanCoordinates n z.2) i.val)
  simp only [Matrix.mulVec, dotProduct]
  apply continuous_finsetSum
  intro j _
  have he : Continuous (euclideanCoordinates n) :=
    (euclideanCoordinates n).toLinearMap.continuous_of_finiteDimensional
  exact (((continuous_apply j).comp ((continuous_apply i.val).comp hM)).comp continuous_fst).mul
    (((continuous_apply j).comp he).comp continuous_snd)

private theorem ker_omittedCoordinates (S : Finset (Fin n)) (M : Square n) :
    (omittedCoordinates S M).ker =
      ((flagCoordinateSubspace S).comap M.mulVecLin).comap (euclideanCoordinates n).toLinearMap := by
  ext v
  simp only [LinearMap.mem_ker, Submodule.mem_comap, mem_flagCoordinateSubspace]
  exact ⟨fun h i hi ↦ congrFun h ⟨i, hi⟩, fun h ↦ funext fun i ↦ h i.val i.property⟩

private theorem finrank_inf_coordinatePlane (W : Planes n r) (U : Submodule ℂ (Vectors n)) :
    Module.finrank ℂ ↥(W.val ⊓ U.comap (euclideanCoordinates n).toLinearMap) =
      Module.finrank ℂ ↥(grassmannianCoordinatePlane W ⊓ U) := by
  let e := euclideanCoordinates n
  rw [← e.finrank_map_eq, Submodule.map_inf _ e.injective,
    Submodule.map_comap_eq_of_surjective e.surjective]
  rfl

/-- Upper dimension bounds for a moving coordinate flag are open. -/
theorem isOpen_finrank_inf_coordinateFlag_comap_le (S : Finset (Fin n)) (M : X → Square n)
    (hM : Continuous M) (k r : ℕ) :
    IsOpen {z : Planes n r × X | Module.finrank ℂ
      ↥(grassmannianCoordinatePlane z.1 ⊓ (flagCoordinateSubspace S).comap (M z.2).mulVecLin) ≤ k} := by
  have he : {z : Planes n r × X | Module.finrank ℂ
      ↥(z.1.val ⊓ (omittedCoordinates S (M z.2)).ker) ≤ k} =
      {z | Module.finrank ℂ ↥(grassmannianCoordinatePlane z.1 ⊓ (flagCoordinateSubspace S).comap (M z.2).mulVecLin) ≤ k} := by
    ext z
    simp only [mem_ofPred_eq]
    rw [ker_omittedCoordinates S (M z.2), finrank_inf_coordinatePlane z.1]
  exact he ▸ isOpen_finrank_inf_moving_ker_le (fun x ↦ omittedCoordinates S (M x))
    (continuous_omittedCoordinates S M hM) k

/-- Lower dimension bounds for a moving coordinate flag are closed,
including at singular frame matrices. -/
theorem isClosed_le_finrank_inf_coordinateFlag_comap (S : Finset (Fin n)) (M : X → Square n)
    (hM : Continuous M) (k r : ℕ) :
    IsClosed {z : Planes n r × X | k ≤ Module.finrank ℂ
      ↥(grassmannianCoordinatePlane z.1 ⊓ (flagCoordinateSubspace S).comap (M z.2).mulVecLin)} := by
  have he : {z : Planes n r × X | k ≤ Module.finrank ℂ
      ↥(z.1.val ⊓ (omittedCoordinates S (M z.2)).ker)} =
      {z | k ≤ Module.finrank ℂ ↥(grassmannianCoordinatePlane z.1 ⊓ (flagCoordinateSubspace S).comap (M z.2).mulVecLin)} := by
    ext z
    simp only [mem_ofPred_eq]
    rw [ker_omittedCoordinates S (M z.2), finrank_inf_coordinatePlane z.1]
  exact he ▸ isClosed_le_finrank_inf_moving_ker (fun x ↦ omittedCoordinates S (M x))
    (continuous_omittedCoordinates S M hM) k

/-- The relation of a rank-`r` plane satisfying the weak head flag
inequalities at the specified matrix frames. -/
def headFlagIncidenceSet (K : ρ → Finset (Fin n)) (r : ℕ) :
    Set (Planes n r × Parameters ρ n) :=
  {z | ∀ j a, a ≤ n → (K j ∩ spectralPrefix n a).card ≤ Module.finrank ℂ
    ↥(grassmannianCoordinatePlane z.1 ⊓ (coordinateHead n a).comap (parameterFrameMatrix z.2 j).mulVecLin)}

/-- The total incidence relation is closed over all matrix frames. -/
theorem isClosed_headFlagIncidenceSet (K : ρ → Finset (Fin n)) (r : ℕ) :
    IsClosed (headFlagIncidenceSet K r) := by
  have he : headFlagIncidenceSet K r =
      ⋂ j : ρ, ⋂ a : Fin (n+1),
        {z : Planes n r × Parameters ρ n | (K j ∩ spectralPrefix n a.val).card ≤
          Module.finrank ℂ ↥(grassmannianCoordinatePlane z.1 ⊓
            (coordinateHead n a.val).comap (parameterFrameMatrix z.2 j).mulVecLin)} := by
    ext z
    simp only [headFlagIncidenceSet, mem_ofPred_eq, mem_iInter]
    exact ⟨fun h j a ↦ h j a.val (Nat.le_of_lt_succ a.isLt),
      fun h j a ha ↦ h j ⟨a, Nat.lt_succ_of_le ha⟩⟩
  rw [he]
  exact isClosed_iInter fun j ↦ isClosed_iInter fun a ↦
    isClosed_le_finrank_inf_coordinateFlag_comap (spectralPrefix n a.val) (fun x ↦ parameterFrameMatrix x j)
      (continuous_matrix fun i l ↦ continuous_apply (j,i,l)) _ r

/-- The Grassmannian fibre is the coordinate incidence fibre, via the
linear equivalence between Euclidean space and its coordinate functions. -/
def headFlagIncidenceFiberEquiv (K : ρ → Finset (Fin n)) (r : ℕ) (x : Parameters ρ n) :
    {W : Planes n r // (W,x) ∈ headFlagIncidenceSet K r} ≃ HeadFlagIncidenceFiber K r x := by
  let e := euclideanCoordinates n
  let f (W : {W : Planes n r // (W,x) ∈ headFlagIncidenceSet K r}) : HeadFlagIncidenceFiber K r x :=
    ⟨grassmannianCoordinatePlane W.val, (e.finrank_map_eq W.val.val).trans W.val.property, W.property⟩
  apply Equiv.ofBijective f
  constructor
  · intro W Z h
    have he : grassmannianCoordinatePlane W.val = grassmannianCoordinatePlane Z.val := congrArg Subtype.val h
    apply Subtype.ext
    apply Subtype.ext
    exact (Submodule.map_injective_of_injective e.injective) he
  · intro W
    let U := W.val.comap e.toLinearMap
    have hU : U.map e.toLinearMap = W.val := Submodule.map_comap_eq_of_surjective e.surjective _
    have hr : Module.finrank ℂ U = r := by
      rw [← e.finrank_map_eq U, hU]
      exact W.property.1
    let V : Planes n r := ⟨U, hr⟩
    have hV : (V,x) ∈ headFlagIncidenceSet K r := by
      change ∀ j a, a ≤ n → (K j ∩ spectralPrefix n a).card ≤
        Module.finrank ℂ ↥(U.map e.toLinearMap ⊓ (coordinateHead n a).comap (parameterFrameMatrix x j).mulVecLin)
      rw [hU]
      exact W.property.2
    exact ⟨⟨V, hV⟩, Subtype.ext hU⟩

private theorem coordinatePosition_eq_terminal_iff (W : Planes n r) (hr : r ≤ n) :
    flagPosition (grassmannianCoordinatePlane W) (coordinateHead n) = (spectralPrefix n (n-r))ᶜ ↔
      Module.finrank ℂ ↥(grassmannianCoordinatePlane W ⊓ coordinateHead n (n-r)) ≤ 0 := by
  let I := flagPosition (n := n) (grassmannianCoordinatePlane W) (coordinateHead n)
  let Q := spectralPrefix n (n-r)
  have hQ : Q.card = n-r := card_spectralPrefix (Nat.sub_le _ _)
  have hS : Qᶜ.card = r := by
    rw [Finset.card_compl, Fintype.card_fin, hQ]
    omega
  have hI : I.card = r := by
    rw [card_flagPosition _ _ (Module.finrank_fin_fun ℂ) (monotone_coordinateHead n) finrank_coordinateHead]
    exact ((euclideanCoordinates n).finrank_map_eq W.val).trans W.property
  rw [finrank_inf_eq_card_flagPosition_prefix _ _ (monotone_coordinateHead n)
    finrank_coordinateHead _ (Nat.sub_le n r)]
  change I = Qᶜ ↔ (I ∩ Q).card ≤ 0
  constructor
  · intro h
    rw [h]
    have he : Qᶜ ∩ Q = ∅ := by ext i; simp
    simp [he]
  · intro h
    have hEmpty : I ∩ Q = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    apply Finset.eq_of_subset_of_card_le _ (hS.trans hI.symm).le
    intro a ha
    apply Finset.mem_compl.mpr
    intro haQ
    have hm : a ∈ I ∩ Q := Finset.mem_inter.mpr ⟨ha, haQ⟩
    rw [hEmpty] at hm
    exact Finset.notMem_empty _ hm

/-- The terminal head flag position is the open Grassmannian cell. -/
theorem isOpen_terminalCoordinatePosition (n r : ℕ) (hr : r ≤ n) :
    IsOpen {W : Planes n r |
      flagPosition (grassmannianCoordinatePlane W) (coordinateHead n) = (spectralPrefix n (n-r))ᶜ} := by
  let M : Unit → Square n := fun _ ↦ 1
  have h := (isOpen_finrank_inf_coordinateFlag_comap_le (spectralPrefix n (n-r)) M continuous_const 0 r).preimage
    (continuous_id.prodMk (continuous_const (y := ())))
  convert h using 1
  ext W
  rw [mem_ofPred_eq, coordinatePosition_eq_terminal_iff W hr]
  change Module.finrank ℂ ↥(grassmannianCoordinatePlane W ⊓ coordinateHead n (n-r)) ≤ 0 ↔
    Module.finrank ℂ ↥(grassmannianCoordinatePlane W ⊓
      (coordinateHead n (n-r)).comap (1 : Square n).mulVecLin) ≤ 0
  rw [Matrix.mulVecLin_one, Submodule.comap_id]

/-- Among rank-`r` index sets, only the terminal coordinate position
has degree equal to the area of the (r) by (n-r) rectangle. -/
theorem eq_terminalCoordinatePosition_of_card_pi_eq (S : Finset (Fin n)) (hS : S.card = r)
    (hDegree : (pi S).card = r*(n-r)) : S = (spectralPrefix n (n-r))ᶜ := by
  have hSC : Sᶜ.card = n-r := by rw [Finset.card_compl, Fintype.card_fin, hS]
  have h := card_pi_add_compl S
  rw [hDegree, hS, hSC] at h
  have hZero : (pi Sᶜ).card = 0 := by omega
  have hBot : pi Sᶜ = ⊥ := by
    apply YoungDiagram.ext
    exact Finset.card_eq_zero.mp hZero
  have hC : Sᶜ = spectralPrefix n (n-r) := eq_of_pi_eq_of_card_eq
    (hBot.trans (pi_spectralPrefix (Nat.sub_le n r)).symm)
    (hSC.trans (card_spectralPrefix (Nat.sub_le n r)).symm)
  rw [← hC, compl_compl]

private theorem finrank_head_comap_eq_card_position (W : Planes n r) (M : Square n)
    (hM : M.det ≠ 0) (a : ℕ) (ha : a ≤ n) :
    Module.finrank ℂ ↥(grassmannianCoordinatePlane W ⊓ (coordinateHead n a).comap M.mulVecLin) =
      (flagPosition ((grassmannianCoordinatePlane W).map M.mulVecLin) (coordinateHead n) ∩
        spectralPrefix n a).card := by
  rw [finrank_inf_comap_frame_of_det M hM,
    finrank_inf_eq_card_flagPosition_prefix _ _ (monotone_coordinateHead n) finrank_coordinateHead a ha]

theorem eq_of_all_prefix_cards_eq {I J : Finset (Fin n)}
    (h : ∀ a ≤ n, (I ∩ spectralPrefix n a).card = (J ∩ spectralPrefix n a).card) : I = J := by
  have hTop : spectralPrefix n n = Finset.univ := by ext i; simp [i.isLt]
  have hCard := h n le_rfl
  rw [hTop, Finset.inter_univ, Finset.inter_univ] at hCard
  exact eq_of_pi_eq_of_card_eq (le_antisymm
    (pi_le_of_prefix_card_le hCard (fun a ha ↦ (h a ha).ge))
    (pi_le_of_prefix_card_le hCard.symm (fun a ha ↦ (h a ha).le))) hCard

/-- The exact positions in the weak incidence at invertible frames,
with fixed position for its plane in the reference coordinate flag. -/
def exactHeadFlagIncidenceSet (S : Finset (Fin n)) (K : ρ → Finset (Fin n)) (r : ℕ) :
    Set (headFlagIncidenceSet K r) :=
  {z | flagPosition (grassmannianCoordinatePlane z.val.1) (coordinateHead n) = S ∧
    (∀ j, (parameterFrameMatrix z.val.2 j).det ≠ 0) ∧ ∀ j,
      flagPosition ((grassmannianCoordinatePlane z.val.1).map (parameterFrameMatrix z.val.2 j).mulVecLin)
        (coordinateHead n) = K j}

/-- When the reference position is the terminal one, all exact positions
are an open subset of the total weak incidence. -/
theorem isOpen_exactHeadFlagIncidenceSet [Finite ρ] (S : Finset (Fin n)) (K : ρ → Finset (Fin n))
    (hr : r ≤ n) (hS : S = (spectralPrefix n (n-r))ᶜ) :
    IsOpen (exactHeadFlagIncidenceSet S K r) := by
  let A : Set (Planes n r) := {W | flagPosition (grassmannianCoordinatePlane W) (coordinateHead n) = S}
  let D : Set (Parameters ρ n) := ⋂ j : ρ, {x | (parameterFrameMatrix x j).det ≠ 0}
  let B : Set (Planes n r × Parameters ρ n) := ⋂ j : ρ, ⋂ a : Fin (n+1),
    {z | Module.finrank ℂ ↥(grassmannianCoordinatePlane z.1 ⊓
      (coordinateHead n a.val).comap (parameterFrameMatrix z.2 j).mulVecLin) ≤
      (K j ∩ spectralPrefix n a.val).card}
  have hA : IsOpen A := by simpa only [A, hS] using isOpen_terminalCoordinatePosition n r hr
  have hD : IsOpen D := isOpen_iInter_of_finite fun j ↦ isOpen_ne.preimage
    (continuous_matrix (fun i l ↦ continuous_apply (j,i,l))).matrix_det
  have hB : IsOpen B := isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun a ↦
    isOpen_finrank_inf_coordinateFlag_comap_le (spectralPrefix n a.val) (fun x ↦ parameterFrameMatrix x j)
      (continuous_matrix fun i l ↦ continuous_apply (j,i,l)) _ r
  have he : exactHeadFlagIncidenceSet S K r = Subtype.val ⁻¹' ((A ×ˢ D) ∩ B) := by
    ext z
    simp only [exactHeadFlagIncidenceSet, mem_ofPred_eq, mem_preimage, mem_inter_iff, mem_prod,
      A, D, B, mem_iInter]
    constructor
    · rintro ⟨hPos, hDet, hExact⟩
      refine ⟨⟨hPos, hDet⟩, fun j a ↦ ?_⟩
      rw [finrank_head_comap_eq_card_position _ _ (hDet j) _ (Nat.le_of_lt_succ a.isLt), hExact j]
    · rintro ⟨⟨hPos, hDet⟩, hUpper⟩
      refine ⟨hPos, hDet, fun j ↦ eq_of_all_prefix_cards_eq fun a ha ↦ ?_⟩
      rw [← finrank_head_comap_eq_card_position _ _ (hDet j) a ha]
      exact le_antisymm (hUpper j ⟨a, Nat.lt_succ_of_le ha⟩) (z.property j a ha)
  rw [he]
  exact ((hA.prod hD).inter hB).preimage continuous_subtype_val

end HeadFlags

end QtSelection.LR.Horn
