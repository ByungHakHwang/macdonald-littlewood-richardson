import QtSelection.Geometry.Character.PairedSectors
import QtSelection.Geometry.MonomialTangent.TracePairingFamilyWeights
import QtSelection.Geometry.Replication.Exponents
import QtSelection.Geometry.Replication.TorusProjection

/-!
# Conormal multiplicities of a graded monomial graph tangent

The signed trace form pairs the two complementary bidegrees of each hook.
A self-orthogonal tangent subspace stable under degree projection restricts to
a split self-orthogonal subspace on every such pair of sectors.
-/

noncomputable section

namespace QtSelection.Geometry.Replication

open MonomialTangent

variable (K : Type*) [Field K] (D : Role → YoungDiagram)

local notation "T" => DiagramTangentFamily K D
local notation "B" => familyTraceForm K D (roleTraceSign K)

/-- The inherited additive group on a simultaneous tangent sector. -/
instance tangentFamilySector_addCommGroup (u v : ℤ) :
    AddCommGroup (tangentFamilySector K D u v) :=
  @Submodule.addCommGroup K T _ _ _ (tangentFamilySector K D u v)

private theorem tangentFamilyDegreeProject_add (d : ℤ × ℤ) (x y : T) :
    tangentFamilyDegreeProject K D d (x + y) =
      tangentFamilyDegreeProject K D d x + tangentFamilyDegreeProject K D d y :=
  map_add (tangentFamilyDegreeProjectLinear K D d) x y

variable (a l : ℕ)

local notation "dL" => lowerWeight a l
local notation "dU" => upperWeight a l
local notation "L" => tangentFamilySector K D (Prod.fst (lowerWeight a l)) (Prod.snd (lowerWeight a l))
local notation "U" => tangentFamilySector K D (Prod.fst (upperWeight a l)) (Prod.snd (upperWeight a l))

private theorem lower_add_upper_weight : dL + dU = (-1, -1) := by
  simp only [lowerWeight, upperWeight, Nat.cast_add, Nat.cast_one, Prod.mk_add_mk]
  congr 1 <;> omega

private theorem lower_weight_ne_upper : dL ≠ dU := by
  intro h
  have h₁ := congrArg Prod.fst h
  simp only [lowerWeight, upperWeight] at h₁
  omega

private theorem upper_weight_sum_ne : dU + dU ≠ (-1, -1) := by
  intro h
  have h₁ := congrArg Prod.fst h
  simp only [upperWeight, Prod.mk_add_mk] at h₁
  omega

private theorem coprod_subtype_inl {A : Type*} [AddCommMonoid A] [Module K A]
    (S Rgt : Submodule K A) (x : S) :
    S.subtype.coprod Rgt.subtype (x, 0) = S.subtype x := by
  simp only [LinearMap.coprod_apply, map_zero, add_zero]

private theorem coprod_subtype_inr {A : Type*} [AddCommMonoid A] [Module K A]
    (S Rgt : Submodule K A) (y : Rgt) :
    S.subtype.coprod Rgt.subtype (0, y) = Rgt.subtype y := by
  simp only [LinearMap.coprod_apply, map_zero, zero_add]

private theorem comp_coprod_subtype_right {A : Type*} [AddCommMonoid A] [Module K A]
    (form : LinearMap.BilinForm K A) (S Rgt : Submodule K A) (y y' : Rgt) :
    let j := S.subtype.coprod Rgt.subtype
    form.comp j j (0, y) (0, y') = form (Rgt.subtype y) (Rgt.subtype y') := by
  simp only [LinearMap.BilinForm.comp_apply, coprod_subtype_inr]

private theorem comp_coprod_subtype_left_right {A : Type*} [AddCommMonoid A] [Module K A]
    (form : LinearMap.BilinForm K A) (S Rgt : Submodule K A) (x : S) (y : Rgt) :
    let j := S.subtype.coprod Rgt.subtype
    form.comp j j (x, 0) (0, y) = form (S.subtype x) (Rgt.subtype y) := by
  simp only [LinearMap.BilinForm.comp_apply, coprod_subtype_inl, coprod_subtype_inr]

private theorem coprod_subtype_mem_left {A : Type*} [AddCommMonoid A] [Module K A]
    (S Rgt V : Submodule K A) (x : S) (hx : S.subtype x ∈ V) :
    ∃ w ∈ V.comap (S.subtype.coprod Rgt.subtype),
      S.subtype.coprod Rgt.subtype w = S.subtype x := by
  exact ⟨(x, 0), Submodule.mem_comap.mpr
    ((coprod_subtype_inl K S Rgt x).symm ▸ hx), coprod_subtype_inl K S Rgt x⟩

private theorem coprod_subtype_mem_right {A : Type*} [AddCommMonoid A] [Module K A]
    (S Rgt V : Submodule K A) (y : Rgt) (hy : Rgt.subtype y ∈ V) :
    ∃ w ∈ V.comap (S.subtype.coprod Rgt.subtype),
      S.subtype.coprod Rgt.subtype w = Rgt.subtype y := by
  exact ⟨(0, y), Submodule.mem_comap.mpr
    ((coprod_subtype_inr K S Rgt y).symm ▸ hy), coprod_subtype_inr K S Rgt y⟩

private theorem coprod_subtype_trace_zero {A : Type*} [AddCommMonoid A] [Module K A]
    (form : LinearMap.BilinForm K A) (S Rgt : Submodule K A) (p : A) (z : S × Rgt)
    (hS : form p (S.subtype z.1) = 0) (hRgt : form p (Rgt.subtype z.2) = 0) :
    form p (S.subtype.coprod Rgt.subtype z) = 0 := by
  rw [LinearMap.coprod_apply, map_add, hS, hRgt, add_zero]

private def hookPairInclusion : (L × U) →ₗ[K] T :=
  (L : Submodule K T).subtype.coprod (U : Submodule K T).subtype

local notation "inc" => hookPairInclusion K D a l

private def hookPairTrace (form : LinearMap.BilinForm K T) : LinearMap.BilinForm K (L × U) :=
  form.comp inc inc

/-- The graph directions in a single hook bidegree, considered as a
subspace of that ambient sector. -/
def tangentFamilySectorRestriction (V : Submodule K T) (d : ℤ × ℤ) :
    Submodule K (tangentFamilySector K D d.1 d.2) :=
  V.comap (tangentFamilySector K D d.1 d.2).subtype

private theorem finrank_tangentFamilySectorRestriction (V : Submodule K T) (d : ℤ × ℤ) :
    Module.finrank K (tangentFamilySectorRestriction K D V d) =
      Module.finrank K ↥(V ⊓ tangentFamilySector K D d.1 d.2) := by
  let S := tangentFamilySector K D d.1 d.2
  change Module.finrank K ↥(V.comap S.subtype) = Module.finrank K ↥(V ⊓ S)
  rw [inf_comm V S, ← Submodule.map_comap_subtype]
  exact (Submodule.equivMapOfInjective S.subtype S.subtype_injective (V.comap S.subtype)).finrank_eq

private theorem selfOrthogonal_comap_of_projections
    {A P J : Type*} [AddCommMonoid A] [Module K A] [AddCommMonoid P] [Module K P] [Fintype J]
    (form : LinearMap.BilinForm K A) (j : P →ₗ[K] A) (S : Submodule K A)
    (project : J → A → A) (hSum : ∀ x, ∑ i, project i x = x)
    (hTest : ∀ i x, x ∈ S → (∃ w ∈ S.comap j, j w = project i x) ∨
      (∀ z, form (project i x) (j z) = 0)) (hS : S = form.orthogonal S) :
    S.comap j = (form.comp j j).orthogonal (S.comap j) := by
  apply le_antisymm
  · intro z hz
    exact (form.comp j j).mem_orthogonal_iff.mpr fun w hw ↦
      form.mem_orthogonal_iff.mp (hS.le hz) (j w) hw
  · intro z hz
    show j z ∈ S
    apply hS.ge
    apply form.mem_orthogonal_iff.mpr
    intro x hx
    rw [← hSum x, LinearMap.map_sum₂]
    apply Finset.sum_eq_zero
    intro i _
    rcases hTest i x hx with ⟨w, hwS, hw⟩ | hzero
    · rw [← hw]
      exact (form.comp j j).mem_orthogonal_iff.mp hz w hwS
    · exact hzero z

private def PairsComplementaryDegrees (form : LinearMap.BilinForm K T) : Prop :=
  ∀ (d e : ℤ × ℤ) (x y : T), x ∈ tangentFamilySector K D d.1 d.2 →
    y ∈ tangentFamilySector K D e.1 e.2 → d + e ≠ (-1, -1) → form x y = 0

private theorem signedForm_pairsComplementaryDegrees : PairsComplementaryDegrees K D B :=
  fun d e x y hx hy h ↦ familyTraceForm_eq_zero_of_weight K D (roleTraceSign K)
    (d := d) (e := e) (x := x) (y := y) hx hy h

private theorem hookPair_trace_off (form : LinearMap.BilinForm K T)
    (hWeight : PairsComplementaryDegrees K D form) {d : ℤ × ℤ} {p : T}
    (hp : p ∈ tangentFamilySector K D d.1 d.2) (hL : d ≠ dL) (hU : d ≠ dU) (z : L × U) :
    form p (inc z) = 0 := by
  have hPair := lower_add_upper_weight a l
  have hPair' : dU + dL = (-1, -1) := (add_comm _ _).trans hPair
  exact coprod_subtype_trace_zero K form L U p z
    (hWeight d dL p z.1.val hp z.1.prop (fun h ↦ hU (add_right_cancel (h.trans hPair'.symm))))
    (hWeight d dU p z.2.val hp z.2.prop (fun h ↦ hL (add_right_cancel (h.trans hPair.symm))))

private theorem hookPair_projection_test (form : LinearMap.BilinForm K T)
    (hWeight : PairsComplementaryDegrees K D form) (V : Submodule K (DiagramTangentFamily K D))
    (hProject : ∀ d x, x ∈ V → tangentFamilyDegreeProject K D d x ∈ V)
    (d : ℤ × ℤ) (x : T) (hx : x ∈ V) :
    (∃ w ∈ V.comap inc, inc w = tangentFamilyDegreeProject K D d x) ∨
      (∀ z, form (tangentFamilyDegreeProject K D d x) (inc z) = 0) := by
  by_cases hL : d = dL
  · subst d
    let xL : L := ⟨tangentFamilyDegreeProject K D dL x,
      tangentFamilyDegreeProject_mem_sector K D dL x⟩
    exact Or.inl (coprod_subtype_mem_left K L U V xL (hProject dL x hx))
  by_cases hU : d = dU
  · subst d
    let xU : U := ⟨tangentFamilyDegreeProject K D dU x,
      tangentFamilyDegreeProject_mem_sector K D dU x⟩
    exact Or.inl (coprod_subtype_mem_right K L U V xU (hProject dU x hx))
  exact Or.inr (hookPair_trace_off K D a l form hWeight (d := d)
    (p := tangentFamilyDegreeProject K D d x) (tangentFamilyDegreeProject_mem_sector K D d x) hL hU)

private theorem hookPairTrace_orthogonal (form : LinearMap.BilinForm K T)
    (hWeight : PairsComplementaryDegrees K D form) (V : Submodule K (DiagramTangentFamily K D))
    (hLag : V = form.orthogonal V)
    (hProject : ∀ d x, x ∈ V → tangentFamilyDegreeProject K D d x ∈ V) :
    V.comap inc = (hookPairTrace K D a l form).orthogonal (V.comap inc) :=
  selfOrthogonal_comap_of_projections K form inc V
    (fun e : tangentFamilyDegrees D ↦ tangentFamilyDegreeProject K D e.val)
    (sum_tangentFamilyDegreeProject K D)
    (fun e ↦ hookPair_projection_test K D a l form hWeight V hProject e.val) hLag

private theorem hookPair_lower_mem (V : Submodule K (DiagramTangentFamily K D))
    (hProject : ∀ d x, x ∈ V → tangentFamilyDegreeProject K D d x ∈ V)
    (w : L × U) (hw : w ∈ V.comap inc) : (w.1, 0) ∈ V.comap inc := by
  rw [Submodule.mem_comap, hookPairInclusion, LinearMap.coprod_apply] at hw
  rw [Submodule.mem_comap, hookPairInclusion, coprod_subtype_inl]
  have h := hProject dL ((w.1 : T) + (w.2 : T)) hw
  rw [tangentFamilyDegreeProject_add,
    tangentFamilyDegreeProject_of_mem_sector K D dL dL (w.1 : T) w.1.prop, ite_eq_left rfl,
    tangentFamilyDegreeProject_of_mem_sector K D dL dU (w.2 : T) w.2.prop,
    ite_eq_right (lower_weight_ne_upper a l), add_zero] at h
  exact h

private theorem hookPair_trace_upper_zero (form : LinearMap.BilinForm K T)
    (hWeight : PairsComplementaryDegrees K D form) (y y' : U) :
    hookPairTrace K D a l form (0, y) (0, y') = 0 :=
  (comp_coprod_subtype_right K form L U y y').trans
    (hWeight dU dU y.val y'.val y.prop y'.prop (upper_weight_sum_ne a l))

private theorem hookPair_trace_dual (form : LinearMap.BilinForm K T)
    (e : U ≃ₗ[K] Module.Dual K L) (hPair : ∀ y x, e y x = form x.val y.val) (y : U) (x : L) :
    e y x = hookPairTrace K D a l form (x, 0) (0, y) :=
  (hPair y x).trans (comp_coprod_subtype_left_right K form L U x y).symm

private def upperHookTraceToDual (form : LinearMap.BilinForm K T) :
    U →ₗ[K] Module.Dual K L :=
  form.flip.compl₁₂ (U : Submodule K T).subtype (L : Submodule K T).subtype

private theorem upperHookTraceToDual_injective (form : LinearMap.BilinForm K T)
    (hNondegenerate : form.Nondegenerate) (hWeight : PairsComplementaryDegrees K D form) :
    Function.Injective (upperHookTraceToDual K D a l form) := by
  rw [← LinearMap.ker_eq_bot (f := upperHookTraceToDual K D a l form), Submodule.eq_bot_iff]
  intro y hy
  apply Subtype.ext
  change y.val = 0
  apply hNondegenerate.2
  intro x
  conv_lhs => rw [← sum_tangentFamilyDegreeProject K D x]
  rw [LinearMap.map_sum₂]
  apply Finset.sum_eq_zero
  intro d _
  let p := tangentFamilyDegreeProject K D d.val x
  have hp : p ∈ tangentFamilySector K D d.val.1 d.val.2 :=
    tangentFamilyDegreeProject_mem_sector K D d.val x
  by_cases hd : d.val = dL
  · have hpL : p ∈ L := by simpa only [hd] using hp
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp hy) ⟨p, hpL⟩
  · exact hWeight d.val dU p y.val hp y.prop
      (fun h ↦ hd (add_right_cancel (h.trans (lower_add_upper_weight a l).symm)))

private def upperHookDualFromForm (form : LinearMap.BilinForm K T)
    (hNondegenerate : form.Nondegenerate) (hWeight : PairsComplementaryDegrees K D form)
    (hDim : Module.finrank K U = Module.finrank K (Module.Dual K L)) :
    U ≃ₗ[K] Module.Dual K L := by
  let _ (i : Role) := finiteDimensional_monomialTangent K (D i)
  let hAmbient : Module.Finite K T := Module.Finite.pi
  let _ : Module.Finite K L :=
    @FiniteDimensional.finiteDimensional_submodule K T _ _ _ hAmbient L
  let _ : Module.Finite K U :=
    @FiniteDimensional.finiteDimensional_submodule K T _ _ _ hAmbient U
  have hInjective := upperHookTraceToDual_injective K D a l form hNondegenerate hWeight
  exact (upperHookTraceToDual K D a l form).linearEquivOfInjective hInjective hDim

private theorem upperHookDualFromForm_apply (form : LinearMap.BilinForm K T)
    (hNondegenerate : form.Nondegenerate) (hWeight : PairsComplementaryDegrees K D form)
    (hDim : Module.finrank K U = Module.finrank K (Module.Dual K L)) (y : U) (x : L) :
    upperHookDualFromForm K D a l form hNondegenerate hWeight hDim y x = form x.val y.val :=
  rfl

private def signedHookDual : U ≃ₗ[K] Module.Dual K L :=
  upperHookDualFromForm K D a l B (familyTraceForm_nondegenerate K D _ (roleTraceSign_ne_zero K))
    (signedForm_pairsComplementaryDegrees K D)
    (familyUpperHookTraceDualEquiv K D a l _ (roleTraceSign_ne_zero K)).finrank_eq

private theorem signedHookDual_apply (y : U) (x : L) :
    signedHookDual K D a l y x = B x.val y.val :=
  upperHookDualFromForm_apply K D a l B
    (familyTraceForm_nondegenerate K D _ (roleTraceSign_ne_zero K))
    (signedForm_pairsComplementaryDegrees K D)
    (familyUpperHookTraceDualEquiv K D a l _ (roleTraceSign_ne_zero K)).finrank_eq y x

private theorem lower_hookPair_eq (V : Submodule K (DiagramTangentFamily K D)) :
    Character.lowerSector (V.comap inc) = tangentFamilySectorRestriction K D V dL := by
  simp only [Character.lowerSector, ← Submodule.comap_comp, hookPairInclusion,
    LinearMap.coprod_inl, tangentFamilySectorRestriction]

private theorem upper_hookPair_eq (V : Submodule K (DiagramTangentFamily K D)) :
    Character.upperSector (V.comap inc) = tangentFamilySectorRestriction K D V dU := by
  simp only [Character.upperSector, ← Submodule.comap_comp, hookPairInclusion,
    LinearMap.coprod_inr, tangentFamilySectorRestriction]

private theorem conormalHookSector_finranks_of_form
    (form : LinearMap.BilinForm K T) (hWeight : PairsComplementaryDegrees K D form)
    (e : U ≃ₗ[K] Module.Dual K L) (hPair : ∀ y x, e y x = form x.val y.val)
    (V : Submodule K (DiagramTangentFamily K D)) (hLag : V = form.orthogonal V)
    (hProject : ∀ d x, x ∈ V → tangentFamilyDegreeProject K D d x ∈ V) :
    Module.finrank K (Module.Dual K (L ⧸ tangentFamilySectorRestriction K D V dL)) =
      hookMultiplicity (D .left) a l + hookMultiplicity (D .right) a l +
        hookMultiplicity (D .output) a l - lowerHookSectorRank K D V a l ∧
    Module.finrank K (Module.Dual K (U ⧸ tangentFamilySectorRestriction K D V dU)) =
      lowerHookSectorRank K D V a l := by
  let _ (i : Role) := finiteDimensional_monomialTangent K (D i)
  let hAmbient : Module.Finite K T := Module.Finite.pi
  let _ : Module.Finite K L :=
    @FiniteDimensional.finiteDimensional_submodule K T _ _ _ hAmbient L
  have h := Character.conormal_sector_finranks (V.comap inc)
    (hookPairTrace K D a l form) e
    (hookPairTrace_orthogonal K D a l form hWeight V hLag hProject)
    (hookPair_lower_mem K D a l V hProject)
    (hookPair_trace_upper_zero K D a l form hWeight) (hookPair_trace_dual K D a l form e hPair)
  rw [lower_hookPair_eq K D a l V, upper_hookPair_eq K D a l V,
    finrank_tangentFamilySectorRestriction] at h
  change _ = Module.finrank K L - lowerHookSectorRank K D V a l ∧
    _ = lowerHookSectorRank K D V a l at h
  rw [show Module.finrank K L = _ from finrank_tangentFamilySector_lower K D a l] at h
  exact h

/-- The two conormal sectors of a hook have multiplicities given by the
ambient hook count minus the lower tangent rank, and by that lower rank. -/
theorem conormalHookSector_finranks (V : Submodule K (DiagramTangentFamily K D))
    (hLag : V = (B).orthogonal V)
    (hProject : ∀ d x, x ∈ V → tangentFamilyDegreeProject K D d x ∈ V) :
    Module.finrank K (Module.Dual K (L ⧸ tangentFamilySectorRestriction K D V dL)) =
      hookMultiplicity (D .left) a l + hookMultiplicity (D .right) a l +
        hookMultiplicity (D .output) a l - lowerHookSectorRank K D V a l ∧
    Module.finrank K (Module.Dual K (U ⧸ tangentFamilySectorRestriction K D V dU)) =
      lowerHookSectorRank K D V a l :=
  conormalHookSector_finranks_of_form K D a l B (signedForm_pairsComplementaryDegrees K D)
    (signedHookDual K D a l) (signedHookDual_apply K D a l) V hLag hProject

end QtSelection.Geometry.Replication
