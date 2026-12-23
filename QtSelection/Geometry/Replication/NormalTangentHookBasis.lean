import QtSelection.Geometry.Replication.HookSectorDecomposition
import QtSelection.Geometry.Character.ConormalExterior
import QtSelection.Geometry.Character.SplitSectorQuotient

/-!
# Hook weight eigenbases of the normal tangent dual
-/

noncomputable section

namespace QtSelection.Geometry.Replication

open MonomialTangent Character

set_option maxSynthPendingDepth 4

variable (K : Type*) [Field K] (D : Role → YoungDiagram)

local notation "T" => DiagramTangentFamily K D
local notation "H" => ambientHooks D
local notation "S" => hookTangentSector K D
local notation "J" => HookSectorIndex D
local notation "mHook" => fun h : Hook => hookMultiplicity (D Role.left) (Prod.fst h) (Prod.snd h) +
  hookMultiplicity (D Role.right) (Prod.fst h) (Prod.snd h) +
  hookMultiplicity (D Role.output) (Prod.fst h) (Prod.snd h)
local notation "dHook" V => fun h : Hook => lowerHookSectorRank K D V (Prod.fst h) (Prod.snd h)

/-- The ordinary module quotient on an ambient diagram tangent family. -/
instance tangentFamilyHasQuotient : HasQuotient T (Submodule K T) :=
  @Submodule.hasQuotient K T _ inferInstance inferInstance

/-- Stability under every bidegree projection is the compatibility needed
to split the quotient normal space. -/
abbrev HasDegreeProjectionInvariant (V : Submodule K T) : Prop :=
  ∀ d x, x ∈ V → tangentFamilyDegreeProject K D d x ∈ V

private theorem hookSectorSplit (V : Submodule K T) (hP : HasDegreeProjectionInvariant K D V)
    (x : T) (hx : x ∈ V) (j : J) : ((hookSectorSumEquiv K D).symm x j : T) ∈ V := by
  rw [hookSectorSumEquiv_symm_apply_val]
  exact hP _ x hx

private def torusScalar (a b : Kˣ) (j : J) : K :=
  ↑(a ^ (hookSectorDegree D j).1 * b ^ (hookSectorDegree D j).2)

private theorem torusScalar_apply (a b : Kˣ) (j : J) (x : S j) :
    scaleTangentFamily K D a b (x : T) = torusScalar K D a b j • (x : T) :=
  scaleTangentFamily_of_mem_sector K D a b x.prop

private theorem scaleTangentFamily_preserves (V : Submodule K T)
    (hP : HasDegreeProjectionInvariant K D V) (a b : Kˣ) :
    V ≤ V.comap (scaleTangentFamily K D a b) :=
  splitSector_le_comap_of_scalar (K := K) (M := T)
    S (hookSectorSumEquiv K D) (hookSectorSumEquiv_apply K D)
    V (hookSectorSplit K D V hP) _ _ (torusScalar_apply K D a b)

/-- Pull back a functional on the normal tangent quotient by simultaneous scaling. -/
def normalTangentDualScale (V : Submodule K T)
    (hP : HasDegreeProjectionInvariant K D V) (a b : Kˣ) :
    Module.End K (Module.Dual K (T ⧸ V)) :=
  (V.mapQ V (scaleTangentFamily K D a b) (scaleTangentFamily_preserves K D V hP a b)).dualMap

@[simp]
theorem normalTangentDualScale_mkQ (V : Submodule K T)
    (hP : HasDegreeProjectionInvariant K D V) (a b : Kˣ)
    (l : Module.Dual K (T ⧸ V)) (x : T) :
    normalTangentDualScale K D V hP a b l (V.mkQ x) = l (V.mkQ (scaleTangentFamily K D a b x)) :=
  rfl

/-- The pair of multiplicity formulas for the lower and upper conormal sectors. -/
abbrev HasHookConormalFinranks (V : Submodule K T) : Prop :=
  ∀ a l : ℕ,
    Module.finrank K (Module.Dual K
      (tangentFamilySector K D (lowerWeight a l).1 (lowerWeight a l).2 ⧸
        tangentFamilySectorRestriction K D V (lowerWeight a l))) =
      mHook (a, l) - lowerHookSectorRank K D V a l ∧
    Module.finrank K (Module.Dual K
      (tangentFamilySector K D (upperWeight a l).1 (upperWeight a l).2 ⧸
        tangentFamilySectorRestriction K D V (upperWeight a l))) =
      lowerHookSectorRank K D V a l

private def hookNormalCount (V : Submodule K T) (j : J) : ℕ :=
  if j.2 then (dHook V) j.1.val else mHook j.1.val - (dHook V) j.1.val

private abbrev hookNormalDual (V : Submodule K T) (j : J) :=
  Module.Dual K (S j ⧸ V.comap (S j).subtype)

private theorem finrank_hookNormalDual (V : Submodule K T) (hR : HasHookConormalFinranks K D V)
    (j : J) : Module.finrank K (hookNormalDual K D V j) = hookNormalCount K D V j := by
  rcases j with ⟨⟨⟨a, l⟩, h⟩, s⟩
  cases s
  · exact (hR a l).1
  · exact (hR a l).2

private def hookNormalDualBasis (V : Submodule K T) (hR : HasHookConormalFinranks K D V)
    (j : J) : Module.Basis (Fin (hookNormalCount K D V j)) K (hookNormalDual K D V j) := by
  let _ (i : Role) := finiteDimensional_monomialTangent K (D i)
  let hAmbient : FiniteDimensional K T := Module.Finite.pi
  let : FiniteDimensional K (S j) :=
    @FiniteDimensional.finiteDimensional_submodule K T _ _ _ hAmbient (S j)
  let : FiniteDimensional K (S j ⧸ V.comap (S j).subtype) :=
    FiniteDimensional.finiteDimensional_quotient _
  exact Module.finBasisOfFinrankEq K _ (finrank_hookNormalDual K D V hR j)

private def hookConormalIndexEquiv (V : Submodule K T) :
    ConormalWeightIndex H mHook (dHook V) ≃ (Σ j : J, Fin (hookNormalCount K D V j)) where
  toFun
    | ⟨h, .inl i⟩ => ⟨(h, false), i⟩
    | ⟨h, .inr i⟩ => ⟨(h, true), i⟩
  invFun
    | ⟨(h, false), i⟩ => ⟨h, .inl i⟩
    | ⟨(h, true), i⟩ => ⟨h, .inr i⟩
  left_inv := fun ⟨h, i⟩ => by cases i <;> rfl
  right_inv := fun ⟨⟨h, s⟩, i⟩ => by cases s <;> rfl

/-- The tangent bidegree whose dual contributes the selected occurrence. -/
def conormalOccurrenceDegree (V : Submodule K T)
    (i : ConormalWeightIndex H mHook (dHook V)) : ℤ × ℤ :=
  hookSectorDegree D ((hookConormalIndexEquiv K D V i).1)

section ProductBasis

variable {F J₀ : Type*} [Field F] [Fintype J₀] [DecidableEq J₀]
variable {X : J₀ → Type*} [∀ j, AddCommGroup (X j)] [∀ j, Module F (X j)]
variable {ι : J₀ → Type*} [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]

private def productBasis (b : (j : J₀) → Module.Basis (ι j) F (X j)) :
    Module.Basis (Σ j, ι j) F ((j : J₀) → X j) :=
  (Pi.basisFun F (Σ j, ι j)).map <|
    (LinearEquiv.piCurry (R := F) (fun j (_ : ι j) ↦ F)).trans
      (LinearEquiv.piCongrRight fun j ↦ (b j).equivFun.symm)

private theorem productBasis_apply (b : (j : J₀) → Module.Basis (ι j) F (X j))
    (p : Σ j, ι j) : productBasis b p = Pi.single p.1 (b p.1 p.2) := by
  rcases p with ⟨i, k⟩
  funext j
  rw [productBasis, Module.Basis.map_apply, Pi.basisFun_apply]
  change (b j).equivFun.symm (fun l ↦ Pi.single (M := fun _ : Sigma ι ↦ F) ⟨i, k⟩ (1 : F) ⟨j, l⟩) = _
  by_cases h : j = i
  · subst j
    rw [Pi.single_eq_same]
    have he : (fun l ↦ Pi.single (M := fun _ : Sigma ι ↦ F) ⟨i, k⟩ (1 : F) ⟨i, l⟩) = Pi.single k 1 := by
      funext l
      by_cases h : l = k
      · subst l
        simp
      · have hs : (⟨i, l⟩ : Σ j, ι j) ≠ ⟨i, k⟩ := fun he ↦ h (Sigma.mk.inj he).2.eq
        simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hs]
    rw [he]
    apply (b i).equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    funext l
    rw [Module.Basis.equivFun_self]
    simp [Pi.single_apply, eq_comm]
  · rw [Pi.single_eq_of_ne h]
    have he : (fun l ↦ Pi.single (M := fun _ : Sigma ι ↦ F) ⟨i, k⟩ (1 : F) ⟨j, l⟩) = 0 := by
      funext l
      have hs : (⟨j, l⟩ : Σ j, ι j) ≠ ⟨i, k⟩ := fun he ↦ h (congrArg Sigma.fst he)
      simp [Pi.single_eq_of_ne hs]
    rw [he, map_zero]

end ProductBasis

/-- A single basis of the normal tangent dual realizes all the torus
eigenvalues, with the exact multiplicities of the hook Euler product. -/
theorem exists_normalTangentDualHookBasis (V : Submodule K T)
    (hP : HasDegreeProjectionInvariant K D V) (hR : HasHookConormalFinranks K D V) :
    ∃ b : Module.Basis (ConormalWeightIndex H mHook (dHook V)) K (Module.Dual K (T ⧸ V)),
      ∀ (a c : Kˣ) i, normalTangentDualScale K D V hP a c (b i) =
        (↑(a ^ (conormalOccurrenceDegree K D V i).1 *
          c ^ (conormalOccurrenceDegree K D V i).2) : K) • b i := by
  let e := hookConormalIndexEquiv K D V
  let b := hookNormalDualBasis K D V hR
  let g := splitSectorQuotientDualEquiv (K := K) (M := T) S (hookSectorSumEquiv K D) (hookSectorSumEquiv_apply K D)
    V (hookSectorSplit K D V hP)
  refine ⟨((productBasis b).map g).reindex e.symm, ?_⟩
  intro a c i
  rw [Module.Basis.reindex_apply, Equiv.symm_symm, Module.Basis.map_apply, productBasis_apply]
  exact splitSectorQuotientDualEquiv_single_mapQ (K := K) (M := T) S (hookSectorSumEquiv K D)
    (hookSectorSumEquiv_apply K D) V (hookSectorSplit K D V hP) _
    (torusScalar K D a c) (torusScalar_apply K D a c)
    (scaleTangentFamily_preserves K D V hP a c) (e i).1 (b (e i).1 (e i).2)

end QtSelection.Geometry.Replication
