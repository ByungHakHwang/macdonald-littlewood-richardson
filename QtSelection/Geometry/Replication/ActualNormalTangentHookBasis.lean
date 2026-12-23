import QtSelection.Geometry.Replication.ActualMonomialConormal
import QtSelection.Geometry.Replication.NormalTangentHookBasis
import QtSelection.Geometry.Character.ActualConormalTorus

/-!
# The normal tangent dual of the actual smooth monomial graph point
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.Replication

open MonomialChart.Atlas MonomialTangent Character

universe u

set_option maxSynthPendingDepth 4

section Actual

variable (K : Type u) [Field K] [IsAlgClosed K] [Infinite K]
variable {n m : ℕ} (D : Role → YoungDiagram)
variable (hn : 0 < n) (hm : 0 < m) (h : GraphDiagramSizes D n m)

local notation "hsum" => Nat.add_pos_left hn m
local notation "G" => globalUnionGraphMap K hn hm hsum
local notation "Γ" => globalUnionGraphClosure K hn hm hsum
local notation "π" => globalUnionGraphClosureToBase K hn hm hsum
local notation "T" => DiagramTangentFamily K D
local notation "H" => ambientHooks D
local notation "mHook" => fun h : Hook => hookMultiplicity (D Role.left) (Prod.fst h) (Prod.snd h) +
  hookMultiplicity (D Role.right) (Prod.fst h) (Prod.snd h) +
  hookMultiplicity (D Role.output) (Prod.fst h) (Prod.snd h)
local notation "dHook" V => fun h : Hook => lowerHookSectorRank K D V (Prod.fst h) (Prod.snd h)

/-- At a smooth monomial point of the actual graph, the normal tangent dual
has a simultaneous torus eigenbasis indexed by the hook multiplicities. -/
theorem exists_actualNormalTangentDualHookBasis
    (z : Spec (CommRingCat.of K) ⟶ Γ)
    (hzFactor : z ≫ (G).imageι = globalGraphMonomialPoint K D hn hm h)
    (hzSmooth : z (default : PrimeSpectrum K) ∈ (π).smoothLocus) :
    ∃ (V : Submodule K T) (hP : HasDegreeProjectionInvariant K D V),
      (∀ φ, φ ∈ V ↔ GlobalGraphTangentLifts K D hn hm h φ) ∧
        ∃ b : Module.Basis (ConormalWeightIndex H mHook (dHook V)) K (Module.Dual K (T ⧸ V)),
          ∀ (a c : Kˣ) i, normalTangentDualScale K D V hP a c (b i) =
            (↑(a ^ (conormalOccurrenceDegree K D V i).1 *
              c ^ (conormalOccurrenceDegree K D V i).2) : K) • b i := by
  obtain ⟨V, hV, hR⟩ :=
    exists_actualConormalHookSector_finranks K D hn hm h z hzFactor hzSmooth
  have hP : HasDegreeProjectionInvariant K D V :=
    tangentFamilyDegreeProject_mem_of_scaleTangentFamily_stable K D V
      (fun a b ψ hψ => (hV _).mpr
        (GlobalGraphTangentLifts.torus K hn hm D h a b ((hV ψ).mp hψ)))
  exact ⟨V, hP, hV, exists_normalTangentDualHookBasis K D V hP hR⟩

omit [IsAlgClosed K] [Infinite K] in
/-- The scale operator from the sector decomposition is the actual normal
torus action under the cotangent comparison. -/
theorem normalTangentDualScale_eq_actualNormalTorus
    (V : Submodule K T) (hP : HasDegreeProjectionInvariant K D V)
    (hV : ∀ φ, φ ∈ V ↔ GlobalGraphTangentLifts K D hn hm h φ) (a b : Kˣ) :
    normalTangentDualScale K D V hP a b =
      (actualNormalTorus K D hn hm h a b V hV).dualMap := by
  apply LinearMap.ext
  intro l
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := V.mkQ_surjective y
  rw [normalTangentDualScale_mkQ]
  rfl


end Actual

section Parameters

variable (k : Type*) [Field k] (E : Role → YoungDiagram)
variable (V : Submodule k (DiagramTangentFamily k E))

local notation "HE" => ambientHooks E
local notation "mE" => fun h : Hook => hookMultiplicity (E Role.left) (Prod.fst h) (Prod.snd h) +
  hookMultiplicity (E Role.right) (Prod.fst h) (Prod.snd h) +
  hookMultiplicity (E Role.output) (Prod.fst h) (Prod.snd h)
local notation "dE" => fun h : Hook => lowerHookSectorRank k E V (Prod.fst h) (Prod.snd h)


/-- Evaluating the tangent-dual weights at the pullback parameters q⁻¹ and t
gives precisely the Laurent weights in the Euler product. -/
theorem conormalOccurrenceScalar_qt
    (i : ConormalWeightIndex HE mE dE) :
    (↑((Units.mk0 qParameter qParameter_ne_zero)⁻¹ ^ (conormalOccurrenceDegree k E V i).1 *
      (Units.mk0 tParameter tParameter_ne_zero) ^ (conormalOccurrenceDegree k E V i).2) : QTField) =
      conormalWeight HE mE dE i := by
  rcases i with ⟨⟨⟨a, l⟩, hh⟩, i⟩
  cases i
  · change (↑((Units.mk0 qParameter qParameter_ne_zero)⁻¹ ^ (-((a + 1 : ℕ) : ℤ)) *
        (Units.mk0 tParameter tParameter_ne_zero) ^ (l : ℤ)) : QTField) =
      qParameter ^ (a + 1) * tParameter ^ l
    rw [zpow_neg, zpow_natCast, zpow_natCast, inv_pow, inv_inv]
    simp
  · change (↑((Units.mk0 qParameter qParameter_ne_zero)⁻¹ ^ (a : ℤ) *
        (Units.mk0 tParameter tParameter_ne_zero) ^ (-((l + 1 : ℕ) : ℤ))) : QTField) =
      qParameter ^ (-(a : ℤ)) * tParameter ^ (-((l + 1 : ℕ) : ℤ))
    simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, Units.val_mk0,
      zpow_neg, inv_zpow]

/-- The same normalization can be evaluated in any extension field
containing the two formal parameters. -/
theorem conormalOccurrenceScalar_map_qt
    {L : Type*} [Field L] (f : QTField →+* L) (i : ConormalWeightIndex HE mE dE) :
    (↑((Units.map f.toMonoidHom (Units.mk0 qParameter qParameter_ne_zero)⁻¹) ^
        (conormalOccurrenceDegree k E V i).1 *
      (Units.map f.toMonoidHom (Units.mk0 tParameter tParameter_ne_zero)) ^
        (conormalOccurrenceDegree k E V i).2) : L) =
      f (conormalWeight HE mE dE i) := by
  let q := Units.mk0 qParameter qParameter_ne_zero
  let t := Units.mk0 tParameter tParameter_ne_zero
  let d := conormalOccurrenceDegree k E V i
  have hq : (↑(Units.map f.toMonoidHom q)⁻¹ : L) = f (↑q⁻¹ : QTField) := rfl
  have ht : (↑(Units.map f.toMonoidHom t) : L) = f (↑t : QTField) := rfl
  change (↑((Units.map f.toMonoidHom q)⁻¹ ^ d.1 * (Units.map f.toMonoidHom t) ^ d.2) : L) = _
  rw [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, hq, ht,
    ← map_zpow₀, ← map_zpow₀, ← map_mul]
  have h := congrArg (fun x : QTField ↦ f x) (conormalOccurrenceScalar_qt k E V i)
  simpa only [Units.val_mul, Units.val_zpow_eq_zpow_val] using h


end Parameters

/-- The hook product is preserved by the field map used to evaluate the
normal tangent weights. -/
theorem prod_one_sub_conormalWeight_map {L : Type*} [Field L]
    (f : QTField →+* L) (H : Finset Hook) (m d : Hook → ℕ) :
    (∏ i : ConormalWeightIndex H m d, (1 - f (conormalWeight H m d i))) =
      f (Macdonald.conormalEulerProduct H m d) := by
  have h : (∏ i : ConormalWeightIndex H m d, (1 - conormalWeight H m d i)) =
      Macdonald.conormalEulerProduct H m d := by
    rw [Fintype.prod_sigma, Macdonald.conormalEulerProduct, ← Finset.prod_coe_sort H]
    refine Finset.prod_congr rfl fun h _ ↦ ?_
    rw [Fintype.prod_sum_type]
    simp only [conormalWeight, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hookUpper_eq]
  rw [← h, map_prod]
  simp only [map_sub, map_one]


end QtSelection.Geometry.Replication
