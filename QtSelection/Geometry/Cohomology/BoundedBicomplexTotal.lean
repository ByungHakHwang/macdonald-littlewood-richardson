import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.Data.Int.Interval

/-!
# Total complexes of horizontally bounded module bicomplexes

Each diagonal has canonical column projections. With bounded support these
projections detect zero, and the total differential has only the two
neighboring column contributions.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open HomologicalComplex₂

namespace QtSelection.Geometry.Cohomology

universe u

variable {R : Type u} [CommRing R]

local notation "c" => ComplexShape.up ℤ
variable (K : HomologicalComplex₂ (ModuleCat.{u} R) c c)

/-- Degree-`n` inclusion of the summand from horizontal column `i`. -/
def totalColumnInclusion (n i : ℤ) :
    (K.X i).X (n - i) ⟶ (K.total c).X n :=
  K.ιTotal c i (n - i) n (by change i + (n - i) = n; omega)

/-- Degree-`n` projection onto the summand from horizontal column `i`. -/
def totalColumnProjection (n i : ℤ) :
    (K.total c).X n ⟶ (K.X i).X (n - i) :=
  K.totalDesc (fun p q hp =>
    if h : p = i then
      (K.XXIsoOfEq _ _ _ h (by change p + q = n at hp; omega)).hom
    else 0)

@[reassoc]
theorem ιTotal_totalColumnProjection_of_ne {n p q i : ℤ}
    (h : p + q = n) (hi : p ≠ i) :
    K.ιTotal c p q n h ≫ totalColumnProjection K n i = 0 := by
  rw [totalColumnProjection, K.ι_totalDesc, dite_eq_right hi]

@[reassoc]
theorem ιTotal_totalColumnProjection_same {n i q : ℤ} (h : i + q = n) :
    K.ιTotal c i q n h ≫ totalColumnProjection K n i =
      (K.XXIsoOfEq _ _ _ rfl (show q = n - i by omega)).hom := by
  rw [totalColumnProjection, K.ι_totalDesc, dite_eq_left rfl]

@[reassoc (attr := simp)]
theorem totalColumnInclusion_projection (n i : ℤ) :
    totalColumnInclusion K n i ≫ totalColumnProjection K n i = 𝟙 _ := by
  unfold totalColumnInclusion
  rw [ιTotal_totalColumnProjection_same, K.XXIsoOfEq_rfl]
  rfl

@[reassoc]
theorem totalColumnInclusion_projection_of_ne {n i j : ℤ} (hij : i ≠ j) :
    totalColumnInclusion K n i ≫ totalColumnProjection K n j = 0 :=
  ιTotal_totalColumnProjection_of_ne K _ hij

/-- The identity on a bounded diagonal is the sum of the column components. -/
theorem totalColumn_decomposition (a b n : ℤ)
    (hK : ∀ i, i ∉ Finset.Icc a b → ∀ j, IsZero ((K.X i).X j)) :
    𝟙 ((K.total c).X n) =
      ∑ i ∈ Finset.Icc a b, totalColumnProjection K n i ≫ totalColumnInclusion K n i := by
  apply HomologicalComplex₂.total.hom_ext c
  intro i j hij
  have hj : j = n - i := by change i + j = n at hij; omega
  subst j
  change totalColumnInclusion K n i ≫ 𝟙 _ =
    totalColumnInclusion K n i ≫ ∑ k ∈ Finset.Icc a b,
      totalColumnProjection K n k ≫ totalColumnInclusion K n k
  by_cases hi : i ∈ Finset.Icc a b
  · rw [Category.comp_id, Preadditive.comp_sum, Finset.sum_eq_single_of_mem i hi]
    · simp
    · intro k _ hk
      rw [← Category.assoc, totalColumnInclusion_projection_of_ne K (Ne.symm hk), zero_comp]
  · exact (hK i hi (n - i)).eq_of_src _ _

/-- A vector on a bounded diagonal is the sum of its included components. -/
theorem totalColumn_decomposition_apply (a b n : ℤ)
    (hK : ∀ i, i ∉ Finset.Icc a b → ∀ j, IsZero ((K.X i).X j))
    (x : (K.total c).X n) :
    x = ∑ i ∈ Finset.Icc a b, totalColumnInclusion K n i (totalColumnProjection K n i x) := by
  have h := congrArg (fun f : (K.total c).X n ⟶ (K.total c).X n => f x)
    (totalColumn_decomposition K a b n hK)
  simpa using h

/-- Column projections detect zero on a bounded diagonal. -/
theorem total_eq_zero_of_columnProjection (a b n : ℤ)
    (hK : ∀ i, i ∉ Finset.Icc a b → ∀ j, IsZero ((K.X i).X j))
    (x : (K.total c).X n) (hx : ∀ i ∈ Finset.Icc a b, totalColumnProjection K n i x = 0) :
    x = 0 :=
  (totalColumn_decomposition_apply K a b n hK x).trans <| Finset.sum_eq_zero fun i hi => by
    rw [hx i hi, map_zero]

/-- The horizontal component of the differential from the diagonal of degree `n`. -/
def totalColumnHorizontal (n i : ℤ) :
    (K.X i).X (n - i) ⟶ (K.X (i + 1)).X ((n + 1) - (i + 1)) :=
  (K.d i (i + 1)).f (n - i) ≫ (K.XXIsoOfEq _ _ _
    (rfl : i + 1 = i + 1) (show n - i = n + 1 - (i + 1) by omega)).hom

/-- The total differential on one column is the sum of its horizontal
differential and its signed vertical differential. -/
theorem totalColumnInclusion_d (n i : ℤ) :
    totalColumnInclusion K n i ≫ (K.total c).d n (n + 1) =
      totalColumnHorizontal K n i ≫ totalColumnInclusion K (n + 1) (i + 1) +
        i.negOnePow • ((K.X i).d (n - i) (n + 1 - i) ≫ totalColumnInclusion K (n + 1) i) := by
  have hhor : (c).Rel i (i + 1) := rfl
  have hvert : (c).Rel (n - i) (n + 1 - i) := by change n - i + 1 = n + 1 - i; omega
  have hsum : ComplexShape.π c c c (i + 1, n - i) = n + 1 := by
    change i + 1 + (n - i) = n + 1
    omega
  calc
    _ = K.d₁ c i (n - i) (n + 1) + K.d₂ c i (n - i) (n + 1) := by
      simp only [totalColumnInclusion, total_d, Preadditive.comp_add, K.ι_D₁, K.ι_D₂]
    _ = _ := by
      rw [K.d₁_eq c hhor (n - i) (n + 1) hsum, K.d₂_eq c i hvert (n + 1)
        (by change i + (n + 1 - i) = n + 1; omega)]
      change (1 : ℤˣ) • ((K.d i (i + 1)).f (n - i) ≫ K.ιTotal c (i + 1) (n - i) _ hsum) +
        i.negOnePow • ((K.X i).d (n - i) (n + 1 - i) ≫ totalColumnInclusion K (n + 1) i) = _
      simp only [one_smul, totalColumnHorizontal, totalColumnInclusion,
        Category.assoc, K.XXIsoOfEq_hom_ιTotal]

private theorem totalColumnInclusion_d_projection_same (n i : ℤ) :
    totalColumnInclusion K n i ≫ (K.total c).d n (n + 1) ≫ totalColumnProjection K (n + 1) i =
      i.negOnePow • (K.X i).d (n - i) (n + 1 - i) := by
  rw [← Category.assoc, totalColumnInclusion_d, Preadditive.add_comp, Linear.units_smul_comp,
      Category.assoc, Category.assoc,
      totalColumnInclusion_projection_of_ne K (show i + 1 ≠ i by omega),
      totalColumnInclusion_projection, comp_zero, Category.comp_id, zero_add]

private theorem totalColumnInclusion_d_projection_zero (n p i : ℤ) (h : p ≠ i) (h' : p + 1 ≠ i) :
    totalColumnInclusion K n p ≫ (K.total c).d n (n + 1) ≫ totalColumnProjection K (n + 1) i = 0 := by
  rw [← Category.assoc, totalColumnInclusion_d, Preadditive.add_comp, Linear.units_smul_comp,
      Category.assoc, Category.assoc, totalColumnInclusion_projection_of_ne K h,
      totalColumnInclusion_projection_of_ne K h', comp_zero, comp_zero, smul_zero, add_zero]

/-- If the preceding column is zero, the differential in the selected
column is its signed vertical differential. -/
theorem totalColumnProjection_d_apply_of_prev_zero (a b n i : ℤ)
    (hK : ∀ p, p ∉ Finset.Icc a b → ∀ q, IsZero ((K.X p).X q))
    (hi : i ∈ Finset.Icc a b) (x : (K.total c).X n)
    (hx : totalColumnProjection K n (i - 1) x = 0) :
    totalColumnProjection K (n + 1) i ((K.total c).d n (n + 1) x) =
      i.negOnePow • ((K.X i).d (n - i) (n + 1 - i) (totalColumnProjection K n i x)) := by
  let f := (K.total c).d n (n + 1) ≫ totalColumnProjection K (n + 1) i
  let y (p : ℤ) := totalColumnInclusion K n p (totalColumnProjection K n p x)
  change f x = _
  calc
    f x = f (∑ p ∈ Finset.Icc a b, y p) :=
      congrArg (fun v : (K.total c).X n => f v) (totalColumn_decomposition_apply K a b n hK x)
    _ = ∑ p ∈ Finset.Icc a b, f (y p) := map_sum _ _ _
    _ = _ := by
      rw [Finset.sum_eq_single_of_mem i hi]
      · have h := congrArg (fun g : (K.X i).X (n - i) ⟶ (K.X i).X (n + 1 - i) =>
          g (totalColumnProjection K n i x)) (totalColumnInclusion_d_projection_same K n i)
        exact h
      · intro p _ hp
        by_cases hpi : p + 1 = i
        · have hprev : p = i - 1 := by omega
          subst p
          rw [show y (i - 1) = 0 by dsimp only [y]; rw [hx, map_zero], map_zero]
        · exact congrArg (fun g : (K.X p).X (n - p) ⟶ (K.X i).X (n + 1 - i) =>
            g (totalColumnProjection K n p x)) (totalColumnInclusion_d_projection_zero K n p i hp hpi)

private theorem totalColumnProjection_apply_outside (a b n i : ℤ)
    (hK : ∀ p, p ∉ Finset.Icc a b → ∀ q, IsZero ((K.X p).X q))
    (hi : i ∉ Finset.Icc a b) (x : (K.total c).X n) :
    totalColumnProjection K n i x = 0 := by
  rw [(hK i hi (n - i)).eq_of_tgt (totalColumnProjection K n i) 0]
  rfl

/-- If a bicomplex is zero outside a bounded range of columns and all its
columns are exact, then its total complex is exact. -/
theorem boundedBicomplexTotal_exactAt (a b n : ℤ)
    (hK : ∀ i, i ∉ Finset.Icc a b → ∀ j, IsZero ((K.X i).X j))
    (hCol : ∀ i j, (K.X i).ExactAt j) :
    (K.total c).ExactAt (n + 1) := by
  have hprev : (c).prev (n + 1) = n := (c).prev_eq' (show (c).Rel n (n + 1) from rfl)
  have hnext : (c).next (n + 1) = n + 1 + 1 :=
    (c).next_eq' (show (c).Rel (n + 1) (n + 1 + 1) from rfl)
  apply ((K.total c).exactAt_iff' n (n + 1) (n + 1 + 1) hprev hnext).2
  apply (ShortComplex.moduleCat_exact_iff _).2
  change ∀ x : (K.total c).X (n + 1), (K.total c).d (n + 1) (n + 1 + 1) x = 0 →
    ∃ y : (K.total c).X n, (K.total c).d n (n + 1) y = x
  intro x hx
  let d := (K.total c).d n (n + 1)
  have hkill (k : ℕ) : ∃ y : (K.total c).X n,
      ∀ i : ℤ, i < a + k → totalColumnProjection K (n + 1) i (x - d y) = 0 := by
    induction k with
    | zero =>
      refine ⟨0, fun i hi => ?_⟩
      have hi' : i ∉ Finset.Icc a b := by
        rw [Finset.mem_Icc]
        omega
      rw [map_zero, sub_zero]
      exact totalColumnProjection_apply_outside K a b (n + 1) i hK hi' x
    | succ k ih =>
      obtain ⟨y, hy⟩ := ih
      let i : ℤ := a + k
      by_cases hi : i ∈ Finset.Icc a b
      · let w := x - d y
        let v := totalColumnProjection K (n + 1) i w
        have hdw : (K.total c).d (n + 1) (n + 1 + 1) w = 0 := by
          have h := congrArg (fun f : (K.total c).X n ⟶ (K.total c).X (n + 1 + 1) => f y)
            ((K.total c).d_comp_d n (n + 1) (n + 1 + 1))
          change (K.total c).d (n + 1) (n + 1 + 1) (d y) = 0 at h
          change (K.total c).d (n + 1) (n + 1 + 1) (x - d y) = 0
          rw [map_sub, hx, h, sub_zero]
        have he := totalColumnProjection_d_apply_of_prev_zero K a b (n + 1) i hK hi w
          (hy (i - 1) (by dsimp [i]; omega))
        rw [hdw, map_zero] at he
        have hv : (K.X i).d (n + 1 - i) (n + 1 + 1 - i) v = 0 := by
          have h := congrArg (fun z : (K.X i).X (n + 1 + 1 - i) => i.negOnePow⁻¹ • z) he.symm
          simpa only [smul_smul, inv_mul_cancel, one_smul, smul_zero] using h
        let v' := i.negOnePow⁻¹ • v
        have hv' : (K.X i).d (n + 1 - i) (n + 1 + 1 - i) v' = 0 := by
          change (K.X i).d (n + 1 - i) (n + 1 + 1 - i) ((↑i.negOnePow⁻¹ : ℤ) • v) = 0
          rw [map_zsmul, hv, smul_zero]
        have hpr : (c).prev (n + 1 - i) = n - i := (c).prev_eq' (by
          change n - i + 1 = n + 1 - i
          omega)
        have hne : (c).next (n + 1 - i) = n + 1 + 1 - i := (c).next_eq' (by
          change n + 1 - i + 1 = n + 1 + 1 - i
          omega)
        have hEx := ((K.X i).exactAt_iff' (n - i) (n + 1 - i) (n + 1 + 1 - i) hpr hne).mp
          (hCol i (n + 1 - i))
        obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).mp hEx v' hv'
        let z' := totalColumnInclusion K n i z
        have hz' : totalColumnProjection K (n + 1) i (d z') = v := by
          have h := congrArg (fun f : (K.X i).X (n - i) ⟶ (K.X i).X (n + 1 - i) => f z)
            (totalColumnInclusion_d_projection_same K n i)
          change totalColumnProjection K (n + 1) i (d z') =
            i.negOnePow • ((K.X i).d (n - i) (n + 1 - i) z) at h
          change (K.X i).d (n - i) (n + 1 - i) z = v' at hz
          rw [hz] at h
          simpa only [v', smul_smul, mul_inv_cancel, one_smul] using h
        refine ⟨y + z', fun p hp => ?_⟩
        have heq : x - d (y + z') = w - d z' := by
          dsimp only [w]
          rw [map_add, sub_add_eq_sub_sub]
        rw [heq, map_sub]
        rcases eq_or_lt_of_le (show p ≤ i by dsimp [i] at *; omega) with rfl | hpi
        · exact sub_eq_zero.mpr hz'.symm
        · have hzero : totalColumnProjection K (n + 1) p (d z') = 0 :=
            congrArg (fun f : (K.X i).X (n - i) ⟶ (K.X p).X (n + 1 - p) => f z)
              (totalColumnInclusion_d_projection_zero K n i p (by omega) (by omega))
          rw [hy p hpi, hzero, sub_zero]
      · refine ⟨y, fun p hp => ?_⟩
        rcases eq_or_lt_of_le (show p ≤ i by dsimp [i] at *; omega) with rfl | hpi
        · exact totalColumnProjection_apply_outside K a b (n + 1) i hK hi (x - d y)
        · exact hy p hpi
  obtain ⟨y, hy⟩ := hkill (Int.toNat (b - a + 1))
  refine ⟨y, ?_⟩
  change d y = x
  symm
  apply sub_eq_zero.mp
  apply total_eq_zero_of_columnProjection K a b (n + 1) hK
  intro i hi
  rw [Finset.mem_Icc] at hi
  exact hy i (by omega)

end QtSelection.Geometry.Cohomology
