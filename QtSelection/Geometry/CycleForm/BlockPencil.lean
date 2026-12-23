import QtSelection.Geometry.CycleForm

/-!
# Separating two effective cycles by a linear pencil

A slope outside finitely many forbidden values separates the supports of
two disjoint cycles. The specialized characteristic polynomials are then
coprime, and Cayley–Hamilton realizes their product as an annihilator.
-/

noncomputable section

namespace QtSelection.Geometry.CycleForm

section Ring

variable {R : Type*} [CommRing R]

/-- The value of the linear projection of slope `s` at a point. -/
def pencilValue (s : R) (p : R × R) : R := p.1 + s * p.2

/-- Specialize the variables `U` and `V` of the pencil to `1` and `s`. -/
def pencilSpecialization (s : R) : MvPolynomial Bool R →+* R :=
  MvPolynomial.eval (fun b : Bool ↦ if b then s else 1)

/-- The monic polynomial of the projected cycle, retaining multiplicities. -/
def blockPolynomial (D : Multiset (R × R)) (s : R) : Polynomial R :=
  (D.map fun p ↦ Polynomial.X - Polynomial.C (pencilValue s p)).prod

theorem blockPolynomial_add (D E : Multiset (R × R)) (s : R) :
    blockPolynomial (D + E) s = blockPolynomial D s * blockPolynomial E s := by
  simp only [blockPolynomial, Multiset.map_add, Multiset.prod_add]

/-- Projecting a cycle commutes with a change of the coefficient ring. -/
theorem blockPolynomial_map {S : Type*} [CommRing S] (f : R →+* S)
    (D : Multiset (R × R)) (s : R) :
    (blockPolynomial D s).map f = blockPolynomial (D.map fun p ↦ (f p.1, f p.2)) (f s) := by
  simp [blockPolynomial, pencilValue, Polynomial.map_multiset_prod, Multiset.map_map]

theorem cyclePolynomial_map_pencilSpecialization (D : Multiset (R × R)) (s : R) :
    (cyclePolynomial D).map (pencilSpecialization s) = blockPolynomial D s := by
  simp [cyclePolynomial, blockPolynomial, Polynomial.map_multiset_prod, Multiset.map_map,
    pencilSpecialization, linearForm, pencilValue]

/-- The linear factors from different blocks are coprime if their projected
values differ by units. -/
theorem isCoprime_blockPolynomial_of_isUnit {D E : Multiset (R × R)} {s : R}
    (h : ∀ p ∈ D, ∀ q ∈ E, IsUnit (pencilValue s p - pencilValue s q)) :
    IsCoprime (blockPolynomial D s) (blockPolynomial E s) := by
  have mulRight (p : R × R) (hp : p ∈ D) (F : Multiset (R × R)) (hF : F ≤ E) :
      IsCoprime (Polynomial.X - Polynomial.C (pencilValue s p)) (blockPolynomial F s) := by
    induction F using Multiset.induction_on with
    | empty => simpa [blockPolynomial] using
        (isCoprime_one_right (x := Polynomial.X - Polynomial.C (pencilValue s p)))
    | @cons q F ih =>
      have hq : q ∈ E := Multiset.mem_of_le hF (Multiset.mem_cons_self _ _)
      have hRest : F ≤ E := (Multiset.le_cons_self _ _).trans hF
      simpa only [blockPolynomial, Multiset.map_cons, Multiset.prod_cons] using
        (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (h p hp q hq)).mul_right (ih hRest)
  have mulLeft (F : Multiset (R × R)) (hF : F ≤ D) :
      IsCoprime (blockPolynomial F s) (blockPolynomial E s) := by
    induction F using Multiset.induction_on with
    | empty => simpa [blockPolynomial] using (isCoprime_one_left (x := blockPolynomial E s))
    | @cons p F ih =>
      have hp : p ∈ D := Multiset.mem_of_le hF (Multiset.mem_cons_self _ _)
      have hRest : F ≤ D := (Multiset.le_cons_self _ _).trans hF
      simpa only [blockPolynomial, Multiset.map_cons, Multiset.prod_cons] using
        (mulRight p hp E le_rfl).mul_left (ih hRest)
  exact mulLeft D le_rfl

theorem eval_blockPolynomial_eq_zero_iff [IsDomain R]
    (D : Multiset (R × R)) (s t : R) :
    (blockPolynomial D s).eval t = 0 ↔ ∃ p ∈ D, pencilValue s p = t := by
  rw [blockPolynomial, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff,
    Multiset.map_map, Multiset.mem_map]
  simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    sub_eq_zero]
  constructor <;> rintro ⟨p, hp, heq⟩ <;> exact ⟨p, hp, heq.symm⟩

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra R A]

theorem form_map_pencilSpecialization (x y : Matrix ι ι R) (s : R) :
    (form x y).map (pencilSpecialization s) = (x + s • y).charpoly := by
  rw [form, ← Matrix.charpoly_map]
  congr 1
  ext i j
  simp [pencil, pencilSpecialization]

theorem formOfAlgebra_map_pencilSpecialization (B : Module.Basis ι R A) (x y : A) (s : R) :
    (formOfAlgebra B x y).map (pencilSpecialization s) =
      (Algebra.leftMulMatrix B (x + s • y)).charpoly := by
  rw [formOfAlgebra, form_map_pencilSpecialization, map_add, map_smul]

theorem aeval_blockPolynomial_eq_zero_of_formOfAlgebra_eq
    (B : Module.Basis ι R A) (x y : A) (s : R) {D : Multiset (R × R)}
    (h : formOfAlgebra B x y = cyclePolynomial D) :
    Polynomial.aeval (x + s • y) (blockPolynomial D s) = 0 := by
  rw [← cyclePolynomial_map_pencilSpecialization, ← h, formOfAlgebra_map_pencilSpecialization]
  exact Algebra.aeval_charpoly_leftMulMatrix B _

/-- Extension of coefficients commutes with evaluating the pencil block. -/
theorem map_aeval_blockPolynomial {S B : Type*} [CommRing S] [CommRing B] [Algebra S B]
    (f : R →+* S) (g : A →+* B) (hg : (algebraMap S B).comp f = g.comp (algebraMap R A))
    (x y : A) (D : Multiset (R × R)) (s : R) :
    g (Polynomial.aeval (x + s • y) (blockPolynomial D s)) =
      Polynomial.aeval (g x + f s • g y) (blockPolynomial (D.map fun p ↦ (f p.1, f p.2)) (f s)) := by
  have hs : g (algebraMap R A s) = algebraMap S B (f s) :=
    (DFunLike.congr_fun hg s).symm
  rw [Polynomial.map_aeval_eq_aeval_map hg, blockPolynomial_map]
  simp only [map_add, Algebra.smul_def, map_mul, hs]

end Ring

section Field

variable {K : Type*} [Field K]

/-- Any infinite set of slopes contains a slope separating the two disjoint
supports. The set of rational slopes in a characteristic-zero field is one
choice, allowing the same slope to be read in the original coefficient ring. -/
theorem exists_separating_pencil_mem {T : Set K} (hT : T.Infinite)
    {D E : Multiset (K × K)} (h : Disjoint D E) :
    ∃ s ∈ T, ∀ p ∈ D, ∀ q ∈ E, pencilValue s p ≠ pencilValue s q := by
  classical
  let bad (pq : (K × K) × (K × K)) := (pq.2.1 - pq.1.1) / (pq.1.2 - pq.2.2)
  obtain ⟨s, hs, hAvoid⟩ := hT.exists_notMem_finset ((D.toFinset.product E.toFinset).image bad)
  refine ⟨s, hs, ?_⟩
  intro p hp q hq hEq
  by_cases hY : p.2 = q.2
  · have hX : p.1 = q.1 := add_right_cancel (by simpa only [pencilValue, hY] using hEq)
    have hpq : p = q := Prod.ext hX hY
    exact Multiset.disjoint_left.mp h hp (hpq ▸ hq)
  · have hBad : s = bad (p, q) := by
      dsimp [bad]
      apply (eq_div_iff (sub_ne_zero.mpr hY)).mpr
      unfold pencilValue at hEq
      linear_combination hEq
    exact hAvoid (Finset.mem_image.mpr ⟨(p, q), Finset.mk_mem_product
      (Multiset.mem_toFinset.mpr hp) (Multiset.mem_toFinset.mpr hq), hBad.symm⟩)

/-- Two disjoint finite supports over an infinite field admit a separating pencil. -/
theorem exists_separating_pencil [Infinite K] {D E : Multiset (K × K)} (h : Disjoint D E) :
    ∃ s, ∀ p ∈ D, ∀ q ∈ E, pencilValue s p ≠ pencilValue s q := by
  obtain ⟨s, _, hsep⟩ := exists_separating_pencil_mem Set.infinite_univ h
  exact ⟨s, hsep⟩

/-- A separating slope can be chosen among the images of any infinite supply
of distinct parameters. -/
theorem exists_separating_pencil_image {T : Type*} [Infinite T] (f : T → K)
    (hf : Function.Injective f) {D E : Multiset (K × K)} (h : Disjoint D E) :
    ∃ s : T, ∀ p ∈ D, ∀ q ∈ E, pencilValue (f s) p ≠ pencilValue (f s) q := by
  obtain ⟨_, ⟨s, rfl⟩, hsep⟩ := exists_separating_pencil_mem (Set.infinite_range_of_injective hf) h
  exact ⟨s, hsep⟩

end Field

end QtSelection.Geometry.CycleForm
