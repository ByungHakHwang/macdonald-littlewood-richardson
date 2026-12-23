import QtSelection.Geometry.AffineFamily.Small

/-!
# The residual point of adjacent nested affine families
 -/

noncomputable section

open LinearMap

namespace QtSelection.Geometry.AffineFamily


variable {σ R : Type*} [CommRing R] {n m : ℕ}

/-- Reverse ideal inclusion induces a surjection of the coordinate algebras. -/
def containmentQuotient (F : AffineFamily σ R n) (G : AffineFamily σ R m)
    (h : G.ideal ≤ F.ideal) : (MvPolynomial σ R ⧸ G.ideal) →ₐ[R] (MvPolynomial σ R ⧸ F.ideal) :=
  Ideal.quotientMapₐ F.ideal (AlgHom.id R _) h

@[simp] theorem containmentQuotient_mk (F : AffineFamily σ R n) (G : AffineFamily σ R m)
    (h : G.ideal ≤ F.ideal) (p : MvPolynomial σ R) :
    containmentQuotient F G h (Ideal.Quotient.mk G.ideal p) = Ideal.Quotient.mk F.ideal p :=
  rfl

theorem containmentQuotient_surjective (F : AffineFamily σ R n) (G : AffineFamily σ R m)
    (h : G.ideal ≤ F.ideal) : Function.Surjective (containmentQuotient F G h) := by
  intro q
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨Ideal.Quotient.mk G.ideal p, rfl⟩

/-- The module of the difference between embedded finite families is the kernel
of the coordinate algebra surjection. -/
abbrev containmentKernel (F : AffineFamily σ R n) (G : AffineFamily σ R m)
    (h : G.ideal ≤ F.ideal) : Submodule R (MvPolynomial σ R ⧸ G.ideal) :=
  LinearMap.ker (containmentQuotient F G h).toLinearMap

variable (F : AffineFamily σ R n) (G : AffineFamily σ R m) (h : G.ideal ≤ F.ideal)

local notation "A" => MvPolynomial σ R ⧸ G.ideal
local notation "B" => MvPolynomial σ R ⧸ F.ideal
local notation "L" => containmentKernel F G h

private def containmentSplitting : A ≃ₗ[R] L × B := by
  let π := (containmentQuotient F G h).toLinearMap
  have hex : Function.Exact (L).subtype π := by
    rw [LinearMap.exact_iff]
    exact (L).range_subtype.symm
  have hs := π.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (containmentQuotient_surjective F G h))
  exact (hex.splitSurjectiveEquiv (L).subtype_injective ⟨hs.choose, hs.choose_spec⟩).val

instance containmentKernel_finite : Module.Finite R L :=
  Module.Finite.of_surjective (LinearMap.fst R L B ∘ₗ (containmentSplitting F G h).toLinearMap)
    (Prod.fst_surjective.comp (containmentSplitting F G h).surjective)

instance containmentKernel_projective : Module.Projective R L :=
  Module.Projective.of_split ((containmentSplitting F G h).symm.toLinearMap ∘ₗ LinearMap.inl R L B)
    (LinearMap.fst R L B ∘ₗ (containmentSplitting F G h).toLinearMap) (by ext x; simp)

/-- The kernel in an incidence of adjacent lengths is locally free of rank one. -/
theorem containmentKernel_rankAtStalk (G : AffineFamily σ R (n + 1)) (h : G.ideal ≤ F.ideal)
    (p : PrimeSpectrum R) : Module.rankAtStalk (R := R) (containmentKernel F G h) p = 1 := by
  have hr := congrFun (Module.rankAtStalk_eq_of_equiv (containmentSplitting F G h)) p
  rw [G.rankAtStalk_eq, Module.rankAtStalk_prod, Pi.add_apply, F.rankAtStalk_eq] at hr
  omega

private theorem algebraMap_end_bijective_of_rankAtStalk_eq_one {M : Type*}
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
    (hM : ∀ p, Module.rankAtStalk (R := R) M p = 1) :
    Function.Bijective (algebraMap R (Module.End R M)) := by
  let : Module.FinitePresentation R M := Module.finitePresentation_of_projective R M
  change Function.Bijective (Algebra.linearMap R (Module.End R M))
  refine bijective_of_isLocalized_maximal
    (fun P _ ↦ Localization.AtPrime P)
    (fun P _ ↦ Algebra.linearMap R (Localization.AtPrime P))
    (fun P _ ↦ Module.End (Localization.AtPrime P) (LocalizedModule P.primeCompl M))
    (fun P _ ↦ LocalizedModule.map P.primeCompl) _ ?_
  intro P hP
  let K := Localization.AtPrime P
  let V := LocalizedModule P.primeCompl M
  let i := Algebra.linearMap R K
  let j := LocalizedModule.mkLinearMap P.primeCompl M
  let u := LocalizedModule.map P.primeCompl (M := M) (N := M)
  let scalar := Algebra.linearMap K (Module.End K V)
  have h₁ : IsLocalizedModule.map P.primeCompl i u (Algebra.linearMap R (Module.End R M)) =
      scalar.restrictScalars R := by
    apply IsLocalizedModule.linearMap_ext P.primeCompl i u
    apply LinearMap.ext
    intro r
    rw [LinearMap.comp_apply, IsLocalizedModule.map_apply, LinearMap.comp_apply]
    apply LinearMap.restrictScalars_injective R
    apply IsLocalizedModule.linearMap_ext P.primeCompl j j
    apply LinearMap.ext
    intro x
    change IsLocalizedModule.map P.primeCompl j j (algebraMap R (Module.End R M) r) (j x) =
      algebraMap K (Module.End K V) (algebraMap R K r) (j x)
    rw [IsLocalizedModule.map_apply, Module.algebraMap_end_apply, Module.algebraMap_end_apply,
      map_smul, IsScalarTower.algebraMap_smul K]
  let : Module.Free K V := Module.free_of_flat_of_isLocalRing
  have h₂ : Module.finrank K V = 1 := hM ⟨P, inferInstance⟩
  have h₃ : scalar = (LinearEquiv.smul_id_of_finrank_eq_one h₂).toLinearMap := by
    apply LinearMap.ext
    intro r
    apply LinearMap.ext
    intro x
    rfl
  change Function.Bijective (IsLocalizedModule.map P.primeCompl i u _)
  rw [h₁, h₃]
  exact (LinearEquiv.smul_id_of_finrank_eq_one h₂).bijective

/-- The larger coordinate algebra acts on the kernel of the restriction map. -/
def containmentKernelAction : A →ₐ[R] Module.End R L :=
  Algebra.lsmul R R (RingHom.ker (containmentQuotient F G h).toRingHom)

@[simp] theorem containmentKernelAction_apply (a : A) (x : L) :
    ((containmentKernelAction F G h a x : L) : A) = a * (x : A) :=
  rfl

variable {F} (G₁ : AffineFamily σ R (n + 1)) (h₁ : G₁.ideal ≤ F.ideal)

private def containmentKernelScalars : R ≃ₐ[R] Module.End R (containmentKernel F G₁ h₁) :=
  AlgEquiv.ofBijective (Algebra.ofId R _)
    (algebraMap_end_bijective_of_rankAtStalk_eq_one (containmentKernel_rankAtStalk F G₁ h₁))

/-- The residual point evaluates each polynomial at the scalar by which it
acts on the difference line. -/
def residualPoint : MvPolynomial σ R →ₐ[R] R :=
  (containmentKernelScalars G₁ h₁).symm.toAlgHom.comp
    ((containmentKernelAction F G₁ h₁).comp (Ideal.Quotient.mkₐ R G₁.ideal))

theorem residualPoint_action (p : MvPolynomial σ R) (x : containmentKernel F G₁ h₁) :
    (Ideal.Quotient.mk G₁.ideal p) * x.1 = residualPoint G₁ h₁ p • x.1 := by
  let e := containmentKernelScalars G₁ h₁
  have he : algebraMap R (Module.End R (containmentKernel F G₁ h₁)) (residualPoint G₁ h₁ p) =
      containmentKernelAction F G₁ h₁ (Ideal.Quotient.mk G₁.ideal p) := e.apply_symm_apply _
  exact (congrArg Subtype.val (LinearMap.congr_fun he x)).symm

/-- The residual point regarded as an embedded length-one family. -/
def residualPointFamily : AffineFamily σ R 1 :=
  ofPoint fun v ↦ residualPoint G₁ h₁ (MvPolynomial.X v)

theorem residualPointFamily_ideal :
    (residualPointFamily G₁ h₁).ideal = RingHom.ker (residualPoint G₁ h₁).toRingHom := by
  have hEval : MvPolynomial.aeval (fun v ↦ residualPoint G₁ h₁ (MvPolynomial.X v)) =
      residualPoint G₁ h₁ := by
    apply MvPolynomial.algHom_ext
    intro v
    exact MvPolynomial.aeval_X _ _
  change RingHom.ker (MvPolynomial.aeval _).toRingHom = _
  rw [hEval]

/-- The residual point's ideal is the annihilator of the difference line,
written as the quotient of the two embedded ideals. -/
theorem residualPointFamily_ideal_eq_colon :
    (residualPointFamily G₁ h₁).ideal = G₁.ideal.colon (F.ideal : Set (MvPolynomial σ R)) := by
  ext p
  rw [residualPointFamily_ideal, RingHom.mem_ker, Submodule.mem_colon]
  constructor
  · intro hp q hq
    let x : containmentKernel F G₁ h₁ := ⟨Ideal.Quotient.mk G₁.ideal q,
      LinearMap.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hq)⟩
    have hx := residualPoint_action G₁ h₁ p x
    change residualPoint G₁ h₁ p = 0 at hp
    rw [hp, zero_smul] at hx
    change p * q ∈ G₁.ideal
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
    exact hx
  · intro hp
    have ha : containmentKernelAction F G₁ h₁ (Ideal.Quotient.mk G₁.ideal p) = 0 := by
      apply LinearMap.ext
      intro x
      obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective x.1
      have hq' : q ∈ F.ideal := by
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        have hx := LinearMap.mem_ker.mp x.2
        change containmentQuotient F G₁ h₁ x.1 = 0 at hx
        rw [← hq, containmentQuotient_mk] at hx
        exact hx
      apply Subtype.ext
      change Ideal.Quotient.mk G₁.ideal p * x.1 = 0
      rw [← hq, ← map_mul]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hp q hq')
    change (containmentKernelScalars G₁ h₁).symm
      (containmentKernelAction F G₁ h₁ (Ideal.Quotient.mk G₁.ideal p)) = 0
    rw [ha, map_zero]

variable {S : Type*} [CommRing S] (f : R →+* S)

theorem baseChange_ideal_le (F : AffineFamily σ R n) (G : AffineFamily σ R m)
    (h : G.ideal ≤ F.ideal) (f : R →+* S) : (G.baseChange f).ideal ≤ (F.baseChange f).ideal :=
  Ideal.map_mono h

/-- Evaluation at the residual point is preserved by arbitrary base change. -/
theorem residualPoint_baseChange_apply (p : MvPolynomial σ R) :
    residualPoint (G₁.baseChange f) (baseChange_ideal_le F G₁ h₁ f) (MvPolynomial.map f p) =
      f (residualPoint G₁ h₁ p) := by
  let G' := G₁.baseChange f
  let h' := baseChange_ideal_le F G₁ h₁ f
  have hzero (q : MvPolynomial σ R) (hq : residualPoint G₁ h₁ q = 0) :
      residualPoint G' h' (MvPolynomial.map f q) = 0 := by
    change q ∈ RingHom.ker (residualPoint G₁ h₁).toRingHom at hq
    change MvPolynomial.map f q ∈ RingHom.ker (residualPoint G' h').toRingHom
    rw [← residualPointFamily_ideal, residualPointFamily_ideal_eq_colon, Submodule.mem_colon] at hq
    rw [← residualPointFamily_ideal, residualPointFamily_ideal_eq_colon]
    change MvPolynomial.map f q ∈ (G₁.baseChange f).ideal.colon
      ((F.ideal.map (MvPolynomial.map f) : Ideal _) : Set (MvPolynomial σ S))
    rw [Ideal.map, Ideal.colon_span, Submodule.mem_colon]
    rintro _ ⟨r, hr, rfl⟩
    change MvPolynomial.map f q * MvPolynomial.map f r ∈ (G₁.baseChange f).ideal
    rw [← map_mul]
    exact Ideal.mem_map_of_mem _ (hq r hr)
  have hp := hzero (p - MvPolynomial.C (residualPoint G₁ h₁ p)) (by
    simp only [map_sub, MvPolynomial.C_eq_algebraMap, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply, sub_self])
  rw [map_sub, MvPolynomial.map_C, map_sub, MvPolynomial.C_eq_algebraMap, AlgHom.commutes,
    Algebra.algebraMap_self, RingHom.id_apply] at hp
  exact sub_eq_zero.mp hp

/-- The residual length-one family commutes with every change of affine base. -/
theorem residualPointFamily_baseChange :
    (residualPointFamily G₁ h₁).baseChange f =
      residualPointFamily (G₁.baseChange f) (baseChange_ideal_le F G₁ h₁ f) := by
  rw [residualPointFamily, baseChange_ofPoint, residualPointFamily]
  congr 1
  funext v
  simpa only [MvPolynomial.map_X, Function.comp_apply] using
    (residualPoint_baseChange_apply G₁ h₁ f (MvPolynomial.X v)).symm

end QtSelection.Geometry.AffineFamily
