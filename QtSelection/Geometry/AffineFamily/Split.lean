module

public import QtSelection.Geometry.AffineFamily
public import QtSelection.Geometry.SupportSplit
public import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-!
# Lifting embedded affine disjoint unions through nil extensions

The unique splitting of the quotient algebra gives the unique splitting by
embedded finite flat families. The constant component lengths can be read
on the original base of a nil thickening.
-/

@[expose] public section

namespace QtSelection.Geometry.AffineFamily

variable {σ R S : Type*} [CommRing R] [CommRing S] {n m : ℕ}

private theorem comap_surjective_of_nil_kernel (f : R →+* S) (hf : Function.Surjective f)
    (hNil : ∀ x ∈ RingHom.ker f, IsNilpotent x) : Function.Surjective (PrimeSpectrum.comap f) := by
  intro p
  change p ∈ Set.range (PrimeSpectrum.comap f)
  rw [range_comap_of_surjective _ _ hf, PrimeSpectrum.mem_zeroLocus]
  intro x hx
  exact nilradical_le_prime p.asIdeal (mem_nilradical.mpr (hNil x hx))

private theorem ideal_eq_inf_of_supportSplit (I : Ideal (MvPolynomial σ R))
    (d : SupportSplit (MvPolynomial σ R ⧸ I)) :
    I = d.left.comap (Ideal.Quotient.mk I) ⊓ d.right.comap (Ideal.Quotient.mk I) := by
  rw [← Ideal.comap_inf, d.inf_eq_bot, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]

private theorem isCoprime_comap_of_supportSplit (I : Ideal (MvPolynomial σ R))
    (d : SupportSplit (MvPolynomial σ R ⧸ I)) :
    IsCoprime (d.left.comap (Ideal.Quotient.mk I)) (d.right.comap (Ideal.Quotient.mk I)) := by
  obtain ⟨a, ha, b, hb, hab⟩ := d.isCoprime.exists
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (I := I) a
  refine Ideal.isCoprime_iff_exists.mpr ⟨x, ?_, 1 - x, ?_, add_sub_cancel _ _⟩
  · change Ideal.Quotient.mk I x ∈ d.left
    rwa [hx]
  · change Ideal.Quotient.mk I (1 - x) ∈ d.right
    rw [map_sub, map_one, hx, ← hab, add_comm a b, add_sub_cancel_right]
    exact hb

private theorem map_comap_quotientMap {P Q : Type*} [CommRing P] [CommRing Q]
    (g : P →+* Q) (I : Ideal P) (J : Ideal (P ⧸ I)) :
    (J.comap (Ideal.Quotient.mk I)).map g =
      (J.map (Ideal.quotientMap (I.map g) g Ideal.le_comap_map)).comap
        (Ideal.Quotient.mk (I.map g)) := by
  let L := (J.comap (Ideal.Quotient.mk I)).map g
  let π := Ideal.Quotient.mk (I.map g)
  have hI : I.map g ≤ L := Ideal.map_mono (fun x hx ↦ by
    change Ideal.Quotient.mk I x ∈ J
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact J.zero_mem)
  rw [show J.map (Ideal.quotientMap (I.map g) g Ideal.le_comap_map) = L.map π from ?_]
  · rw [Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, show RingHom.ker π = I.map g from Ideal.mk_ker,
      sup_eq_left.mpr hI]
  · rw [show L.map π = ((J.comap (Ideal.Quotient.mk I)).map g).map π from rfl,
      Ideal.map_map]
    change J.map _ = (J.comap (Ideal.Quotient.mk I)).map
      ((Ideal.quotientMap (I.map g) g Ideal.le_comap_map).comp (Ideal.Quotient.mk I))
    rw [← Ideal.map_map, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]

private theorem rankAtStalk_quotient_of_nil_extension (f : R →+* S)
    (hf : Function.Surjective f) (hNil : ∀ x ∈ RingHom.ker f, IsNilpotent x)
    (L : Ideal (MvPolynomial σ R)) (k : ℕ) [Module.Flat R (MvPolynomial σ R ⧸ L)]
    [Module.Finite R (MvPolynomial σ R ⧸ L)]
    (hRank : ∀ p, Module.rankAtStalk (R := S)
      (MvPolynomial σ S ⧸ L.map (MvPolynomial.map f)) p = k) (p : PrimeSpectrum R) :
    Module.rankAtStalk (R := R) (MvPolynomial σ R ⧸ L) p = k := by
  let : Algebra R S := f.toAlgebra
  obtain ⟨q, rfl⟩ := comap_surjective_of_nil_kernel f hf hNil p
  let e := (quotientBaseChangeEquiv (S := S) L).toLinearEquiv
  change Module.rankAtStalk (R := R) (MvPolynomial σ R ⧸ L)
    (PrimeSpectrum.comap (algebraMap R S) q) = k
  rw [← Module.rankAtStalk_baseChange (M := MvPolynomial σ R ⧸ L) q]
  exact (congrFun (Module.rankAtStalk_eq_of_equiv e) q).trans (hRank q)

set_option maxHeartbeats 800000 in
/-- A disjoint-union expression for the special fibre extends uniquely as
an ordered pair of embedded affine families, of the same lengths. -/
theorem lift_disjointUnion_of_nil_extension (f : R →+* S) (hf : Function.Surjective f)
    (hNil : ∀ x ∈ RingHom.ker f, IsNilpotent x) (H : AffineFamily σ R (n + m))
    (F : AffineFamily σ S n) (G : AffineFamily σ S m) (hFG : IsCoprime F.ideal G.ideal)
    (hH : baseChange f H = F.disjointUnion G hFG) :
    ∃! FG : AffineFamily σ R n × AffineFamily σ R m,
      baseChange f FG.1 = F ∧ baseChange f FG.2 = G ∧
        ∃ h, H = FG.1.disjointUnion FG.2 h := by
  let J := H.ideal.map (MvPolynomial.map f)
  have hJ : J = F.ideal ⊓ G.ideal := congrArg AffineFamily.ideal hH
  let π := Ideal.Quotient.mk J
  let dS : SupportSplit (MvPolynomial σ S ⧸ J) :=
    ⟨F.ideal.map π, G.ideal.map π, isCoprime_map π hFG, by
      rw [← map_inf_of_isCoprime π hFG, ← hJ, Ideal.map_quotient_self]⟩
  let g := MvPolynomial.map (σ := σ) f
  let η := Ideal.quotientMap J g Ideal.le_comap_map
  have hLift := SupportSplit.map_polynomialQuotient_bijective_of_nil_kernel f hf hNil H.ideal
  obtain ⟨dR, hdR⟩ := hLift.surjective dS
  change dR.map η = dS at hdR
  let L := dR.left.comap (Ideal.Quotient.mk H.ideal)
  let M := dR.right.comap (Ideal.Quotient.mk H.ideal)
  have hLM : H.ideal = L ⊓ M := ideal_eq_inf_of_supportSplit _ dR
  have hC : IsCoprime L M := isCoprime_comap_of_supportSplit _ dR
  have hL : L.map g = F.ideal := by
    rw [show L.map g = (dR.left.map η).comap π from
      map_comap_quotientMap g H.ideal dR.left]
    rw [show dR.left.map η = F.ideal.map π from congrArg SupportSplit.left hdR,
      Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      show RingHom.ker π = J from Ideal.mk_ker,
      sup_eq_left.mpr (hJ.symm ▸ inf_le_left)]
  have hM : M.map g = G.ideal := by
    rw [show M.map g = (dR.right.map η).comap π from
      map_comap_quotientMap g H.ideal dR.right]
    rw [show dR.right.map η = G.ideal.map π from congrArg SupportSplit.right hdR,
      Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      show RingHom.ker π = J from Ideal.mk_ker,
      sup_eq_left.mpr (hJ.symm ▸ inf_le_right)]
  let e : (MvPolynomial σ R ⧸ H.ideal) ≃ₗ[R]
      (MvPolynomial σ R ⧸ L) × (MvPolynomial σ R ⧸ M) :=
    (Ideal.quotientEquivAlgOfEq R hLM).toLinearEquiv.trans
      (disjointUnionAlgEquiv (R := R) L M hC).toLinearEquiv
  let pL := (LinearMap.fst R (MvPolynomial σ R ⧸ L) (MvPolynomial σ R ⧸ M)).comp e.toLinearMap
  let pM := (LinearMap.snd R (MvPolynomial σ R ⧸ L) (MvPolynomial σ R ⧸ M)).comp e.toLinearMap
  let sL := e.symm.toLinearMap.comp (LinearMap.inl R (MvPolynomial σ R ⧸ L) (MvPolynomial σ R ⧸ M))
  let sM := e.symm.toLinearMap.comp (LinearMap.inr R (MvPolynomial σ R ⧸ L) (MvPolynomial σ R ⧸ M))
  have hsL : pL.comp sL = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change (e (e.symm (x, 0))).1 = x
    rw [e.apply_symm_apply]
  have hsM : pM.comp sM = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change (e (e.symm (0, x))).2 = x
    rw [e.apply_symm_apply]
  have hRankL (p : PrimeSpectrum S) :
      Module.rankAtStalk (R := S) (MvPolynomial σ S ⧸ L.map g) p = n := by
    rw [hL]
    exact F.rankAtStalk_eq p
  have hRankM (p : PrimeSpectrum S) :
      Module.rankAtStalk (R := S) (MvPolynomial σ S ⧸ M.map g) p = m := by
    rw [hM]
    exact G.rankAtStalk_eq p
  have : Module.Finite R (MvPolynomial σ R ⧸ L) :=
    Module.Finite.of_surjective pL (fun x ↦ ⟨sL x, DFunLike.congr_fun hsL x⟩)
  have : Module.Projective R (MvPolynomial σ R ⧸ L) := Module.Projective.of_split sL pL hsL
  have : Module.Finite R (MvPolynomial σ R ⧸ M) :=
    Module.Finite.of_surjective pM (fun x ↦ ⟨sM x, DFunLike.congr_fun hsM x⟩)
  have : Module.Projective R (MvPolynomial σ R ⧸ M) := Module.Projective.of_split sM pM hsM
  let F' : AffineFamily σ R n := ⟨L, inferInstance, inferInstance,
    rankAtStalk_quotient_of_nil_extension f hf hNil L n hRankL⟩
  let G' : AffineFamily σ R m := ⟨M, inferInstance, inferInstance,
    rankAtStalk_quotient_of_nil_extension f hf hNil M m hRankM⟩
  refine ⟨(F', G'), ⟨AffineFamily.ext hL, AffineFamily.ext hM, hC, AffineFamily.ext hLM⟩, ?_⟩
  rintro ⟨F'', G''⟩ ⟨hF'', hG'', hC'', hH''⟩
  let πR := Ideal.Quotient.mk H.ideal
  have hFib : H.ideal = F''.ideal ⊓ G''.ideal := congrArg AffineFamily.ideal hH''
  let d' : SupportSplit (MvPolynomial σ R ⧸ H.ideal) :=
    ⟨F''.ideal.map πR, G''.ideal.map πR, isCoprime_map πR hC'', by
      rw [← map_inf_of_isCoprime πR hC'', ← hFib, Ideal.map_quotient_self]⟩
  have hd' : d'.map η = dS := by
    apply SupportSplit.ext
    · change (F''.ideal.map πR).map η = F.ideal.map π
      rw [Ideal.map_map, show η.comp πR = π.comp g from rfl, ← Ideal.map_map,
        show F''.ideal.map g = F.ideal from congrArg AffineFamily.ideal hF'']
    · change (G''.ideal.map πR).map η = G.ideal.map π
      rw [Ideal.map_map, show η.comp πR = π.comp g from rfl, ← Ideal.map_map,
        show G''.ideal.map g = G.ideal from congrArg AffineFamily.ideal hG'']
  have hd : d' = dR := hLift.injective (hd'.trans hdR.symm)
  apply Prod.ext
  · apply AffineFamily.ext
    change F''.ideal = dR.left.comap πR
    rw [← hd, show d'.left = F''.ideal.map πR from rfl,
      Ideal.comap_map_of_surjective πR Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      show RingHom.ker πR = H.ideal from Ideal.mk_ker,
      sup_eq_left.mpr (hFib.symm ▸ inf_le_left)]
  · apply AffineFamily.ext
    change G''.ideal = dR.right.comap πR
    rw [← hd, show d'.right = G''.ideal.map πR from rfl,
      Ideal.comap_map_of_surjective πR Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      show RingHom.ker πR = H.ideal from Ideal.mk_ker,
      sup_eq_left.mpr (hFib.symm ▸ inf_le_right)]

end QtSelection.Geometry.AffineFamily
