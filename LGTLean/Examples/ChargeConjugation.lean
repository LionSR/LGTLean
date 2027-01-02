/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactGroupMatter
import LGTLean.Examples.SpecialUnitaryLightFermions
import LGTLean.Models.YangMills.SpecialUnitarySecondOrder
import LGTLean.Models.YangMills.WilsonConjugation
import LGTLean.Realization.ConjugateLink
import LGTLean.Realization.FermionGaussian.ParticleHole
import LGTLean.Reduction.ChargeConjugation

/-!
# Charge conjugation of the Hamiltonian with staggered fermions, untruncated

For a compact matrix group with an endomorphism `θ` that exchanges the representation and its dual,
such as the complex conjugation of `SU(N)`, and one species of fermions at every vertex of any
finite lattice there is a unitary operator `C` on the untruncated Hilbert space with the relations
of `LGT.GaugeSystem.IsChargeConjugation`, for any signs `η_x`
(`LGT.YangMills.MatterSites.exists_isChargeConjugation`). As a bounded operator on `ℓ²` of the
configurations (`LGT.YangMills.IsLinkBasis.exists_chargeConjugation`) it

* commutes with every plaquette term with a real coefficient, and with every hopping term with a
  real coefficient whose ends have opposite signs `η`;
* commutes with the projection onto the states without flux at a link, and maps the gauge
  transformation `θ ∘ g` to `g` for matrices of determinant one, as in `SU(N)`;
* has matrix elements between configurations `y` and `x` only if every link has the same electric
  energy in `x` and `y`, and every vertex with `k` fermions in `y` has `N - k` fermions in `x`; the
  idle factors of the sites do not change.

So `C` does not change the electric energy, nor the energy `w_e` of
`LGTLean/Reduction/SecondOrderHopping.lean`, and it exchanges the two patterns of empty and full
vertices. The hypothesis that the coefficients are real is needed: `C` maps `t_e` to its complex
conjugate.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff
open Matrix (specialUnitaryGroup)
open scoped lp TensorProduct

noncomputable section

namespace LGT

/-! ### One matter site -/

namespace FermionFock

variable {n : Type*} [Fintype n] [LinearOrder n] {G : Type*} [Group G] (D : G →* Matrix n n ℂ)

/-- **The exchange of particles and holes at one site**, with either sign. It is unitary. -/
theorem exists_isParticleHole {η : ℂ} (hη : η * η = 1) :
    ∃ c ∈ basisUnitary (basis n),
      (matter D).IsParticleHole parity c η ((-1) ^ Fintype.card n) := by
  classical
  set L := (Finset.univ : Finset n).toList
  have hL : L.Nodup := Finset.nodup_toList _
  have hlen : L.length = Fintype.card n := by rw [Finset.length_toList, Finset.card_univ]
  have hmem : ∀ a, a ∈ L := fun a ↦ Finset.mem_toList.2 (Finset.mem_univ a)
  have hu : particleHole L ∈ basisUnitary (basis n) := by
    refine ⟨particleHole L.reverse, fun u v ↦ ?_, particleHole_reverse_mul_self L, ?_⟩
    · rw [← fockInner_eq_basisInner]
      exact fockInner_particleHole_left L u v
    · simpa using particleHole_reverse_mul_self L.reverse
  have hp : (parity : Module.End ℂ (Fock n)) ∈ basisUnitary (basis n) :=
    ⟨parity, (isFermionSite_massiveMatter D 0).isAdjoint_string, parity_mul_self, parity_mul_self⟩
  set s : ℂ := (-1) ^ Fintype.card n
  have h1 : ∀ a, particleHole L * c a = (-s) • (cdag a * particleHole L) := fun a ↦ by
    rw [particleHole_mul_c hL, hlen, ite_eq_left (hmem a), neg_mul, smul_neg, neg_smul]
  have h2 : ∀ a, particleHole L * cdag a = (-s) • (c a * particleHole L) := fun a ↦ by
    rw [particleHole_mul_cdag hL, hlen, ite_eq_left (hmem a), neg_mul, smul_neg, neg_smul]
  have h3 : particleHole L * parity = s • (parity * particleHole L) := LinearMap.ext fun v ↦ by
    have h4 := parity_particleHole L v
    rw [hlen] at h4
    have hs : s * s = 1 := by rw [← mul_pow]; simp
    rw [LinearMap.smul_apply, mul_apply_eq_comp, mul_apply_eq_comp, h4, smul_smul, hs, one_smul]
  have hs : s = 1 ∨ s = -1 := neg_one_pow_eq_or ℂ _
  have h0 : (matter D).IsParticleHole parity (particleHole L) (-s) s := ⟨h1, h2, h3⟩
  -- the parity changes the sign
  have h4 : (matter D).IsParticleHole parity (parity * particleHole L) s s := by
    refine ⟨fun a ↦ ?_, fun a ↦ ?_, ?_⟩
    · change parity * particleHole L * c a = s • (cdag a * (parity * particleHole L))
      rw [mul_assoc, h1, mul_smul_comm, ← mul_assoc, parity_anticomm_cdag, neg_mul, smul_neg,
        neg_smul, neg_neg, mul_assoc]
    · change parity * particleHole L * cdag a = s • (c a * (parity * particleHole L))
      rw [mul_assoc, h2, mul_smul_comm, ← mul_assoc, parity_anticomm_c, neg_mul, smul_neg,
        neg_smul, neg_neg, mul_assoc]
    · rw [mul_assoc, h3, mul_smul_comm]
  have h5 : η = s ∨ η = -s := by
    rcases mul_self_eq_one_iff.1 hη with rfl | rfl <;> rcases hs with h | h <;> simp [h]
  rcases h5 with rfl | rfl
  · exact ⟨_, mul_mem hp hu, h4⟩
  · exact ⟨_, hu, h0⟩

variable {D}

/-- A vector that all creation operators annihilate is a multiple of the full state. -/
theorem eq_smul_full {v : Fock n} (h : ∀ a, cdag a v = 0) :
    v = (basis n).repr v Finset.univ • basis n Finset.univ := by
  have h1 : totalNumber n v = (Fintype.card n : ℂ) • v := by
    have h2 : ∀ a, number a v = v := fun a ↦ by
      have h3 := LinearMap.congr_fun (c_cdag_self a) v
      rwa [LinearMap.add_apply, mul_apply_eq_comp, h, map_zero, zero_add] at h3
    rw [totalNumber, LinearMap.sum_apply]
    simp only [h2, Finset.sum_const, Finset.card_univ]
    rw [Nat.cast_smul_eq_nsmul]
  refine (basis n).repr.injective (Finsupp.ext fun s ↦ ?_)
  rw [map_smul, Finsupp.smul_apply, (basis n).repr_self, smul_eq_mul]
  by_cases hs : s = Finset.univ
  · subst hs
    simp
  · rw [Finsupp.single_eq_of_ne (Ne.symm hs |>.symm), mul_zero]
    have h2 := congrArg (fun u ↦ (basis n).repr u s) h1
    simp only [repr_of_diagonal (a := fun s : Finset n ↦ (s.card : ℂ)) totalNumber_basis,
      map_smul, Finsupp.smul_apply, smul_eq_mul] at h2
    by_contra h3
    have h4 : s.card = Fintype.card n := by exact_mod_cast mul_right_cancel₀ h3 h2
    exact hs (Finset.eq_univ_of_card s h4)

/-- **The exchange of particles and holes intertwines the group elements `θ g` and `g`** for a
matrix `D(g)` of determinant one. The determinant is the charge of the full site. -/
theorem _root_.LGT.Matter.IsParticleHole.mul_secondQ {τ c : Module.End ℂ (Fock n)} {η s : ℂ}
    (h : (matter D).IsParticleHole τ c η s) (hη : η ≠ 0) {θ : G →* G}
    (hθ : RepFunctions.IsDualHom D θ) {g : G}
    (hg : (D g).det = 1) : c * secondQ (D (θ g)) = secondQ (D g) * c := by
  have hc : ∀ a, c * cdag a = η • (FermionFock.c a * c) := h.ψdag
  have h0 : D g⁻¹ * D g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have h1 : ∀ a, c * secondQ (D (θ g)) * cdag a =
      (η • ∑ b, D g⁻¹ a b • FermionFock.c b) * (c * secondQ (D (θ g))) := fun a ↦ by
    rw [mul_assoc, secondQ_mul_cdag, ← mul_assoc, Finset.mul_sum, Finset.sum_mul,
      Finset.smul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [mul_smul_comm, hc, hθ.apply, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      smul_comm, mul_assoc]
  have h2 : ∀ a, secondQ (D g) * c * cdag a =
      (η • ∑ b, D g⁻¹ a b • FermionFock.c b) * (secondQ (D g) * c) := fun a ↦ by
    rw [mul_assoc, hc, mul_smul_comm, ← mul_assoc, secondQ_mul_c h0, smul_mul_assoc, mul_assoc]
  refine LinearMap.ext fun v ↦ ?_
  induction v using cdag_induction with
  | h1 =>
    have h3 : ∀ a, cdag a (c 1) = 0 := fun a ↦ by
      have h4 := LinearMap.congr_fun (h.ψ a) 1
      change c (FermionFock.c a 1) = η • cdag a (c 1) at h4
      rw [c_one, map_zero] at h4
      exact (smul_eq_zero.1 h4.symm).resolve_left hη
    rw [mul_apply_eq_comp, mul_apply_eq_comp, secondQ_apply_one, eq_smul_full h3, map_smul,
      secondQ_basis_univ, hg, one_smul]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hsmul r x hx => rw [map_smul, map_smul, hx]
  | hcdag a x hx =>
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, h1, h2, mul_apply_eq_comp _ (c * _),
    mul_apply_eq_comp _ (secondQ (D g) * c), hx]

end FermionFock

namespace YangMills

open RepFunctions GaugeSystem

namespace MatterSites

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ V E : Type*} [LinearOrder V] [DecidableEq E] [Fintype V] [Fintype E]
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {b : Module.Basis κ ℂ (Space D)}
  (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f')

local notation "𝐁" => configBasisL2 (E ⊕ V) (κ × Finset n)

omit [Fintype V] [Fintype E] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] in
/-- The entries of the link variables commute with those of every Wilson line. -/
theorem commute_link_wilsonLine (Λ : Lattice V E)
    (matter : V → Matter D (Module.End ℂ (FermionFock.Fock n))) (e : E) (i j : n) {x y : V}
    (p : Λ.Path x y) (k l : n) :
    Commute ((siteSystem b (FermionFock.basis n) Λ matter).U e i j)
        ((siteSystem b (FermionFock.basis n) Λ matter).wilsonLine p k l) ∧
      Commute ((siteSystem b (FermionFock.basis n) Λ matter).Urev e i j)
        ((siteSystem b (FermionFock.basis n) Λ matter).wilsonLine p k l) := by
  have h1 : ∀ e' (A B : Module.End ℂ (Space D)), Commute A B →
      Commute (linkAlg V b (FermionFock.basis n) e A) (linkAlg V b (FermionFock.basis n) e' B) :=
    fun e' A B h ↦ by
      by_cases he : e = e'
      · subst he
        exact h.map _
      · exact commute_linkAlg b _ he A B
  exact ⟨commute_wilsonLine_of_links _ p
      (fun e' _ a c ↦ ⟨h1 e' _ _ (commute_linkU_linkU i j a c),
        h1 e' _ _ (commute_linkU_linkUrev i j a c)⟩) k l,
    commute_wilsonLine_of_links _ p
      (fun e' _ a c ↦ ⟨h1 e' _ _ (commute_linkU_linkUrev a c i j).symm,
        h1 e' _ _ (commute_linkUrev_linkUrev i j a c)⟩) k l⟩

include hb in
omit [LinearOrder V] [DecidableEq E] [Fintype V] [Fintype E] in
/-- The exchange of the representation and its dual is unitary. -/
theorem dualLink_mem_basisUnitary {θ : G →* G} (h : IsDualHom D θ) (hθ : Continuous θ)
    (hs : Function.Surjective θ) : dualLink h ∈ basisUnitary b := by
  refine ⟨dualLink h, fun f f' ↦ ?_, dualLink_mul_self h, dualLink_mul_self h⟩
  have h1 : dualLink h (dualLink h f') = f' := LinearMap.congr_fun (dualLink_mul_self h) f'
  rw [← hb, ← hb, ← haarInner_dualLink μ hD hU h hθ hs f, h1]

include hb in
/-- **Existence of the charge conjugation** on the untruncated space of the links and the fermions,
for every finite lattice, every order of the vertices and all signs `η_x`. -/
theorem exists_isChargeConjugation (Λ : Lattice V E) {θ : G →* G} (h : IsDualHom D θ)
    (hθ : Continuous θ) (hs : Function.Surjective θ) {η : V → ℂ} (hη : ∀ v, η v * η v = 1) :
    ∃ C ∈ basisUnitary 𝐁,
      (siteSystem b (FermionFock.basis n) Λ fun _ : V ↦ FermionFock.matter D).IsChargeConjugation
        (fun _ ↦ FermionFock.parity) C η ∧
      (∀ e A, Commute (dualLink h) A → Commute C (linkAlg V b (FermionFock.basis n) e A)) ∧
      (∀ o μ₀ s, Commute (idleSign b (FermionFock.basis n) o μ₀ s) C) ∧
      ∀ g : V → G, (∀ v, (D (g v)).det = 1) →
        C * ((siteSystem b (FermionFock.basis n) Λ fun _ : V ↦ FermionFock.matter D).gauge
            fun v ↦ θ (g v)).val =
          ((siteSystem b (FermionFock.basis n) Λ fun _ : V ↦ FermionFock.matter D).gauge g).val *
            C := by
  set S := siteSystem b (FermionFock.basis n) Λ fun _ : V ↦ FermionFock.matter D
  have hs2 : ((-1 : ℂ) ^ Fintype.card n) * (-1) ^ Fintype.card n = 1 := by rw [← mul_pow]; simp
  have h1 : ∀ v : V, ∃ c ∈ basisUnitary (FermionFock.basis n),
      (FermionFock.matter D).IsParticleHole FermionFock.parity c
        (((-1 : ℂ) ^ Fintype.card n) ^ (Finset.univ.filter (· < v)).card * η v)
        ((-1) ^ Fintype.card n) := fun v ↦ FermionFock.exists_isParticleHole D (by
    rw [mul_mul_mul_comm, hη, mul_one, ← mul_pow, hs2, one_pow])
  choose c hc hc' using h1
  refine ⟨S.chargeConj (fun _ ↦ dualLink h) c, mul_mem ?_ ?_,
    S.isChargeConjugation_chargeConj hs2 (fun _ ↦ dualLink_mul_linkU h)
      (fun _ ↦ dualLink_mul_linkUrev h) hc',
    fun e A hA ↦ S.chargeConj_mul_linkEmb c (e := e) hA.eq, fun o μ₀ s ↦ ?_,
    fun g hg ↦ S.chargeConj_mul_gauge (fun e ↦ ?_) fun v ↦ ?_⟩
  · refine Submonoid.noncommProd_mem _ _ _ _ fun e _ ↦ ?_
    obtain ⟨A', h2, h3, h4⟩ := dualLink_mem_basisUnitary μ hb h hθ hs
    refine ⟨linkAlg V b _ e A', isAdjoint_linkAlg e h2, ?_, ?_⟩
    · exact (map_mul (linkAlg V b (FermionFock.basis n) e) _ _).symm.trans (by rw [h3, map_one])
    · exact (map_mul (linkAlg V b (FermionFock.basis n) e) _ _).symm.trans (by rw [h4, map_one])
  · refine Submonoid.noncommProd_mem _ _ _ _ fun v _ ↦ ?_
    obtain ⟨A', h2, h3, h4⟩ := hc v
    refine ⟨matterAlg E b _ v A', isAdjoint_matterAlg v h2, ?_, ?_⟩
    · exact (map_mul (matterAlg E b (FermionFock.basis n) v) _ _).symm.trans
        (by rw [h3, map_one])
    · exact (map_mul (matterAlg E b (FermionFock.basis n) v) _ _).symm.trans
        (by rw [h4, map_one])
  · obtain ⟨h2, h3⟩ := commute_idleSign (V := V) (E := E) (b := b)
      (bm := FermionFock.basis n) o μ₀ s
    exact (Finset.noncommProd_commute _ _ _ _ fun e _ ↦ h2 e _ :
      Commute _ (S.linkProd fun _ ↦ dualLink h)).mul_right
        (Finset.noncommProd_commute _ _ _ _ fun v _ ↦ h3 v _)
  · change dualLink h * (leftHom D (θ (g (Λ.src e))) * rightHom D (θ (g (Λ.dst e)))) =
      leftHom D (g (Λ.src e)) * rightHom D (g (Λ.dst e)) * dualLink h
    rw [← mul_assoc, dualLink_mul_leftHom, mul_assoc, dualLink_mul_rightHom, mul_assoc]
  · refine (hc' v).mul_secondQ (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (by simp))) ?_) h (hg v)
    exact fun h0 ↦ by simpa [h0] using hη v

omit [Fintype E] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
/-- **The matrix elements of a charge conjugation**: the number of fermions at a vertex goes to the
number of holes. -/
theorem card_of_isChargeConjugation {Λ : Lattice V E}
    {C : Module.End ℂ ((E ⊕ V → κ × Finset n) →₀ ℂ)} {η : V → ℂ} (hη : ∀ v, η v * η v = 1)
    (h : (siteSystem b (FermionFock.basis n) Λ fun _ : V ↦
      FermionFock.matter D).IsChargeConjugation (fun _ ↦ FermionFock.parity) C η)
    {x y : E ⊕ V → κ × Finset n} (hxy : (𝐁).repr (C (𝐁 y)) x ≠ 0) (v : V) :
    (x (.inr v)).2.card + (y (.inr v)).2.card = Fintype.card n := by
  set S := siteSystem b (FermionFock.basis n) Λ fun _ : V ↦ FermionFock.matter D
  set n₀ : Module.End ℂ ((E ⊕ V → κ × Finset n) →₀ ℂ) :=
    matterAlg E b (FermionFock.basis n) v (FermionFock.matter D).number
  have h1 : C * n₀ = ((Fintype.card n : ℂ) • 1 - n₀) * C :=
    h.mul_number (fun _ ↦ FermionFock.isJWString_parity D) (fun _ ↦ FermionFock.isCAR D) (hη v)
  have h2 : ∀ k, n₀ (𝐁 k) = ((k (.inr v)).2.card : ℂ) • 𝐁 k := fun k ↦ by
    refine (isFactorAction_siteAction (b.tensorProduct (FermionFock.basis n))
      (Sum.inr v)).apply_of_eigen (A := ((FermionFock.matter D).number).lTensor (Space D))
      (a := fun x ↦ (x.2.card : ℂ)) (fun x ↦ ?_) k
    rw [Module.Basis.tensorProduct_apply, LinearMap.lTensor_tmul,
      show (FermionFock.matter D).number = FermionFock.totalNumber n from rfl,
      FermionFock.totalNumber_basis, TensorProduct.tmul_smul]
  have h3 := congrArg (fun u ↦ (𝐁).repr u x) (LinearMap.congr_fun h1 (𝐁 y))
  simp only [mul_apply_eq_comp, h2, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    one_apply_eq_self, map_sub, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul,
    repr_of_diagonal h2] at h3
  rw [← sub_mul] at h3
  have h4 := mul_right_cancel₀ hxy h3
  have h5 : ((x (.inr v)).2.card : ℂ) + (y (.inr v)).2.card = Fintype.card n := by
    rw [h4]; ring
  exact_mod_cast h5

end MatterSites

open MatterSites

/-- **The charge conjugation of the lattice gauge theory with one species of fermions**, on `ℓ²` of
the configurations of the links and the vertices, without truncation. Let `θ` exchange the
representation and its dual, for example the complex conjugation of `SU(N)`, and let `η` be signs of
the vertices. There is a unitary operator `C` that commutes

* with the plaquette terms for real `β_p`,
* with the hopping terms of the links with real `t_e` and different ends of opposite signs `η`,
* with every bounded operator of a link that commutes with `f ↦ f ∘ θ`, in particular with the
  projection onto the states of a link without flux,

that maps the gauge transformation `θ ∘ g` to `g` if all `D (g v)` have determinant one, so that it
preserves the gauge-invariant states of `SU(N)`, and that has matrix elements from `y` to `x` only
if

* the electric energies of all links agree, and so does every function `u` of the basis of a link
  whose diagonal operator commutes with `f ↦ f ∘ θ`;
* the numbers of fermions at every vertex add up to `N`;
* the signs of the idle factors agree. -/
theorem IsLinkBasis.exists_chargeConjugation {G : Type*} [Group G] {n : Type*} [Fintype n]
    [LinearOrder n] {D : G →* Matrix n n ℂ} {κ V E P ι : Type*} [DecidableEq V]
    [DecidableEq E] [Fintype V] [Fintype E] [Fintype ι] [DecidableEq ι] [TopologicalSpace G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} (hT : IsColourBasis T)
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) {f : κ → ℕ}
    (hL : IsUnitaryLink b f (linkU D) (linkUrev D)) (Λ : Lattice V E) (r : V ↪ ℕ)
    (plaq : P → Σ x : V, Λ.Path x x) {β : P → ℂ} {t : E → ℂ} (hβ : ∀ p, star (β p) = β p)
    (ht : ∀ e, star (t e) = t e) {θ : G →* G} (h : IsDualHom D θ) (hθ : Continuous θ)
    (hs : Function.Surjective θ) {η : V → ℂ} (hη : ∀ v, η v * η v = 1) :
    ∃ C : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n),
      star C * C = 1 ∧ C * star C = 1 ∧
      (∀ p, Commute C (fermionCoupling b (FermionFock.basis n) Λ
        (fun _ : V ↦ FermionFock.matter D) (fun _ ↦ FermionFock.parity) r plaq β t (.inl p))) ∧
      (∀ e, Λ.src e ≠ Λ.dst e → η (Λ.src e) * η (Λ.dst e) = -1 →
        Commute C (fermionCoupling b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D)
          (fun _ ↦ FermionFock.parity) r plaq β t (.inr e))) ∧
      (∀ e A K, Commute (dualLink h) A → IsL2Bounded (configBasisL2 (E ⊕ V) (κ × Finset n))
        (linkAlg V b (FermionFock.basis n) e A) K →
          Commute C (extendL2 (configBasisL2 (E ⊕ V) (κ × Finset n))
            (linkAlg V b (FermionFock.basis n) e A))) ∧
      (∀ e, Commute C (extendL2 (configBasisL2 (E ⊕ V) (κ × Finset n))
        (linkAlg V b (FermionFock.basis n) e (constProj μ hD)))) ∧
      (∀ g : V → G, (∀ v, (D (g v)).det = 1) →
        C * MatterSites.gaugeL2 b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D)
            (fun v ↦ θ (g v)) =
          MatterSites.gaugeL2 b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) g * C) ∧
      ∀ x y, C (ketL2 y) x ≠ 0 → (∀ e, ev (x (.inl e)).1 = ev (y (.inl e)).1) ∧
        (∀ v, (x (.inr v)).2.card + (y (.inr v)).2.card = Fintype.card n) ∧
        (∀ u : κ → ℝ, Commute (dualLink h) (diagonalEnd b fun k ↦ (u k : ℂ)) →
          ∀ e, u (x (.inl e)).1 = u (y (.inl e)).1) ∧
        ∀ o' μ₀ s, idleValue o' μ₀ s x = idleValue o' μ₀ s y := by
  classical
  let _ := rankOrder r
  have hF := MatterLattice.isFermionMatter_fock_lattice (V := V) hU
  obtain ⟨C, ⟨C', hC, h1, h2⟩, h3, h4, hi, hg⟩ :=
    exists_isChargeConjugation μ hb.haarInner_eq Λ h hθ hs hη
  have hCb : IsL2Bounded (configBasisL2 (E ⊕ V) (κ × Finset n)) C 1 :=
    isL2Bounded_of_mem_isometrySubmonoid (hC.mem_isometrySubmonoid h1)
  have hCb' : IsL2Bounded (configBasisL2 (E ⊕ V) (κ × Finset n)) C' 1 :=
    isL2Bounded_of_mem_isometrySubmonoid (hC.symm.mem_isometrySubmonoid h2)
  have hone : extendL2 (configBasisL2 (E ⊕ V) (κ × Finset n)) (1 : Module.End ℂ _) = 1 :=
    extendL2_eq_of_toL2 (C := 1) (fun x ↦ by simp) fun x ↦ rfl
  have hC2 := hC.star_extendL2 hCb hCb'
  refine ⟨extendL2 (configBasisL2 (E ⊕ V) (κ × Finset n)) C, ?_, ?_, fun p ↦ ?_,
    fun e he hηe ↦ ?_, fun e A K hA hK ↦ commute_extendL2 hCb hK (h4 e A hA), fun e ↦ ?_,
    fun g hdet ↦ ?_, fun x y hxy ↦ ?_⟩
  · rw [hC2, ← extendL2_mul zero_le_one hCb' hCb, h1, hone]
  · rw [hC2, ← extendL2_mul zero_le_one hCb hCb', h2, hone]
  · have h5 := hF.isL2Bounded_smul_add (Λ := Λ) (plaq := plaq) hL r (β p) (.inl p)
    refine commute_extendL2 hCb h5 ?_
    have h6 := h3.commute_wilsonLoop_add (commute_link_wilsonLine Λ _) (plaq p).2 (β p)
    rw [smul_add] at h6
    change Commute C (β p • _ + star (β p) • _)
    rw [hβ]
    exact h6
  · have h5 := hF.isL2Bounded_smul_add (Λ := Λ) (plaq := plaq) hL r (t e) (.inr e)
    refine commute_extendL2 hCb h5 ?_
    exact h3.commute_hopTerm hF.string hF.car he (ht e) hηe
  · -- the projection onto the constants is symmetric and idempotent, hence a contraction
    have h5 : HasDefect b (constProj μ hD) (constProj μ hD) := by
      have h6 : IsAdjoint b (constProj μ hD) (constProj μ hD) := fun f f' ↦ by
        rw [← hb.haarInner_eq, ← hb.haarInner_eq, haarInner_constProj]
      refine ⟨h6, 1, fun _ ↦ 1 - constProj μ hD, fun _ ↦ 1 - constProj μ hD, fun _ ↦ ?_, ?_⟩
      · have h7 := IsAdjoint.one.add (h6.smul (-1))
        rwa [star_neg, star_one, neg_one_smul, ← sub_eq_add_neg] at h7
      · rw [Fin.sum_univ_one]
        have h7 : constProj μ hD * constProj μ hD +
            (1 - constProj μ hD) * (1 - constProj μ hD) =
              1 + 2 • (constProj μ hD * constProj μ hD) - 2 • constProj μ hD := by noncomm_ring
        rw [h7, constProj_mul_self, add_sub_cancel_right]
    have h6 : Commute (dualLink h) (constProj μ hD) := LinearMap.ext fun f ↦ by
      change dualLinkHom h (algebraMap ℂ (Space D) _) =
        algebraMap ℂ (Space D) (integral μ hD (dualLink h f))
      rw [AlgHom.commutes, integral_dualLink μ hD h hθ hs]
    exact commute_extendL2 hCb ((h5.map (b' := b.tensorProduct (FermionFock.basis n))
      (Module.End.rTensorAlgHom ℂ (Space D) (FermionFock.Fock n)) fun h ↦ h.rTensor _).map
        (b' := configBasisL2 (E ⊕ V) (κ × Finset n)) (siteAction _ (Sum.inl e))
          (isFactorAction_siteAction _ _).isAdjoint).isL2Bounded (h4 e _ h6)
  · have hl := fun g ↦ (hb.isAdjoint_translations g).1
    have hr := fun g ↦ (hb.isAdjoint_translations g).2
    have h6 := fun g ↦ MatterSites.isL2Bounded_gauge (Λ := Λ) hl hr hF.unitary g
    rw [MatterSites.gaugeL2, MatterSites.gaugeL2, ← extendL2_mul zero_le_one hCb (h6 _),
      ← extendL2_mul zero_le_one (h6 _) hCb, hg g hdet]
  · have h5 : (configBasisL2 (E ⊕ V) (κ × Finset n)).repr
        (C (configBasisL2 (E ⊕ V) (κ × Finset n) y)) x ≠ 0 := by
      rw [← toL2_configBasisL2, extendL2_toL2 hCb] at hxy
      exact hxy
    have hel : ∀ u : κ → ℝ, Commute (dualLink h) (diagonalEnd b fun k ↦ (u k : ℂ)) →
        ∀ e, u (x (.inl e)).1 = u (y (.inl e)).1 := fun u hu e ↦ by
      have h7 : ∀ k, linkAlg V b (FermionFock.basis n) e (diagonalEnd b fun k ↦ (u k : ℂ))
          (configBasisL2 (E ⊕ V) (κ × Finset n) k) =
            (u (k (.inl e)).1 : ℂ) • configBasisL2 (E ⊕ V) (κ × Finset n) k := fun k ↦ by
        refine (isFactorAction_siteAction (b.tensorProduct (FermionFock.basis n))
          (Sum.inl e)).apply_of_eigen (A := (diagonalEnd b fun k ↦ (u k : ℂ)).rTensor _)
          (a := fun x ↦ (u x.1 : ℂ)) (fun x ↦ ?_) k
        rw [Module.Basis.tensorProduct_apply, LinearMap.rTensor_tmul, diagonalEnd_basis,
          TensorProduct.smul_tmul']
      have h8 := elementsIn_of_diagonal h7 (c := 1) (by rw [one_smul, (h4 e _ hu).eq]) x y h5
      exact_mod_cast (h8.trans (one_mul _) : (u (x (.inl e)).1 : ℂ) = u (y (.inl e)).1)
    refine ⟨hel ev ?_, card_of_isChargeConjugation hη h3 h5, hel, fun o' μ₀ s ↦ ?_⟩
    · have h6 : diagonalEnd b (fun k ↦ (ev k : ℂ)) = casimir T :=
        b.ext fun k ↦ by rw [diagonalEnd_basis, hb.casimir_eq]
      rw [h6]
      exact commute_dualLink_casimir h hT
    · exact (elementsIn_of_diagonal (idleSign_basis (b := b) (bm := FermionFock.basis n) o' μ₀ s)
        (c := 1) (by rw [one_smul, (hi o' μ₀ s).eq]) x y h5).trans (one_mul _)

end YangMills

end LGT

end
