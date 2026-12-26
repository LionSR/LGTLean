/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GaugeOrderParameter
import LGTLean.Models.YangMills.FillingGap
import LGTLean.Reduction.RingVacua
import LGTLean.Reduction.TwoVacua

/-!
# The filling of a gapped gauge theory with fermions on a ring

A lattice gauge theory of a compact matrix group with canonical fermions, on a finite lattice with a
periodic direction of length `L`: the links of a set `S` raise a coordinate `c` of the vertices in
`ℤ/L` by one, and the others do not change it. **The cross section is arbitrary, and the links are
not truncated.** Let the Hamiltonian

`H = ∑_e a_e E_e² + ∑_v M_v + ∑_p (β_p tr W_p + h.c.) + ∑_e (t_e ψ†_x U_e ψ_y + h.c.)`

be invariant under a symmetry of the lattice that raises the coordinate by one, and let a central
element `Z` of the gauge group act on a fermion as the scalar `e^{iφ}`.

* `LGT.YangMills.MatterSites.isChargedRing`: such a theory satisfies the conditions of
  `LGTLean/Reduction/RingFilling.lean` with the number of the fermions as the charge. By the Gauss
  law, `e^{-iφn}` for the number `n` of the fermions with one coordinate is, on the gauge-invariant
  states, a product of translations by `Z` of the links that enter and that leave these vertices
  (`LGT.YangMills.MatterSites.twist_step`).
* `LGT.YangMills.IsLinkBasis.exists_norm_exp_card_mul_filling_sub_one_le`: **several vacua.** Let
  `q` orthonormal eigenstates with `Q` fermions have energies in `[E₀, E₀ + δ]`, and let there be a
  gap `Δ > 2 δ` above them on the gauge-invariant states with `Q` fermions **(hypothesis)**. Then
  `|e^{iφqQ/L} - 1| ≤ q! q² C (|E| + |V| + 1) (1 + |φ|) e^{-c L^{1/2}}`.
* `LGT.YangMills.IsLinkBasis.exists_norm_exp_filling_sub_one_le`: **one vacuum.** Let `Ω` be a
  ground state on the gauge-invariant states with `Q` fermions and with the gap `Δ`
  **(hypothesis)**. Then `|e^{iφQ/L} - 1| ≤ C (|E| + |V| + 1) (1 + |φ|) e^{-c L^{1/2}}`.

The constants `C`, `c` do not depend on the lattice, the electric couplings and the masses.

For `SU(N)` with quarks, `φ = 2π/N`, and `Q/(N L)` is the number of baryons for every step. If
`q Q/(N L)` is not an integer, `e^{iφqQ/L}` has a distance of at least `4/(N L)` from one, which
excludes `q` vacua with a gap above them that is uniform in `L`, as long as the size of the lattice
grows at most like a power of `L`. The theorem does not decide between a gap that tends to zero and
another number of vacua, and it does not prove a gap.
-/

open ManyBody MeasureTheory SpectralFilter LGT.FluxTail LGT.LocalCutoff LGT.ProductVacuum
  LGT.UniformTrotter LGT.ChargeEnds
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace FluxTail

variable {X : Type*}

/-- An operator that commutes with all phases of a bounded function commutes with the function. -/
theorem commute_mulOp_of_phase {A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {f : X → ℝ} {C : ℝ}
    (hf : ∀ x, |f x| ≤ C) (h : ∀ t, Commute A (phase f t)) : Commute A (mulOp f C hf) := by
  classical
  have h1 : ∀ y, mulOp f C hf (ketL2 y) = (f y : ℂ) • ketL2 y := fun y ↦
    lp.ext (funext fun x ↦ by
      rw [mulOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ketL2_apply]
      by_cases hx : x = y
      · rw [hx]
      · simp [hx])
  have h2 : ∀ t y, phase f t (ketL2 y) =
      Complex.exp (((-(t * f y) : ℝ) : ℂ) * Complex.I) • ketL2 y := fun t y ↦
    lp.ext (funext fun x ↦ by
      rw [phase_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ketL2_apply]
      by_cases hx : x = y
      · rw [hx]
      · simp [hx])
  refine ext_ketL2_apply fun x y ↦ ?_
  change A (mulOp f C hf (ketL2 y)) x = (f x : ℂ) * A (ketL2 y) x
  rw [h1, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hxy : f x = f y
  · rw [hxy]
  · have h0 : f x - f y ≠ 0 := sub_ne_zero.2 hxy
    have h3 := congrArg (fun B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) ↦ B (ketL2 y) x)
      (h (Real.pi / (f x - f y))).eq
    change A (phase f _ (ketL2 y)) x = phase f _ (A (ketL2 y)) x at h3
    rw [h2, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, phase_apply] at h3
    have h4 : Complex.exp (((-(Real.pi / (f x - f y) * f y) : ℝ) : ℂ) * Complex.I) =
        -Complex.exp (((-(Real.pi / (f x - f y) * f x) : ℝ) : ℂ) * Complex.I) := by
      have h5 : ((-(Real.pi / (f x - f y) * f y) : ℝ) : ℂ) * Complex.I =
          ((-(Real.pi / (f x - f y) * f x) : ℝ) : ℂ) * Complex.I + Real.pi * Complex.I := by
        rw [← add_mul, ← Complex.ofReal_add]
        congr 2
        field_simp
        ring
      rw [h5, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
    rw [h4, neg_mul, neg_eq_iff_add_eq_zero, ← two_mul, ← mul_assoc] at h3
    have h6 := (mul_eq_zero.1 h3).resolve_left
      (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _))
    rw [h6, mul_zero, mul_zero]

end FluxTail

namespace YangMills

open RepFunctions MatterSites MatterLattice GaugeSystem

namespace MatterSites

/-! ### The operators of the center at the boundary of a step -/

section Step

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
  {V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E}
  {matter : V → Matter D (Module.End ℂ Mm)} {τ : V → Module.End ℂ Mm} {par : V → m → ℂ}
  {plaq : P → Σ x : V, Λ.Path x x} {f : κ → ℕ} {β : P → ℂ} {t : E → ℂ} {N : m → ℕ}
  {L : ℕ} {c : V → ZMod L} {S : Finset E} {ω : ℂˣ} {Z : G} {μ₀ : m} {o : κ}

local notation "𝐁" => configBasisL2 (E ⊕ V) (κ × m)

local notation "𝐒" => siteSystem b bm Λ matter

variable (Λ c) in
/-- The coordinate of a site: that of the first vertex for a link. -/
def siteCoord : E ⊕ V → ZMod L := Sum.elim (fun e ↦ c (Λ.src e)) c

variable (κ V E) in
/-- The number of the fermions of a site. -/
def siteNumber (N : m → ℕ) : E ⊕ V → κ × m → ℝ := Sum.elim (fun _ _ ↦ 0) fun _ x ↦ N x.2

/-- The energy of a site. -/
def siteEnergy (ev : κ → ℝ) (a : E → ℝ) (M : V → m → ℝ) : E ⊕ V → κ × m → ℝ :=
  Sum.elim (fun e x ↦ a e * ev x.1) fun v x ↦ M v x.2

omit [DecidableEq V] [DecidableEq E] in
theorem latticeEnergy_eq_sum (ev : κ → ℝ) (a : E → ℝ) (M : V → m → ℝ) :
    latticeEnergy ev a M = fun k : E ⊕ V → κ × m ↦ ∑ s, siteEnergy ev a M s (k s) := by
  funext k
  rw [Fintype.sum_sum_type]
  rfl

variable (Λ c S) in
/-- The element `Z` on the links along the direction that enter the vertices with the coordinate
`x`. -/
def stepLinks (Z : G) (x : ZMod L) (e : E) : G := if e ∈ S ∧ c (Λ.dst e) = x then Z else 1

/-- The unit `e^{-it}`. -/
def expUnit (t : ℝ) : ℂˣ := Units.mk0 (Complex.exp (((-t : ℝ) : ℂ) * Complex.I))
  (Complex.exp_ne_zero _)

theorem norm_expUnit (t : ℝ) : ‖(expUnit t : ℂ)‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem norm_ite_expUnit (p : Prop) [Decidable p] (t : ℝ) :
    ‖((if p then expUnit t else 1 : ℂˣ) : ℂ)‖ = 1 := by
  split_ifs
  exacts [norm_expUnit t, by simp]

variable (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))

include hl

/-- **The phase of the number of the fermions of a set of sites** is a twist. -/
theorem phase_siteNumber (Γ : Finset (E ⊕ V)) (s : ℝ) :
    phase (chargeFn (siteNumber κ V E N) Γ) s =
      twistL2 bm N b Λ matter 1 (fun v ↦ if Sum.inr v ∈ Γ then expUnit s else 1) := by
  refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun k ↦ ?_)
  rw [phase_apply, twistL2, extendL2_apply_of_eigen
    (isL2Bounded_twist hl fun v ↦ norm_ite_expUnit _ s) (twist_one_left_basis _)]
  congr 1
  have h1 : chargeFn (siteNumber κ V E N) Γ k =
      ∑ v, if Sum.inr v ∈ Γ then (N (k (.inr v)).2 : ℝ) else 0 := by
    have h2 : Γ = Finset.univ.filter (· ∈ Γ) := by ext; simp
    rw [chargeFn]
    conv_lhs => rw [h2]
    rw [Finset.sum_filter, Fintype.sum_sum_type]
    simp [siteNumber]
  rw [h1, Finset.mul_sum, ← Finset.sum_neg_distrib, Complex.ofReal_sum, Finset.sum_mul,
    Complex.exp_sum]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  split_ifs with hv
  · rw [expUnit, Units.val_mk0, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  · simp

omit hl in
/-- **The defect condition**: on the gauge-invariant states the phase of the number of the fermions
of a step is a product of the translations by the center at its two boundaries. -/
theorem twist_step (hS : ∀ e ∈ S, c (Λ.dst e) = c (Λ.src e) + 1)
    (hS' : ∀ e ∉ S, c (Λ.dst e) = c (Λ.src e)) (hZ : Z ∈ Subgroup.center G)
    (hcharge : ∀ v, (matter v).charge Z = numberUnit bm N ω) (x : ZMod L) :
    (twist bm N b Λ matter (1 : E → G) (fun v ↦ if c v = x then ω⁻¹ else 1)).val =
      (twist bm N b Λ matter (stepLinks Λ c S Z⁻¹ x) 1).val *
        ((twist bm N b Λ matter (stepLinks Λ c S Z (x + 1)) 1).val *
          ((𝐒).gauge fun v ↦ if c v = x then Z⁻¹ else 1).val) := by
  set γ : V → G := fun v ↦ if c v = x then Z⁻¹ else 1 with hγ
  refine (isSiteProduct_twist _ _).unique ?_
  rw [show twistFactor bm N (1 : E → G) (fun v : V ↦ if c v = x then ω⁻¹ else 1) =
    twistFactor (D := D) bm N (stepLinks Λ c S Z⁻¹ x) 1 *
      (twistFactor (D := D) bm N (stepLinks Λ c S Z (x + 1)) 1 * gaugeFactor Λ matter γ) from ?_]
  · exact (isSiteProduct_twist _ _).mul ((isSiteProduct_twist _ _).mul (isSiteProduct_gauge _))
  funext s
  rcases s with e | v
  · have hγc : ∀ v, γ v ∈ Subgroup.center G := fun v ↦ by
      rw [hγ]
      dsimp only
      split_ifs
      exacts [inv_mem hZ, one_mem _]
    have h1 : stepLinks Λ c S Z⁻¹ x e * (stepLinks Λ c S Z (x + 1) e *
        (γ (Λ.src e) * (γ (Λ.dst e))⁻¹)) = 1 := by
      unfold stepLinks
      rw [hγ]
      by_cases he : e ∈ S
      · have h2 : c (Λ.dst e) = x + 1 ↔ c (Λ.src e) = x := by
          rw [hS e he]
          exact add_left_inj _
        simp only [he, true_and, h2]
        split_ifs <;> simp
      · simp [he, hS' e he]
    change (leftHom D 1).rTensor Mm = (leftHom D (stepLinks Λ c S Z⁻¹ x e)).rTensor Mm *
      ((leftHom D (stepLinks Λ c S Z (x + 1) e)).rTensor Mm *
        (leftHom D (γ (Λ.src e)) * rightHom D (γ (Λ.dst e))).rTensor Mm)
    rw [rightHom_eq_leftHom_inv (hγc _), ← map_mul, ← LinearMap.rTensor_mul, ← map_mul,
      ← LinearMap.rTensor_mul, ← map_mul, h1]
  · have h1 : (matter v).charge (γ v) = numberUnit bm N (if c v = x then ω⁻¹ else 1) := by
      rw [hγ]
      dsimp only
      split_ifs
      · rw [map_inv, hcharge]
        refine inv_eq_of_mul_eq_one_right ?_
        rw [← numberUnit_mul, mul_inv_cancel, numberUnit_one]
      · rw [map_one, numberUnit_one]
    change (numberUnit bm N (if c v = x then ω⁻¹ else 1)).val.lTensor (Space D) =
      (numberUnit bm N 1).val.lTensor (Space D) * ((numberUnit bm N 1).val.lTensor (Space D) *
        ((matter v).charge (γ v)).val.lTensor (Space D))
    rw [h1, numberUnit_one, Units.val_one]
    have h2 : (1 : Module.End ℂ Mm).lTensor (Space D) = 1 := LinearMap.lTensor_id _ _
    rw [h2, one_mul, one_mul]

omit hl in
open Classical in
/-- **The translations of a set of links are even operators on these links.** -/
theorem IsFermionMatter.twistL2_one_right_mem_evenNet [Nonempty κ]
    (hF : IsFermionMatter bm matter τ par) (r : V ↪ ℕ)
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹)) {z : E → G} {Y : Finset (E ⊕ V)}
    (hz : ∀ e, z e ≠ 1 → Sum.inl e ∈ Y) :
    twistL2 bm N b Λ matter z 1 ∈ (evenNet (E := E) κ par μ₀ r).region Y := by
  let _ := rankOrder r
  have h1 : (twist bm N b Λ matter z 1).val = ((𝐒).linkTranslation z).val := by
    have h2 : (𝐒).matterRotation (fun v ↦ numberUnit bm N ((1 : V → ℂˣ) v)) = 1 := by
      refine (Finset.noncommProd_eq_pow_card _ _ _ 1 fun v _ ↦ ?_).trans (one_pow _)
      change Units.map _ (numberUnit bm N 1) = 1
      rw [numberUnit_one, map_one]
    rw [twist, h2, one_mul]
  rw [twistL2]
  refine hF.extendL2_mem_evenNet (b := b) (Λ := Λ) r (Classical.arbitrary κ)
    (isL2Bounded_twist hl fun _ ↦ by simp) ?_ ?_
  · rw [h1]
    refine Finset.noncommProd_induction _ _ _ (fun u : (Module.End ℂ _)ˣ ↦ u.val ∈
      localAlgebra (X := fun _ : E ⊕ V ↦ κ × m) 𝐁 (exchange par (Classical.arbitrary κ) μ₀) Y)
      (fun u v hu hv ↦ by rw [Units.val_mul]; exact mul_mem hu hv) (one_mem _) fun e _ ↦ ?_
    change linkAlg V b bm e (leftHom D (z e)) ∈ _
    by_cases he : z e = 1
    · rw [he, map_one, map_one]
      exact one_mem _
    · exact linkAlg_mem_localAlgebra (hz e he) _
  · rw [h1]
    refine ((𝐒).commute_linkTranslation _ fun e ↦ ?_).symm
    generalize (Finset.univ : Finset V) = I
    induction I using Finset.induction_on with
    | empty => rw [GaugeSystem.jwStringOn_empty]; exact Commute.one_right _
    | insert v I hv ih =>
      rw [Finset.insert_eq, (𝐒).jwStringOn_union τ (Finset.disjoint_singleton_left.mpr hv),
        GaugeSystem.jwStringOn_singleton]
      exact ((𝐒).link_matter_commute e v _ _).mul_right ih

end Step

/-! ### The ring -/

section Ring

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} [Finite m] {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
  {V E P : Type*} [DecidableEq V] [DecidableEq E] [DecidableEq P] [Fintype V] [Fintype E]
  [Fintype P] {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E}
  {matter : V → Matter D (Module.End ℂ Mm)} {τ : V → Module.End ℂ Mm} {par : V → m → ℂ}
  {plaq : P → Σ x : V, Λ.Path x x} {f : κ → ℕ} {β : P → ℂ} {t : E → ℂ} {N : m → ℕ}
  {L : ℕ} [NeZero L] {c : V → ZMod L} {S : Finset E} {ω : ℂˣ} {Z : G} {μ₀ : m} {o : κ}
  {σV : Equiv.Perm V} {σE : Equiv.Perm E} {σP : Equiv.Perm P}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D} {ev : κ → ℝ} {a : E → ℝ}
  {M : V → m → ℝ} {c₀ φ : ℝ}

/-- The plaquettes and the hopping terms as an interaction of even operators. -/
def fermionInteraction [Nonempty κ] (Λ : Lattice V E) (plaq : P → Σ x : V, Λ.Path x x)
    (hF : IsFermionMatter bm matter τ par) (hU : IsUnitaryLink b f (linkU D) (linkUrev D))
    (μ₀ : m) (r : V ↪ ℕ) (β : P → ℂ) (t : E → ℂ) :
    (evenNet (E := E) κ par μ₀ r).Interaction (fermionSites plaq) :=
  ⟨fermionCoupling b bm Λ matter τ r plaq β t, hF.fermionCoupling_mem_evenNet r hU⟩

omit [Finite m] [Fintype V] [Fintype E] [Fintype P] [DecidableEq P] [NeZero L] in
/-- A symmetry of the lattice moves the sites of a term to those of the moved term. -/
theorem fermionSites_symmetry (hσ : IsLatticeSymmetry Λ plaq σV σE σP) (p : P ⊕ E) :
    fermionSites plaq (Equiv.sumCongr σP σE p) =
      (fermionSites plaq p).map (siteEquiv σV σE).toEmbedding := by
  have hlinks : ∀ p, ((plaq p).2.steps.map Prod.fst).toFinset = (plaq p).2.links := fun p ↦ by
    ext e
    rw [List.mem_toFinset]
    refine ⟨fun h ↦ ?_, mem_map_steps_of_mem_links _⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h
    exact Lattice.Path.mem_links_of_mem_steps _ hs
  rcases p with p | e
  · change ((plaq (σP p)).2.links).map _ = ((plaq p).2.links.map _).map _
    rw [← hlinks, ← hlinks, hσ.steps, List.map_map]
    ext s
    simp only [Finset.mem_map, List.mem_toFinset, List.mem_map, Function.Embedding.inl_apply,
      Function.comp_apply, Prod.map_fst]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  · change hopSites Λ (σE e) = (hopSites Λ e).map _
    rw [hopSites, hopSites, hσ.src, hσ.dst, Finset.map_insert, Finset.map_insert,
      Finset.map_singleton]
    rfl

/-- **A gauge theory with fermions on a lattice with a periodic direction is a charged ring.** The
charge is the number of the fermions, and `e^{iφ}` is the scalar by which the central element `Z`
acts on a fermion. -/
theorem isChargedRing [Nonempty κ] (hS : ∀ e ∈ S, c (Λ.dst e) = c (Λ.src e) + 1)
    (hS' : ∀ e ∉ S, c (Λ.dst e) = c (Λ.src e))
    (hplaq : ∀ p, ∃ x, ∀ e ∈ (plaq p).2.links, c (Λ.src e) = x ∨ c (Λ.src e) = x + 1)
    (hF : IsFermionMatter bm matter τ par) (hN : IsNumberedMatter bm matter N)
    (hw : ∀ s x, |siteNumber κ V E N s x| ≤ c₀) (hU : IsUnitaryLink b f (linkU D) (linkUrev D))
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹)) (hT : IsColourBasis T)
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) (hevn : ∀ k, 0 ≤ ev k)
    (hfin : ∀ r, {k | ev k ≤ r}.Finite) (r : V ↪ ℕ)
    (hmass : ∀ v g, Commute ((matter v).charge g).val (diagonalEnd bm fun μ ↦ (M v μ : ℂ)))
    (hσ : IsLatticeSymmetry Λ plaq σV σE σP) (hc : ∀ v, c (σV v) = c v + 1)
    (hσS : ∀ e, σE e ∈ S ↔ e ∈ S) (hm : ∀ v, matter (σV v) = matter v)
    (hτ : ∀ v, τ (σV v) = τ v) (ha : ∀ e, a (σE e) = a e) (hβ : ∀ p, β (σP p) = β p)
    (ht : ∀ e, t (σE e) = t e) (hM : ∀ v, M (σV v) = M v)
    (hω : (ω : ℂ) = Complex.exp (φ * Complex.I)) (hZ : Z ∈ Subgroup.center G)
    (hcharge : ∀ v, (matter v).charge Z = numberUnit bm N ω) :
    IsChargedRing (fermionInteraction Λ plaq hF hU μ₀ r β t) (siteEnergy ev a M) hw
      (physicalSubspace b bm Λ matter o μ₀) (siteCoord Λ c) φ
      (fun x ↦ twistL2 bm N b Λ matter (stepLinks Λ c S Z⁻¹ x) 1)
      (fun x ↦ twistL2 bm N b Λ matter (stepLinks Λ c S Z x) 1)
      (fermionSymmetry b bm Λ matter τ r σV σE) (siteEquiv σV σE) (Equiv.sumCongr σP σE) := by
  classical
  have h1 : ∀ v : V, ‖((1 : V → ℂˣ) v : ℂ)‖ = 1 := fun _ ↦ by simp
  have hcentral : ∀ Z' ∈ Subgroup.center G, ∀ x e, stepLinks Λ c S Z' x e ∈ Subgroup.center G :=
    fun Z' hZ' x e ↦ by
      unfold stepLinks
      split_ifs
      exacts [hZ', one_mem _]
  have hdiag : ∀ {z : E → G} {ζ : V → ℂˣ}, (∀ e, z e ∈ Subgroup.center G) →
      (∀ v, ‖(ζ v : ℂ)‖ = 1) → Commute (physicalSubspace b bm Λ matter o μ₀).starProjection
        (twistL2 bm N b Λ matter z ζ) := fun {z ζ} hz hζ ↦
    commute_starProjection_of_mapsTo
      (fun ψ hψ ↦ twistL2_mem_physicalSubspace hl hζ hr hF.unitary hN hz hψ) fun ψ hψ ↦ by
        rw [star_twistL2 hl hζ]
        refine twistL2_mem_physicalSubspace hl (fun v ↦ ?_) hr hF.unitary hN
          (fun e ↦ inv_mem (hz e)) hψ
        rw [Pi.inv_apply, Units.val_inv_eq_inv_val, norm_inv, hζ, inv_one]
  have hphase : ∀ Γ s, Commute (physicalSubspace b bm Λ matter o μ₀).starProjection
      (phase (chargeFn (siteNumber κ V E N) Γ) s) := fun Γ s ↦ by
    rw [phase_siteNumber (bm := bm) (Λ := Λ) (matter := matter) hl]
    exact hdiag (fun _ ↦ one_mem _) fun _ ↦ norm_ite_expUnit _ s
  have hterm : ∀ p, IsPhysicalOperator b bm Λ matter o μ₀
      (fermionCoupling b bm Λ matter τ r plaq β t p) := fun p ↦
    ⟨fun g ↦ hF.commute_gaugeL2 hU r hl hr g p, fun x ↦ hF.commute_idleSign hU r o μ₀ x p⟩
  have hnorm : ∀ z : E → G, ‖twistL2 bm N b Λ matter z 1‖ ≤ 1 := fun z ↦
    norm_extendL2_le zero_le_one (isL2Bounded_twist hl h1)
  have hwin : ∀ (Z' : G) x e, stepLinks Λ c S Z' x e ≠ 1 →
      (Sum.inl e : E ⊕ V) ∈ window (siteCoord Λ c) x 1 := fun Z' x e he ↦ by
    unfold stepLinks at he
    have h2 : e ∈ S ∧ c (Λ.dst e) = x := by_contra fun h0 ↦ he (ite_eq_right h0)
    rw [mem_window]
    change ringDist (c (Λ.src e)) x ≤ 1
    rw [← h2.2, hS e h2.1, ringDist_comm]
    exact ringDist_add_one _
  have hcoord : ∀ s, siteCoord Λ c (siteEquiv σV σE s) = siteCoord Λ c s + 1 := by
    rintro (e | v)
    · change c (Λ.src (σE e)) = c (Λ.src e) + 1
      rw [hσ.src, hc]
    · exact hc v
  have hchargeFn : ∀ Γ (k : E ⊕ V → κ × m), chargeFn (siteNumber κ V E N) Γ
      (k ∘ siteEquiv σV σE) = chargeFn (siteNumber κ V E N)
        (Γ.map (siteEquiv σV σE).toEmbedding) k := fun Γ k ↦ by
    rw [chargeFn, chargeFn, Finset.sum_map]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rcases s with e | v <;> rfl
  exact
    { isSiteNet := isSiteNet_evenNet par μ₀ r
      isCommutantNet := isCommutantNet_evenNet par μ₀ r
      isOnSite := isOnSite_evenNet par μ₀ r
      exists_step := by
        rintro (p | e)
        · obtain ⟨x, hx⟩ := hplaq p
          refine ⟨x, fun s hs ↦ ?_⟩
          obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 hs
          exact hx e he
        · refine ⟨c (Λ.src e), fun s hs ↦ ?_⟩
          have h2 : s = .inr (Λ.src e) ∨ s = .inl e ∨ s = .inr (Λ.dst e) := by
            simpa [fermionSites, hopSites] using hs
          rcases h2 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inl rfl
          · by_cases he : e ∈ S
            · exact Or.inr (hS e he)
            · exact Or.inl (hS' e he)
      conserved := fun p ↦ UnitaryFlow.current_eq_zero <| commute_mulOp_of_phase _ fun s ↦ by
        rw [phase_siteNumber (bm := bm) (Λ := Λ) (matter := matter) hl]
        simp only [Finset.mem_univ, ite_true]
        have hζ : ∀ _ : V, ‖(expUnit s : ℂ)‖ = 1 := fun _ ↦ norm_expUnit s
        have hW := isL2Bounded_twist (bm := bm) (N := N) (Λ := Λ) (matter := matter)
          (z := (1 : E → G)) hl hζ
        have h2 : twistPhase Λ plaq (fun _ ↦ expUnit s) (1 : E → ℂˣ) p = 1 := by
          rcases p with p | e
          · exact Lattice.Path.holonomy_one _
          · change expUnit s * (expUnit s)⁻¹ * 1 = 1
            rw [mul_inv_cancel, mul_one]
        obtain ⟨h3, h4⟩ := hF.isPhased_twist (b := b) (plaq := plaq) (z := (1 : E → G))
          (ζ := fun _ ↦ expUnit s) (χ := (1 : E → ℂˣ)) hN r (fun e ↦ by
            rw [Pi.one_apply, inv_one, map_one, Pi.one_apply, Units.val_one, one_smul]) p
        rw [h2, Units.val_one] at h3
        rw [h2, inv_one, Units.val_one] at h4
        exact (hF.commute_fermionCoupling hU r hW p h3.commute h4.commute).symm
      commute_term := fun p ↦ (hterm p).commute_starProjection hl hr hF.unitary
      commute_energy := fun s ↦ by
        have h2 := (isPhysicalOperator_phase (b := b) (bm := bm) (Λ := Λ) (matter := matter)
          (o := o) (μ₀ := μ₀) hl hr hF.unitary hT hev a hmass s).commute_starProjection hl hr
            hF.unitary
        rwa [latticeEnergy_eq_sum] at h2
      commute_charge := fun Γ ↦ commute_mulOp_of_phase _ (hphase Γ)
      commute_phase := hphase
      cut_level := fun x ψ hψ ↦ by
        have h2 := cut_latticeEnergy_mem_physicalSubspace hl hr hF.unitary hT hev a hmass x hψ
        rwa [latticeEnergy_eq_sum] at h2
      exists_boxes := by
        have hfin' : ∀ j : ℕ, {x : κ × m | ev x.1 ≤ j}.Finite := fun j ↦
          ((hfin j).prod Set.finite_univ).subset fun x hx ↦ ⟨hx, Set.mem_univ _⟩
        have hbox : ∀ j : ℕ, Set.range (boxConfig fun _ : E ⊕ V ↦ (hfin' j).toFinset) =
            energyBox E V m ev j := fun j ↦ by
          ext k
          constructor
          · rintro ⟨x, rfl⟩ s
            exact (hfin' j).mem_toFinset.1 (x s).property
          · exact fun h ↦ ⟨fun s ↦ ⟨k s, (hfin' j).mem_toFinset.2 (h s)⟩, rfl⟩
        refine ⟨fun j _ ↦ (hfin' j).toFinset, fun j j' hj _ ↦ ?_, fun k ↦ ?_, fun j ψ hψ ↦ ?_⟩
        · exact Set.Finite.toFinset_mono fun x (hx : ev x.1 ≤ j) ↦
            show ev x.1 ≤ j' from hx.trans (by exact_mod_cast hj)
        · obtain ⟨j, hj⟩ := exists_mem_energyBox (m := m) hevn k
          exact ⟨j, fun s ↦ (hfin' j).mem_toFinset.2 (hj s)⟩
        · rw [hbox]
          exact cut_energyBox_mem_physicalSubspace hl hr hF.unitary hT hev j hψ
      defect_mem := fun x ↦ ⟨hF.twistL2_one_right_mem_evenNet r hl (hwin _ x),
        hF.twistL2_one_right_mem_evenNet r hl (hwin _ x)⟩
      defect_norm := fun x ↦ ⟨hnorm _, hnorm _⟩
      defect_mul := fun x ↦ by
        rw [← twistL2_mul hl h1 h1, one_mul, ← twistL2_one (bm := bm) (N := N) (b := b) (Λ := Λ)
          (matter := matter)]
        congr 1
        funext e
        rw [Pi.mul_apply]
        unfold stepLinks
        split_ifs <;> simp
      defect_commute := fun x ↦ ⟨hdiag (hcentral _ (inv_mem hZ) x) h1, hdiag (hcentral _ hZ x) h1⟩
      defect := fun x ψ hψ ↦ by
        have hωu : expUnit φ = ω⁻¹ := Units.ext <| by
          rw [Units.val_inv_eq_inv_val, hω, ← Complex.exp_neg, expUnit, Units.val_mk0]
          congr 1
          push_cast
          ring
        have h2 : (fun v ↦ if (Sum.inr v : E ⊕ V) ∈ arc (siteCoord Λ c) x 1 then expUnit φ else 1) =
            fun v ↦ if c v = x then ω⁻¹ else 1 := funext fun v ↦ by
          rw [hωu]
          have h3 : (Sum.inr v : E ⊕ V) ∈ arc (siteCoord Λ c) x 1 ↔ c v = x := by
            rw [mem_arc, Nat.lt_one_iff, ZMod.val_eq_zero, sub_eq_zero]
            rfl
          simp only [h3]
        rw [phase_siteNumber (bm := bm) (Λ := Λ) (matter := matter) hl, h2]
        have h4 := isL2Bounded_gauge (b := b) (Λ := Λ) (matter := matter) hl hr hF.unitary
          fun v ↦ if c v = x then Z⁻¹ else 1
        have h5 := fun z : E → G ↦ isL2Bounded_twist (bm := bm) (N := N) (Λ := Λ)
          (matter := matter) (z := z) hl h1
        rw [twistL2, twist_step hS hS' hZ hcharge x,
          extendL2_mul zero_le_one (h5 _) ((h5 _).mul zero_le_one h4),
          extendL2_mul zero_le_one (h5 _) h4, mul_apply_eq_comp, mul_apply_eq_comp]
        exact congrArg _ (congrArg _ (hψ.1 _))
      symmetry :=
        { phase_energy := fun s ψ ↦ lp.ext (funext fun k ↦ by
            rw [fermionSymmetry_apply hF, phase_apply, phase_apply, fermionSymmetry_apply hF]
            have h2 := IsLatticeSymmetry.latticeEnergy_comp (ev := ev) (a := a) (M := M) ha hM k
            rw [latticeEnergy_eq_sum] at h2
            replace h2 : ∑ s, siteEnergy ev a M s (k (siteEquiv σV σE s)) =
              ∑ s, siteEnergy ev a M s (k s) := h2
            simp only [Function.comp_apply]
            rw [h2]
            ring)
          term := fun p ψ ↦ hσ.fermionSymmetry_fermionCoupling hm hτ r hF hU hβ ht p ψ
          charge := fun Γ ψ ↦ lp.ext (funext fun k ↦ by
            rw [fermionSymmetry_apply hF, chargeOp_apply, chargeOp_apply,
              fermionSymmetry_apply hF, hchargeFn]
            ring)
          phase_charge := fun Γ s ψ ↦ lp.ext (funext fun k ↦ by
            rw [fermionSymmetry_apply hF, phase_apply, phase_apply, fermionSymmetry_apply hF,
              hchargeFn]
            ring) }
      norm_symmetry := fun ψ ↦ (norm_reorderL2 hF _ _ _).trans (norm_relabelL2 _ ψ)
      coordinate := hcoord
      support := fermionSites_symmetry hσ
      symmetry_defect := fun x ψ ↦ by
        rw [fermionSymmetry_twistL2 hF hl r h1]
        have h2 : stepLinks Λ c S Z⁻¹ x ∘ σE.symm = stepLinks Λ c S Z⁻¹ (x + 1) := funext fun e ↦ by
          have h3 : σE.symm e ∈ S ↔ e ∈ S := by rw [← hσS, Equiv.apply_symm_apply]
          have h4 : c (Λ.dst e) = c (Λ.dst (σE.symm e)) + 1 := by
            rw [← hc, ← hσ.dst, Equiv.apply_symm_apply]
          simp only [Function.comp_apply, stepLinks, h3, h4, add_left_inj]
        rw [h2]
        rfl }

end Ring

end MatterSites

/-! ### The theorem -/

section Theorem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} [Finite m] {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] [TopologicalSpace G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] {ι : Type*}
  [Fintype ι] [DecidableEq ι] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure] {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
  {T : ι → lieAlgebra D} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {cE : ℝ}

/-- **Several vacua of a gauge theory on a ring, in every dimension and without a cutoff.** For all
`s > 0`, `β₀` and `k` there are `C` and `c > 0` with the following property. On a finite lattice let
the links of `S` raise the coordinate `x_v ∈ ℤ/L` of the vertices by one and let the others not
change it; let the links of a plaquette begin at two neighbouring coordinates. Let every term have
at most `k` links and vertices, let at most `k` terms contain a given one, and let
`|β_p|, |t_e| ≤ β₀`. Let a symmetry of the lattice, of the matter and of the couplings raise the
coordinate by one. Let the central element `Z` act on a fermion as the scalar `e^{iφ}`.

Let `Ψ_i`, `i ∈ I`, be `q = |I|` orthonormal eigenstates among the gauge-invariant states with `Q`
fermions, with energies in `[E₀, E₀ + δ]`, and let **(hypothesis)** the other gauge-invariant states
with `Q` fermions have energies of at least `E₀ + Δ`, `2 δ + 2 s < Δ`. Then

`|e^{iφqQ/L} - 1| ≤ q! q² C (|E| + |V| + 1) (1 + |φ|) e^{-c L^α}`,

with the exponent `α = 1/2` of the filter. The constants do not depend on `q`, the lattice, the
order `r` of the vertices, the electric couplings and the masses. -/
theorem IsLinkBasis.exists_norm_exp_card_mul_filling_sub_one_le
    (hb : IsLinkBasis μ hD hU T b ev o cE) (hcE : 0 < cE) (hT : IsColourBasis T)
    (bm : Module.Basis m ℂ Mm) (μ₀ : m) (N : m → ℕ) (k : ℕ) {β₀ s : ℝ} (hβ₀ : 0 ≤ β₀)
    (hs : 0 < s) :
    ∃ C c' : ℝ, 0 ≤ C ∧ 0 < c' ∧ ∀ {V E Pq I : Type*} [Fintype V] [DecidableEq V] [Fintype E]
      [DecidableEq E] [Fintype Pq] [Fintype I] [Nonempty I] {Λ : Lattice V E}
      {pl : Pq → Σ x : V, Λ.Path x x}
      {matter : V → Matter D (Module.End ℂ Mm)} {a : E → ℝ} {β : Pq → ℂ} {t : E → ℂ}
      {M : V → m → ℝ} {a₀ a₁ M₁ : ℝ} {τ : V → Module.End ℂ Mm} {q : V → m → ℂ} {L : ℕ} [NeZero L]
      {c : V → ZMod L} {S : Finset E} {σV : Equiv.Perm V} {σE : Equiv.Perm E}
      {σP : Equiv.Perm Pq} {Z : G} {ω : ℂˣ} {φ : ℝ} {Q : ℕ}
      {Ψ : I → ConfigL2 (E ⊕ V) (κ × m)} {En : I → ℝ} {E₀ δ Δ : ℝ}, 2 * δ + 2 * s < Δ →
      IsBoundedLatticeMatter bm matter a β t M a₀ a₁ β₀ M₁ → IsFermionMatter bm matter τ q →
      IsNumberedMatter bm matter N → (∀ p, (fermionSites pl p).card ≤ k) →
      (∀ s, (Finset.univ.filter fun p ↦ s ∈ fermionSites pl p).card ≤ k) →
      (∀ e ∈ S, c (Λ.dst e) = c (Λ.src e) + 1) → (∀ e ∉ S, c (Λ.dst e) = c (Λ.src e)) →
      (∀ p, ∃ x, ∀ e ∈ (pl p).2.links, c (Λ.src e) = x ∨ c (Λ.src e) = x + 1) →
      IsLatticeSymmetry Λ pl σV σE σP → (∀ v, c (σV v) = c v + 1) → (∀ e, σE e ∈ S ↔ e ∈ S) →
      (∀ v, matter (σV v) = matter v) → (∀ v, τ (σV v) = τ v) → (∀ e, a (σE e) = a e) →
      (∀ p, β (σP p) = β p) → (∀ e, t (σE e) = t e) → (∀ v, M (σV v) = M v) →
      Z ∈ Subgroup.center G → (ω : ℂ) = Complex.exp (φ * Complex.I) →
      (∀ v, (matter v).charge Z = numberUnit bm N ω) → ∀ r : V ↪ ℕ,
      IsGappedGroundSpaceOn (physicalSubspace b bm Λ matter o μ₀ ⊓ numberSubspace κ V E N Q)
        (latticeEnergy ev a M) (∑ p, fermionCoupling b bm Λ matter τ r pl β t p) Ψ En E₀ δ Δ →
        ‖Complex.exp ((φ * (Fintype.card I * Q / L : ℝ) : ℝ) * Complex.I) - 1‖ ≤
          (Fintype.card I).factorial * (Fintype.card I : ℝ) ^ 2 *
            (C * (Fintype.card (E ⊕ V) + 1) * (1 + |φ|)) *
              Real.exp (-(c' * (L : ℝ) ^ kernelExponent 1)) := by
  classical
  have hl (g) := (hb.isAdjoint_translations g).1
  have hr (g) := (hb.isAdjoint_translations g).2
  have _ : Nonempty κ := ⟨o⟩
  have hevn := hb.ev_nonneg hcE
  obtain ⟨C₀, hC₀, hCD⟩ := exists_coeff_mem_casimirCutoff hb.casimir_eq
  have hf := isUnitaryLink_linkU hD hU μ hT hb.haarInner_eq hC₀ hb.casimir_eq hCD
  set v : ℝ := 2 * β₀ * Fintype.card n with hv
  have hv0 : 0 ≤ v := by positivity
  obtain ⟨B, hB⟩ := (Set.finite_range N).bddAbove
  obtain ⟨C, c', hC, hc', H⟩ := exists_norm_exp_sum_meanCharge_sub_one_le (c₀ := (B : ℝ)) k k hv0
    hs (Nat.cast_nonneg B)
  refine ⟨C, c', hC, hc', ?_⟩
  intro V E Pq I _ _ _ _ _ _ _ Λ pl matter a β t M a₀ a₁ M₁ τ q L _ c S σV σE σP Z ω φ Q Ψ En E₀ δ
    Δ hsΔ h hF hN hk hk' hS hS' hplaq hσ hc hσS hm hτ ha hβ ht hM hZ hω hcharge r hΨ
  have hw : ∀ s x, |siteNumber κ V E N s x| ≤ (B : ℝ) := by
    rintro (e | v) x
    · simp [siteNumber]
    · change |(N x.2 : ℝ)| ≤ B
      rw [Nat.abs_cast]
      exact_mod_cast hB ⟨_, rfl⟩
  have hring := isChargedRing (o := o) (μ₀ := μ₀) (b := b) (plaq := pl) hS hS' hplaq hF hN hw hf hl
    hr hT hb.casimir_eq hevn hb.finite r h.mass_invariant hσ hc hσS hm hτ ha hβ ht hM hω hZ hcharge
  -- the operators at the boundaries conserve the number of the fermions
  have h1 : ∀ v : V, ‖((1 : V → ℂˣ) v : ℂ)‖ = 1 := fun _ ↦ by simp
  have htw : ∀ z : E → G, Commute (chargeOp hw Finset.univ) (twistL2 bm N b Λ matter z 1) :=
    fun z ↦ (commute_mulOp_of_phase _ fun x ↦ by
      rw [phase_siteNumber (bm := bm) (Λ := Λ) (matter := matter) hl]
      have h2 : ∀ v : V, ‖((if (Sum.inr v : E ⊕ V) ∈ (Finset.univ : Finset (E ⊕ V)) then expUnit x
          else 1 : ℂˣ) : ℂ)‖ = 1 := fun v ↦ norm_ite_expUnit _ x
      rw [Commute, SemiconjBy, ← twistL2_mul hl h1 h2, ← twistL2_mul hl h2 h1, one_mul, mul_one,
        one_mul, mul_one]).symm
  have hring' := hring.inf_charge (Q : ℝ) fun x ↦ ⟨htw _, htw _⟩
  have hspace : numberSubspace κ V E N Q = chargeSpace hw (Q : ℝ) := by
    ext ψ
    have h2 : ∀ x : E ⊕ V → κ × m, chargeFn (siteNumber κ V E N) Finset.univ x =
        totalNumber N x := fun x ↦ by
      rw [chargeFn, Fintype.sum_sum_type]
      simp [siteNumber, totalNumber]
    rw [mem_chargeSpace]
    constructor
    · intro hψ
      refine lp.ext (funext fun x ↦ ?_)
      rw [chargeOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, h2]
      by_cases hx : totalNumber N x = Q
      · rw [hx]
      · rw [hψ x hx, mul_zero, mul_zero]
    · intro hψ x hx
      have h3 := congrArg (fun φ : ConfigL2 (E ⊕ V) (κ × m) ↦ φ x) hψ
      simp only [chargeOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, h2] at h3
      refine (mul_eq_mul_right_iff.1 h3).resolve_left fun h4 ↦ hx ?_
      exact_mod_cast h4
  set Φ := fermionInteraction Λ pl hF hf μ₀ r β t with hΦdef
  have hnorm (i) : ‖Φ.term i‖ ≤ v := by
    refine (norm_extendL2_le (by positivity) (hF.isL2Bounded_smul_add hf r _ i)).trans ?_
    have h1 := IsFermionMatter.norm_coupling_le (β := β) (t := t) h.plaquette_le h.hopping_le i
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 zero_le_two) (Nat.cast_nonneg _)
  have hΦ : Φ.IsUniform k k v :=
    { isSelfAdjoint_term := fun i ↦ hF.isSelfAdjoint hf r i
      bound_nonneg := hv0
      norm_term_le := hnorm
      finite_setOf_mem := fun _ ↦ Set.toFinite _
      ncard_le := fun x ↦ by
        rw [Set.ncard_eq_toFinset_card']
        refine le_trans (le_of_eq ?_) (hk' x)
        congr 1
        ext i
        simp
      card_le := hk }
  -- the translation preserves the space of the vacua
  have hbox : ∀ j, ∀ ψ ∈ physicalSubspace b bm Λ matter o μ₀ ⊓ numberSubspace κ V E N Q,
      cut (energyBox E V m ev j) ψ ∈
        physicalSubspace b bm Λ matter o μ₀ ⊓ numberSubspace κ V E N Q := fun j ψ hψ ↦
    ⟨cut_energyBox_mem_physicalSubspace hl hr hF.unitary hT hb.casimir_eq j hψ.1, fun x hx ↦ by
      by_cases hxB : x ∈ energyBox E V m ev j
      · rw [cut_apply_of_mem hxB, hψ.2 x hx]
      · rw [cut_apply_of_notMem hxB]⟩
  have hδ : 0 ≤ δ := by
    obtain ⟨i⟩ := ‹Nonempty I›
    linarith [hΨ.le_energy i, hΨ.energy_le i]
  have hUΨ : ∀ i, fermionSymmetry b bm Λ matter τ r σV σE (Ψ i) ∈
      Submodule.span ℂ (Set.range Ψ) := fun i ↦ by
    refine hΨ.mem_span_of_eigen (finite_energyBox hb.finite) monotone_energyBox
      (exists_mem_energyBox hevn) hbox (E₁ := En i)
      ⟨reorderL2_mem_physicalSubspace hF hl hr _ _
        (hσ.relabelL2_mem_physicalSubspace hm hl hr hF.unitary (hΨ.mem i).1),
        fermionSymmetry_mem_numberSubspace hF r (hΨ.mem i).2⟩
      (by linarith [hΨ.energy_le i]) fun x ↦ ?_
    have h2 := preservesEnergy_fermionSymmetry (b := b) (Λ := Λ) hF (ev := ev) ha hM r (Ψ i)
      ((En i : ℂ) • Ψ i - (∑ p, fermionCoupling b bm Λ matter τ r pl β t p) (Ψ i)) (fun x ↦ by
        have h3 := hΨ.eigen i x
        change (En i : ℂ) * Ψ i x - _ = _
        linear_combination -h3) x
    rw [map_sub, map_smul, hσ.fermionSymmetry_sum hm hτ r hF hf hβ ht] at h2
    change (En i : ℂ) * _ - _ = _ at h2
    linear_combination -h2
  -- the mean number of the fermions
  have hmean : ∀ i, meanCharge (siteNumber κ V E N) (Ψ i) Finset.univ = Q := fun i ↦ by
    have h2 := inner_chargeOp hw (Ψ i) Finset.univ
    rw [mem_chargeSpace.1 (hspace ▸ (hΨ.mem i).2), inner_smul_right, inner_self_eq_norm_sq_to_K,
      hΨ.orthonormal.1 i] at h2
    have h3 : ((Q : ℝ) : ℂ) = meanCharge (siteNumber κ V E N) (Ψ i) Finset.univ := by
      rw [← h2]
      simp
    exact (Complex.ofReal_injective h3).symm
  rw [latticeEnergy_eq_sum, hspace] at hΨ
  have hmain := H hΦ hsΔ hring' hΨ hUΨ
  rw [Finset.sum_congr rfl fun i _ ↦ hmean i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    at hmain
  refine le_trans (le_of_eq ?_) hmain
  rw [← Complex.norm_conj (Complex.exp _ - 1), map_sub, map_one, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  congr 3
  push_cast
  ring

/-- **The filling of a gapped gauge theory on a ring, in every dimension and without a cutoff.** For
all `Δ > 0`, `β₀` and `k` there are `C` and `c > 0` with the following property. On a finite lattice
let the links of `S` raise the coordinate `x_v ∈ ℤ/L` of the vertices by one and let the others not
change it; let the links of a plaquette begin at two neighbouring coordinates. Let every term have
at most `k` links and vertices, let at most `k` terms contain a given one, and let
`|β_p|, |t_e| ≤ β₀`. Let a symmetry of the lattice, of the matter and of the couplings raise the
coordinate by one. Let the central element `Z` act on a fermion as the scalar `e^{iφ}`. Let `Ω` be a
normalized gauge-invariant ground state with `Q` fermions and with **(hypothesis)** the gap `Δ` on
the gauge-invariant states. Then

`|e^{iφQ/L} - 1| ≤ C (|E| + |V| + 1) (1 + |φ|) e^{-c L^α}`,

with the exponent `α = 1/2` of the filter. The constants do not depend on the lattice, the order `r`
of the vertices, the electric couplings and the masses. -/
theorem IsLinkBasis.exists_norm_exp_filling_sub_one_le (hb : IsLinkBasis μ hD hU T b ev o cE)
    (hcE : 0 < cE) (hT : IsColourBasis T) (bm : Module.Basis m ℂ Mm) (μ₀ : m) (N : m → ℕ)
    (k : ℕ) {β₀ Δ : ℝ} (hβ₀ : 0 ≤ β₀) (hΔ : 0 < Δ) :
    ∃ C c' : ℝ, 0 ≤ C ∧ 0 < c' ∧ ∀ {V E Pq : Type*} [Fintype V] [DecidableEq V] [Fintype E]
      [DecidableEq E] [Fintype Pq] {Λ : Lattice V E} {pl : Pq → Σ x : V, Λ.Path x x}
      {matter : V → Matter D (Module.End ℂ Mm)} {a : E → ℝ} {β : Pq → ℂ} {t : E → ℂ}
      {M : V → m → ℝ} {a₀ a₁ M₁ : ℝ} {τ : V → Module.End ℂ Mm} {q : V → m → ℂ} {L : ℕ} [NeZero L]
      {c : V → ZMod L} {S : Finset E} {σV : Equiv.Perm V} {σE : Equiv.Perm E}
      {σP : Equiv.Perm Pq} {Z : G} {ω : ℂˣ} {φ : ℝ} {Q : ℕ}
      {Ω : ConfigL2 (E ⊕ V) (κ × m)} {E₀ : ℝ},
      IsBoundedLatticeMatter bm matter a β t M a₀ a₁ β₀ M₁ → IsFermionMatter bm matter τ q →
      IsNumberedMatter bm matter N → (∀ p, (fermionSites pl p).card ≤ k) →
      (∀ s, (Finset.univ.filter fun p ↦ s ∈ fermionSites pl p).card ≤ k) →
      (∀ e ∈ S, c (Λ.dst e) = c (Λ.src e) + 1) → (∀ e ∉ S, c (Λ.dst e) = c (Λ.src e)) →
      (∀ p, ∃ x, ∀ e ∈ (pl p).2.links, c (Λ.src e) = x ∨ c (Λ.src e) = x + 1) →
      IsLatticeSymmetry Λ pl σV σE σP → (∀ v, c (σV v) = c v + 1) → (∀ e, σE e ∈ S ↔ e ∈ S) →
      (∀ v, matter (σV v) = matter v) → (∀ v, τ (σV v) = τ v) → (∀ e, a (σE e) = a e) →
      (∀ p, β (σP p) = β p) → (∀ e, t (σE e) = t e) → (∀ v, M (σV v) = M v) →
      Z ∈ Subgroup.center G → (ω : ℂ) = Complex.exp (φ * Complex.I) →
      (∀ v, (matter v).charge Z = numberUnit bm N ω) → ∀ r : V ↪ ℕ,
      IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀) (latticeEnergy ev a M)
        (∑ p, fermionCoupling b bm Λ matter τ r pl β t p) Ω E₀ Δ →
      Ω ∈ numberSubspace κ V E N Q →
        ‖Complex.exp ((φ * (Q / L : ℝ) : ℝ) * Complex.I) - 1‖ ≤
          C * (Fintype.card (E ⊕ V) + 1) * (1 + |φ|) *
            Real.exp (-(c' * (L : ℝ) ^ kernelExponent 1)) := by
  obtain ⟨C, c', hC, hc', H⟩ := hb.exists_norm_exp_card_mul_filling_sub_one_le hcE hT bm μ₀ N k hβ₀
    (by positivity : 0 < Δ / 4)
  refine ⟨C, c', hC, hc', ?_⟩
  intro V E Pq _ _ _ _ _ Λ pl matter a β t M a₀ a₁ M₁ τ q L _ c S σV σE σP Z ω φ Q Ω E₀ h hF hN hk
    hk' hS hS' hplaq hσ hc hσS hm hτ ha hβ ht hM hZ hω hcharge r hΩ hQ
  have h1 := H (I := Unit) (by linarith : 2 * (0 : ℝ) + 2 * (Δ / 4) < Δ) h hF hN hk hk' hS hS' hplaq
    hσ hc hσS hm hτ ha hβ ht hM hZ hω hcharge r (hΩ.inf_numberSubspace hQ).isGappedGroundSpaceOn
  simpa using h1

end Theorem

end YangMills

end LGT

end
