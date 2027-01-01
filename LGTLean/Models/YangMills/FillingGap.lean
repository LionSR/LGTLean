/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.CenterLines
import LGTLean.Models.YangMills.TwistOperator

/-!
# The gap of a gauge theory with fermions on a ring at fractional filling

A lattice gauge theory with fermions on a finite lattice with a periodic direction of length `L`:
every vertex `v` has a coordinate `c v` in `ℤ/L`, which a set of links, those along the direction,
raises by one and the other links do not change, and no plaquette winds around the direction
(`LGT.YangMills.MatterSites.IsRingDirection`). Let the Hamiltonian be invariant under a symmetry of
the lattice that shifts the coordinate by one, and let a central element `Z` of the gauge group act
on the `N`-component quarks as a scalar `ω` of modulus one.

**The twist** by a phase `q` with `q^L = ω` is the product of `q^{c(v) n_v}` over the vertices,
together with the translations by `Z` of the links that cross from the coordinate `L - 1` to `0`.
Every hopping term along the direction gets the phase `q⁻¹`
(`LGT.YangMills.MatterSites.IsRingDirection.twistPhase_eq`): the translations of the links at the
boundary compensate the phase `ω` there. Without the links the phase would have to satisfy
`q^L = 1`, so that the twist per link would be `2π/L`; with the center `ℤ_N` it is `2π/(N L)`, and
the condition on the filling is one on the number of baryons, not of quarks.

**The translation** changes the twist by a gauge transformation and by `q^{-n}`, where `n` is the
number of the quarks (`LGT.YangMills.MatterSites.IsRingDirection.twist_translate`). So for `q^n ≠ 1`
the twisted ground state is orthogonal to the ground state, and

`Δ ≤ ‖q - 1‖² N t₀ A`

(`LGT.YangMills.MatterSites.IsRingDirection.gap_le`), for `A` links along the direction with
hopping amplitudes of at most `t₀`, for the gap `Δ` on the physical states with a fixed number of
quarks. The bound does not contain the electric and the magnetic couplings and the on-site energies.

**The filling** (`LGT.YangMills.MatterSites.IsRingDirection.gap_le_of_not_dvd`). For
`ω = e^{2πi/N}` and `q = e^{2πi/(N L)}` the condition is that `n/(N L)`, the number of baryons for
every step of the ring, is not an integer, and `Δ ≤ 4 π² t₀ A / (N L²)`. For a ring of a fixed cross
section `A/L` the gap is `O(1/L)`. For a number of links in the cross section that grows like
`L^{D-1}` the bound is empty for `D ≥ 2`.

A ground state with a gap on all physical states has a definite number of fermions
(`LGT.YangMills.MatterSites.exists_mem_numberSubspace`), and is a ground state with the same gap on
the physical states with that number.

This is the argument of Lieb, Schultz and Mattis with the center of the gauge group. The gap is that
above one ground state: the theorem does not say whether the ground states of long rings are
gapless or degenerate.
-/

open ManyBody Matrix LGT.LocalCutoff LGT.FluxTail
open scoped InnerProductSpace TensorProduct lp

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem MatterLattice

/-! ### Phases on a ring -/

/-- The powers `q^x` of the coordinates `x = 0, …, L - 1` on a ring: a step multiplies by `q`, with
the correction `q^L` at the boundary. -/
theorem pow_val_add_one {H : Type*} [Group H] {L : ℕ} [NeZero L] {q ω : H} (hq : q ^ L = ω)
    (x : ZMod L) : q ^ (x + 1).val * (if x + 1 = 0 then ω else 1) = q ^ x.val * q := by
  have h1 : x + 1 = ((x.val + 1 : ℕ) : ZMod L) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
  rcases Nat.lt_or_ge (x.val + 1) L with h2 | h2
  · have h3 : (x + 1).val = x.val + 1 := by rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt h2]
    have h4 : x + 1 ≠ 0 := fun h0 ↦ by
      rw [h0, ZMod.val_zero] at h3
      omega
    rw [h3, ite_eq_right h4, mul_one, pow_succ]
  · have h3 : x.val + 1 = L := le_antisymm (ZMod.val_lt x) h2
    have h4 : x + 1 = 0 := by rw [h1, h3, ZMod.natCast_self]
    rw [h4, ite_eq_left rfl, ZMod.val_zero, pow_zero, one_mul, ← pow_succ, h3, hq]

theorem norm_units_pow {q : ℂˣ} (hq : ‖(q : ℂ)‖ = 1) (j : ℕ) : ‖((q ^ j : ℂˣ) : ℂ)‖ = 1 := by
  rw [Units.val_pow_eq_pow_val, norm_pow, hq, one_pow]

/-- `q + q⁻¹ - 2 = -|q - 1|²` for a phase `q`. -/
theorem norm_add_inv_sub_two {q : ℂˣ} (hq : ‖(q : ℂ)‖ = 1) :
    ‖(q : ℂ) + ((q⁻¹ : ℂˣ) : ℂ) - 2‖ = ‖(q : ℂ) - 1‖ ^ 2 := by
  have h1 : (q : ℂ) + ((q⁻¹ : ℂˣ) : ℂ) - 2 = ((q : ℂ) - 1) ^ 2 * ((q⁻¹ : ℂˣ) : ℂ) := by
    have h2 : (q : ℂ) * ((q⁻¹ : ℂˣ) : ℂ) = 1 := Units.mul_inv q
    linear_combination (2 - (q : ℂ)) * h2
  rw [h1, norm_mul, norm_pow, Units.val_inv_eq_inv_val, norm_inv, hq, inv_one, mul_one]

/-! ### Lattices with a periodic direction -/

section Ring

variable {V E P : Type*} {Λ : Lattice V E} {L : ℕ} [DecidableEq E]

/-- The links that cross from the coordinate `L - 1` to the coordinate `0`. -/
def crossing (Λ : Lattice V E) (c : V → ZMod L) (S : Finset E) : Finset E :=
  S.filter fun e ↦ c (Λ.dst e) = 0

/-- **A periodic direction of a lattice**: a coordinate `c` of the vertices in `ℤ/L`, which the
links of `S` raise by one and the others do not change, such that no plaquette winds around the
direction: it crosses from `L - 1` to `0` as often as backwards. -/
structure IsRingDirection (Λ : Lattice V E) (plaq : P → Σ x : V, Λ.Path x x) (c : V → ZMod L)
    (S : Finset E) : Prop where
  along : ∀ e ∈ S, c (Λ.dst e) = c (Λ.src e) + 1
  transverse : ∀ e ∉ S, c (Λ.dst e) = c (Λ.src e)
  plaquette : ∀ (ω : ℂˣ) (p : P),
    (plaq p).2.holonomy (fun e ↦ if e ∈ crossing Λ c S then ω else 1) = 1

end Ring

namespace IsRingDirection

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
  {V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E}
  {matter : V → Matter D (Module.End ℂ Mm)} {τ : V → Module.End ℂ Mm} {par : V → m → ℂ}
  {plaq : P → Σ x : V, Λ.Path x x} {f : κ → ℕ} {β : P → ℂ} {t : E → ℂ} {N : m → ℕ}
  {L : ℕ} [NeZero L] {c : V → ZMod L} {S : Finset E} (h : IsRingDirection Λ plaq c S)
  {q ω : ℂˣ} {Z : G}

local notation "𝐁" => configBasisL2 (E ⊕ V) (κ × m)

local notation "𝐒" => siteSystem b bm Λ matter

variable (Λ c S Z) in
/-- The translations of the links in the twist: `Z` on the links that cross the boundary. -/
def twistLinks (e : E) : G := if e ∈ crossing Λ c S then Z else 1

variable (c q) in
/-- The phases of the vertices in the twist. -/
def twistVertices (v : V) : ℂˣ := q ^ (c v).val

include h

omit [DecidableEq V] [Fintype V] [Fintype E] in
/-- **The phases of the terms under the twist**: `q⁻¹` for the hopping terms along the direction,
one for all other terms. -/
theorem twistPhase_eq (hq : q ^ L = ω) (p : P ⊕ E) :
    twistPhase Λ plaq (twistVertices c q) (fun e ↦ if e ∈ crossing Λ c S then ω⁻¹ else 1) p =
      Sum.elim (fun _ ↦ 1) (fun e ↦ if e ∈ S then q⁻¹ else 1) p := by
  rcases p with p | e
  · exact h.plaquette ω⁻¹ p
  · by_cases he : e ∈ S
    · rw [Sum.elim_inr, ite_eq_left he]
      have h1 := pow_val_add_one hq (c (Λ.src e))
      rw [← h.along e he] at h1
      have h2 : (if e ∈ crossing Λ c S then ω⁻¹ else (1 : ℂˣ)) =
          (if c (Λ.dst e) = 0 then ω else 1)⁻¹ := by
        by_cases h0 : c (Λ.dst e) = 0 <;> simp [crossing, he, h0]
      change q ^ (c (Λ.src e)).val * (q ^ (c (Λ.dst e)).val)⁻¹ *
        (if e ∈ crossing Λ c S then ω⁻¹ else 1) = _
      rw [h2, mul_assoc, ← mul_inv, h1, mul_inv, mul_inv_cancel_left]
    · rw [Sum.elim_inr, ite_eq_right he]
      change q ^ (c (Λ.src e)).val * (q ^ (c (Λ.dst e)).val)⁻¹ * _ = _
      rw [h.transverse e he, mul_inv_cancel, one_mul]
      exact ite_eq_right fun h0 ↦ he (Finset.mem_filter.1 h0).1

/-! ### The translation of the twist -/

variable {σV : Equiv.Perm V} {σE : Equiv.Perm E} {σP : Equiv.Perm P}

variable (c Z) in
/-- The gauge transformation by `Z` at the vertices with the coordinate `0`. -/
def boundaryGauge (v : V) : G := if c v = 0 then Z else 1

/-- **The translated twist** is the product of the twist, a gauge transformation and `q⁻¹` to the
power of the number of the fermions. -/
theorem twist_translate (hσ : IsLatticeSymmetry Λ plaq σV σE σP) (hc : ∀ v, c (σV v) = c v + 1)
    (hS : ∀ e, σE e ∈ S ↔ e ∈ S) (hq : q ^ L = ω) (hZ : Z ∈ Subgroup.center G)
    (hcharge : ∀ v, (matter v).charge Z = numberUnit bm N ω) :
    (twist bm N b Λ matter (twistLinks Λ c S Z ∘ σE.symm) (twistVertices c q ∘ σV.symm)).val =
      (twist bm N b Λ matter (twistLinks Λ c S Z) (twistVertices c q)).val *
        (((𝐒).gauge (boundaryGauge c Z)).val *
          (twist bm N b Λ matter 1 (fun _ ↦ q⁻¹)).val) := by
  refine (isSiteProduct_twist _ _).unique ?_
  rw [show twistFactor bm N (twistLinks Λ c S Z ∘ σE.symm) (twistVertices c q ∘ σV.symm) =
    twistFactor (D := D) bm N (twistLinks Λ c S Z) (twistVertices c q) *
      (gaugeFactor Λ matter (boundaryGauge c Z) * twistFactor bm N 1 fun _ ↦ q⁻¹) from ?_]
  · exact (isSiteProduct_twist _ _).mul ((isSiteProduct_gauge _).mul (isSiteProduct_twist _ _))
  funext s
  rcases s with e | v
  · have hZ' : ∀ v, boundaryGauge c Z v ∈ Subgroup.center G := fun v ↦ by
      unfold boundaryGauge
      split_ifs
      exacts [hZ, one_mem _]
    have h1 : twistLinks Λ c S Z (σE.symm e) = twistLinks Λ c S Z e *
        (boundaryGauge c Z (Λ.src e) * (boundaryGauge c Z (Λ.dst e))⁻¹) := by
      have h2 : c (Λ.dst e) = c (Λ.dst (σE.symm e)) + 1 := by
        rw [← hc, ← hσ.dst, Equiv.apply_symm_apply]
      have h3 : σE.symm e ∈ S ↔ e ∈ S := by rw [← hS, Equiv.apply_symm_apply]
      unfold twistLinks boundaryGauge crossing
      simp only [Finset.mem_filter, h3]
      by_cases he : e ∈ S
      · have h4 : c (Λ.dst (σE.symm e)) = c (Λ.src e) :=
          add_right_cancel (h2.symm.trans (h.along e he))
        simp only [he, true_and, h4]
        split_ifs <;> simp
      · simp [he, h.transverse e he]
    change (leftHom D (twistLinks Λ c S Z (σE.symm e))).rTensor Mm =
      (leftHom D (twistLinks Λ c S Z e)).rTensor Mm *
        ((leftHom D (boundaryGauge c Z (Λ.src e)) *
          rightHom D (boundaryGauge c Z (Λ.dst e))).rTensor Mm * (leftHom D 1).rTensor Mm)
    rw [rightHom_eq_leftHom_inv (hZ' _), ← map_mul, ← LinearMap.rTensor_mul, ← map_mul,
      ← LinearMap.rTensor_mul, ← map_mul, mul_one, h1]
  · have h1 : twistVertices c q (σV.symm v) =
        twistVertices c q v * ((if c v = 0 then ω else 1) * q⁻¹) := by
      have h2 : c v = c (σV.symm v) + 1 := by rw [← hc, Equiv.apply_symm_apply]
      have h3 := pow_val_add_one hq (c (σV.symm v))
      rw [← h2] at h3
      rw [twistVertices, twistVertices, ← mul_assoc, h3, mul_inv_cancel_right]
    have h2 : (matter v).charge (boundaryGauge c Z v) =
        numberUnit bm N (if c v = 0 then ω else 1) := by
      unfold boundaryGauge
      split_ifs
      · exact hcharge v
      · rw [map_one, numberUnit_one]
    change (numberUnit bm N (twistVertices c q (σV.symm v))).val.lTensor (Space D) =
      (numberUnit bm N (twistVertices c q v)).val.lTensor (Space D) *
        (((matter v).charge (boundaryGauge c Z v)).val.lTensor (Space D) *
          (numberUnit bm N q⁻¹).val.lTensor (Space D))
    rw [h2, ← LinearMap.lTensor_mul, ← LinearMap.lTensor_mul, ← Units.val_mul, ← Units.val_mul,
      ← numberUnit_mul, ← numberUnit_mul, h1]

end IsRingDirection

/-! ### The symmetry and the twist -/

section Symmetry

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
  {V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E}
  {matter : V → Matter D (Module.End ℂ Mm)} {τ : V → Module.End ℂ Mm} {par : V → m → ℂ}
  {N : m → ℕ} {z : E → G} {ζ : V → ℂˣ} {σV : Equiv.Perm V} {σE : Equiv.Perm E}

local notation "𝐁" => configBasisL2 (E ⊕ V) (κ × m)

local notation "𝐒" => siteSystem b bm Λ matter

/-- A state with `M` fermions is multiplied by `ζ^M` by the twist with the same phase `ζ` at all
vertices. -/
theorem twistL2_const_apply (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹)) {ζ : ℂˣ}
    (hζ : ‖(ζ : ℂ)‖ = 1) {M : ℕ} {ψ : ConfigL2 (E ⊕ V) (κ × m)}
    (hψ : ψ ∈ numberSubspace κ V E N M) :
    twistL2 bm N b Λ matter 1 (fun _ ↦ ζ) ψ = (ζ : ℂ) ^ M • ψ := by
  refine lp.ext (funext fun k ↦ ?_)
  rw [twistL2, extendL2_apply_of_eigen (isL2Bounded_twist hl fun _ ↦ hζ)
    (twist_one_left_basis fun _ ↦ ζ), Finset.prod_pow_eq_pow_sum, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul]
  by_cases hk : totalNumber N k = M
  · rw [← hk]
    rfl
  · rw [hψ k hk, mul_zero, mul_zero]

variable (hF : IsFermionMatter bm matter τ par)

include hF

/-- **The symmetry maps the twist to the twist with the parameters carried along.** -/
theorem fermionSymmetry_twistL2 (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (r : V ↪ ℕ) (hζ : ∀ v, ‖(ζ v : ℂ)‖ = 1) (ψ : ConfigL2 (E ⊕ V) (κ × m)) :
    fermionSymmetry b bm Λ matter τ r σV σE (twistL2 bm N b Λ matter z ζ ψ) =
      twistL2 bm N b Λ matter (z ∘ σE.symm) (ζ ∘ σV.symm)
        (fermionSymmetry b bm Λ matter τ r σV σE ψ) := by
  have hζ' : ∀ v, ‖((ζ ∘ σV.symm) v : ℂ)‖ = 1 := fun v ↦ hζ _
  have h1 : (relabelEquiv (κ × m) (siteEquiv σV σE)).conjAlgEquiv ℂ
      (twist bm N b Λ matter z ζ).val =
        (twist bm N b Λ matter (z ∘ σE.symm) (ζ ∘ σV.symm)).val := by
    refine ((isSiteProduct_twist z ζ).relabel (siteEquiv σV σE) fun s ↦ ?_).unique
      (isSiteProduct_twist _ _)
    rcases s with e | v
    · change (leftHom D (z (σE.symm (σE e)))).rTensor Mm = _
      rw [Equiv.symm_apply_apply]
      rfl
    · change (numberUnit bm N (ζ (σV.symm (σV v)))).val.lTensor (Space D) = _
      rw [Equiv.symm_apply_apply]
      rfl
  have h2 := isL2Bounded_twist (bm := bm) (N := N) (Λ := Λ) (matter := matter)
    (z := z ∘ σE.symm) hl hζ'
  have h3 : relabelL2 (siteEquiv σV σE) (twistL2 bm N b Λ matter z ζ ψ) =
      twistL2 bm N b Λ matter (z ∘ σE.symm) (ζ ∘ σV.symm)
        (relabelL2 (siteEquiv σV σE) ψ) := by
    rw [twistL2, relabelL2_extendL2 _ (isL2Bounded_twist hl hζ) (by rw [h1]; exact h2), h1,
      twistL2]
  have h4 : Commute ((𝐒).reorderSign τ (movedRank r σV) r)
      (twist bm N b Λ matter (z ∘ σE.symm) (ζ ∘ σV.symm)).val := by
    rw [twist, Units.val_mul]
    refine Commute.mul_right (Commute.symm ?_) (Commute.symm ?_)
    · exact (𝐒).commute_matterRotation _ fun v ↦
        ((𝐒).commute_reorderSign_matterEmb τ _ _
          (commute_numberUnit (hF.string_apply v))).symm
    · exact (𝐒).commute_linkTranslation _ fun e ↦
        ((𝐒).commute_reorderSign_linkEmb τ _ _ e _).symm
  have h5 := isL2Bounded_reorderSign (b := b) (Λ := Λ) (matter := matter) hF.mul_self
    hF.isAdjoint_string (movedRank r σV) r
  have h6 : reorderL2 b bm Λ matter τ (movedRank r σV) r *
      twistL2 bm N b Λ matter (z ∘ σE.symm) (ζ ∘ σV.symm) =
        twistL2 bm N b Λ matter (z ∘ σE.symm) (ζ ∘ σV.symm) *
          reorderL2 b bm Λ matter τ (movedRank r σV) r := by
    rw [reorderL2, twistL2, ← extendL2_mul zero_le_one h5 h2, h4.eq,
      extendL2_mul zero_le_one h2 h5]
  change reorderL2 b bm Λ matter τ (movedRank r σV) r (relabelL2 _ _) = _
  rw [h3]
  exact DFunLike.congr_fun h6 (relabelL2 (siteEquiv σV σE) ψ)

omit [Fintype E] in
theorem star_fermionSymmetry_mul (r : V ↪ ℕ) :
    star (fermionSymmetry b bm Λ matter τ r σV σE) * fermionSymmetry b bm Λ matter τ r σV σE =
      1 :=
  (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).1 fun ψ ↦
    (norm_reorderL2 hF _ _ _).trans (norm_relabelL2 _ ψ)

omit [Fintype E] in
theorem fermionSymmetry_apply (r : V ↪ ℕ) (ψ : ConfigL2 (E ⊕ V) (κ × m)) (k : E ⊕ V → κ × m) :
    fermionSymmetry b bm Λ matter τ r σV σE ψ k =
      orderValue par (movedRank r σV) r k * ψ (k ∘ siteEquiv σV σE) := by
  change reorderL2 b bm Λ matter τ (movedRank r σV) r (relabelL2 _ _) k = _
  rw [reorderL2_apply hF.string_apply hF.mul_self hF.isAdjoint_string, relabelL2_apply]

omit [Fintype E] in
/-- The symmetry preserves the number of the fermions. -/
theorem fermionSymmetry_mem_numberSubspace (r : V ↪ ℕ) {M : ℕ} {ψ : ConfigL2 (E ⊕ V) (κ × m)}
    (hψ : ψ ∈ numberSubspace κ V E N M) :
    fermionSymmetry b bm Λ matter τ r σV σE ψ ∈ numberSubspace κ V E N M := fun k hk ↦ by
  rw [fermionSymmetry_apply hF, hψ, mul_zero]
  intro h1
  refine hk (h1 ▸ ?_)
  exact (Equiv.sum_comp σV fun v ↦ N (k (.inr v)).2).symm

/-- The symmetry commutes with the energy. -/
theorem preservesEnergy_fermionSymmetry {ev : κ → ℝ} {a : E → ℝ} {M : V → m → ℝ}
    (ha : ∀ e, a (σE e) = a e) (hM : ∀ v, M (σV v) = M v) (r : V ↪ ℕ) :
    PreservesEnergy (latticeEnergy ev a M) (fermionSymmetry b bm Λ matter τ r σV σE) :=
  fun ψ φ hφ k ↦ by
    rw [fermionSymmetry_apply hF, fermionSymmetry_apply hF, hφ,
      IsLatticeSymmetry.latticeEnergy_comp ha hM, mul_left_comm]

end Symmetry

/-! ### The bound of the gap -/

namespace IsRingDirection

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} [Finite m] {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
  {V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype P]
  {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E}
  {matter : V → Matter D (Module.End ℂ Mm)} {τ : V → Module.End ℂ Mm} {par : V → m → ℂ}
  {plaq : P → Σ x : V, Λ.Path x x} {f : κ → ℕ} {β : P → ℂ} {t : E → ℂ} {N : m → ℕ}
  {L : ℕ} [NeZero L] {c : V → ZMod L} {S : Finset E} (h : IsRingDirection Λ plaq c S)
  {q ω : ℂˣ} {Z : G} {σV : Equiv.Perm V} {σE : Equiv.Perm E} {σP : Equiv.Perm P}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D} {ev : κ → ℝ} {a : E → ℝ}
  {M : V → m → ℝ}

include h

/-- **The gap on a ring at fractional filling.** Let the lattice have a periodic direction of
length `L` with the set `S` of links along it, and let a symmetry of the lattice, of the fermions
and of the couplings shift the coordinate by one. Let the central element `Z` act on the quarks as
the scalar `ω`, let `q^L = ω`, `|q| = 1`, and let `Ω` be a ground state with the gap `Δ` on the
physical states with `Q` quarks. If `q^Q ≠ 1`, then `Δ ≤ |q - 1|² N t₀ |S|`, where `t₀` bounds the
hopping amplitudes along the direction. The electric and the magnetic couplings and the on-site
energies are arbitrary. -/
theorem gap_le (hF : IsFermionMatter bm matter τ par) (hN : IsNumberedMatter bm matter N)
    (hU : IsUnitaryLink b f (linkU D) (linkUrev D))
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹)) (hT : IsColourBasis T)
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) (hevn : ∀ k, 0 ≤ ev k)
    (hfin : ∀ r, {k | ev k ≤ r}.Finite) (r : V ↪ ℕ)
    (hσ : IsLatticeSymmetry Λ plaq σV σE σP) (hc : ∀ v, c (σV v) = c v + 1)
    (hS : ∀ e, σE e ∈ S ↔ e ∈ S) (hm : ∀ v, matter (σV v) = matter v) (hτ : ∀ v, τ (σV v) = τ v)
    (ha : ∀ e, a (σE e) = a e) (hβ : ∀ p, β (σP p) = β p) (ht : ∀ e, t (σE e) = t e)
    (hM : ∀ v, M (σV v) = M v) (hq1 : ‖(q : ℂ)‖ = 1) (hq : q ^ L = ω)
    (hZ : Z ∈ Subgroup.center G) (hDZ : D Z = (ω : ℂ) • (1 : Matrix n n ℂ))
    (hcharge : ∀ v, (matter v).charge Z = numberUnit bm N ω) {t₀ : ℝ} (ht₀ : ∀ e ∈ S, ‖t e‖ ≤ t₀)
    {o : κ} {μ₀ : m} {Q : ℕ} (hQ : (q : ℂ) ^ Q ≠ 1) {Ω : ConfigL2 (E ⊕ V) (κ × m)} {E₀ Δ : ℝ}
    (hΩ : IsGappedGroundStateOn
      (physicalSubspace b bm Λ matter o μ₀ ⊓ numberSubspace κ V E N Q) (latticeEnergy ev a M)
      (∑ p, fermionCoupling b bm Λ matter τ r plaq β t p) Ω E₀ Δ) :
    Δ ≤ ‖(q : ℂ) - 1‖ ^ 2 * Fintype.card n * t₀ * S.card := by
  classical
  set z := twistLinks Λ c S Z with hzdef
  set ζ := twistVertices c q with hζdef
  set W := twistL2 bm N b Λ matter z ζ with hW
  set U := fermionSymmetry b bm Λ matter τ r σV σE with hUdef
  have hζ : ∀ v, ‖(ζ v : ℂ)‖ = 1 := fun v ↦ norm_units_pow hq1 _
  have hqi : ‖((q⁻¹ : ℂˣ) : ℂ)‖ = 1 := by rw [Units.val_inv_eq_inv_val, norm_inv, hq1, inv_one]
  have hζi : ∀ v, ‖((ζ⁻¹ v : ℂˣ) : ℂ)‖ = 1 := fun v ↦ by
    rw [Pi.inv_apply, Units.val_inv_eq_inv_val, norm_inv, hζ, inv_one]
  have hzc : ∀ e, z e ∈ Subgroup.center G := fun e ↦ by
    rw [hzdef]
    unfold twistLinks
    split_ifs
    exacts [hZ, one_mem _]
  have hzi : ∀ e, z⁻¹ e ∈ Subgroup.center G := fun e ↦ inv_mem (hzc e)
  have hev' : ∀ g k l, b.repr (leftHom D g (b l)) k ≠ 0 → ev k = ev l := fun g k l h0 ↦
    eq_of_translate_ne_zero hT hev g 1 k l (by rwa [map_one, mul_one])
  have hstar : star W = twistL2 bm N b Λ matter z⁻¹ ζ⁻¹ := star_twistL2 hl hζ
  obtain ⟨hΩ1, hΩ2⟩ := hΩ.mem
  -- the phases of the links
  have hz : ∀ e, D (z e)⁻¹ = (((if e ∈ crossing Λ c S then ω⁻¹ else 1 : ℂˣ)) : ℂ) •
      (1 : Matrix n n ℂ) := fun e ↦ by
    rw [hzdef]
    unfold twistLinks
    split_ifs
    · have h1 : D Z * D Z⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      rw [hDZ, smul_mul_assoc, one_mul] at h1
      rw [← h1, smul_smul, Units.inv_mul, one_smul]
    · rw [inv_one, map_one, Units.val_one, one_smul]
  -- the state after the translation
  have hU1 : U Ω ∈ physicalSubspace b bm Λ matter o μ₀ :=
    reorderL2_mem_physicalSubspace hF hl hr _ _
      (hσ.relabelL2_mem_physicalSubspace hm hl hr hF.unitary hΩ1)
  have hU2 : U Ω ∈ numberSubspace κ V E N Q := fermionSymmetry_mem_numberSubspace hF r hΩ2
  have hUW : U (W Ω) = (((q⁻¹ : ℂˣ) : ℂ) ^ Q) • W (U Ω) := by
    rw [hUdef, hW, fermionSymmetry_twistL2 hF hl r hζ, ← hUdef]
    have h1 := h.twist_translate (b := b) (N := N) hσ hc hS hq hZ hcharge
    have h2 := isL2Bounded_twist (bm := bm) (N := N) (Λ := Λ) (matter := matter)
      (z := z) hl hζ
    have h3 := isL2Bounded_twist (bm := bm) (N := N) (Λ := Λ) (matter := matter)
      (z := (1 : E → G)) hl (ζ := fun _ ↦ q⁻¹) fun _ ↦ hqi
    have h4 := isL2Bounded_gauge (Λ := Λ) (matter := matter) hl hr hF.unitary
      (boundaryGauge c Z)
    have h5 : twistL2 bm N b Λ matter (z ∘ σE.symm) (ζ ∘ σV.symm) =
        W * (gaugeL2 b bm Λ matter (boundaryGauge c Z) *
          twistL2 bm N b Λ matter 1 fun _ ↦ q⁻¹) := by
      rw [twistL2, h1, extendL2_mul zero_le_one h2 (h4.mul zero_le_one h3),
        extendL2_mul zero_le_one h4 h3]
      rfl
    rw [h5, mul_apply_eq_comp, mul_apply_eq_comp, twistL2_const_apply hl hqi hU2, map_smul,
      hU1.1, map_smul]
  have hz1 : ((q⁻¹ : ℂˣ) : ℂ) ^ Q ≠ 1 := fun h0 ↦ hQ (by
    have h1 : (q : ℂ) ^ Q * ((q⁻¹ : ℂˣ) : ℂ) ^ Q = 1 := by
      rw [← mul_pow, Units.mul_inv, one_pow]
    rwa [h0, mul_one] at h1)
  -- the energy of the twist
  have hA : star W * (∑ p, fermionCoupling b bm Λ matter τ r plaq β t p) * W +
      W * (∑ p, fermionCoupling b bm Λ matter τ r plaq β t p) * star W -
        (2 : ℂ) • ∑ p, fermionCoupling b bm Λ matter τ r plaq β t p =
      ∑ e ∈ S, ((q : ℂ) + ((q⁻¹ : ℂˣ) : ℂ) - 2) •
        fermionCoupling b bm Λ matter τ r plaq β t (.inr e) := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    have h1 : ∀ p, star W * fermionCoupling b bm Λ matter τ r plaq β t p * W +
        W * fermionCoupling b bm Λ matter τ r plaq β t p * star W -
          (2 : ℂ) • fermionCoupling b bm Λ matter τ r plaq β t p =
        (((Sum.elim (fun _ ↦ 1) (fun e ↦ if e ∈ S then q⁻¹ else 1) p : ℂˣ) : ℂ) +
          (((Sum.elim (fun _ ↦ 1) (fun e ↦ if e ∈ S then q⁻¹ else 1) p)⁻¹ : ℂˣ) : ℂ) - 2) •
            fermionCoupling b bm Λ matter τ r plaq β t p := fun p ↦ by
      rw [hW, hF.conj_twistL2 hN r hz hU hl hζ p, h.twistPhase_eq hq p, sub_smul]
    rw [Finset.sum_congr rfl fun p _ ↦ h1 p, Fintype.sum_sum_type, ← Finset.sum_subset
      (Finset.subset_univ S) (fun e _ he ↦ ?_)]
    · rw [Finset.sum_eq_zero fun p _ ↦ ?_, zero_add]
      · refine Finset.sum_congr rfl fun e he ↦ ?_
        rw [Sum.elim_inr, ite_eq_left he, inv_inv, add_comm (q : ℂ)]
      · rw [Sum.elim_inl, inv_one, Units.val_one]
        norm_num
    · rw [Sum.elim_inr, ite_eq_right he, inv_one, Units.val_one]
      norm_num
  have hbound : ‖star W * (∑ p, fermionCoupling b bm Λ matter τ r plaq β t p) * W +
      W * (∑ p, fermionCoupling b bm Λ matter τ r plaq β t p) * star W -
        (2 : ℂ) • ∑ p, fermionCoupling b bm Λ matter τ r plaq β t p‖ ≤
      2 * (‖(q : ℂ) - 1‖ ^ 2 * Fintype.card n * t₀ * S.card) := by
    rw [hA]
    refine (norm_sum_le_of_le _ fun e he ↦
      (?_ : _ ≤ ‖(q : ℂ) - 1‖ ^ 2 * (2 * t₀ * Fintype.card n))).trans (le_of_eq ?_)
    · rw [norm_smul, norm_add_inv_sub_two hq1]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      refine (norm_extendL2_le (by positivity) (hF.isL2Bounded_smul_add hU r _ (.inr e))).trans ?_
      have h2 := ht₀ e he
      change 2 * ‖t e‖ * _ ≤ _
      gcongr
    · rw [Finset.sum_const, nsmul_eq_mul]
      ring
  have hfinal := hΩ.two_mul_gap_le_of_symmetry (B := energyBox E V m ev) (finite_energyBox hfin)
    monotone_energyBox (exists_mem_energyBox hevn) (fun j ψ hψ ↦ ⟨?_, ?_⟩)
    (twistL2_mem_unitary hl hζ) (preservesEnergy_twistL2 hl hζ hev')
    (by rw [← hW, hstar]; exact preservesEnergy_twistL2 hl hζi hev')
    ⟨twistL2_mem_physicalSubspace hl hζ hr hF.unitary hN hzc hΩ1,
      twistL2_mem_numberSubspace hl hζ hΩ2⟩
    (by
      rw [← hW, hstar]
      exact ⟨twistL2_mem_physicalSubspace hl hζi hr hF.unitary hN hzi hΩ1,
        twistL2_mem_numberSubspace hl hζi hΩ2⟩)
    (star_fermionSymmetry_mul hF r) (preservesEnergy_fermionSymmetry hF ha hM r)
    (ContinuousLinearMap.ext fun ψ ↦ hσ.fermionSymmetry_sum hm hτ r hF hU hβ ht ψ)
    ⟨hU1, hU2⟩ hz1 hUW hbound
  · linarith
  · exact cut_energyBox_mem_physicalSubspace hl hr hF.unitary hT hev j hψ.1
  · intro k hk
    by_cases h0 : k ∈ energyBox E V m ev j
    · rw [cut_apply_of_mem h0, hψ.2 k hk]
    · rw [cut_apply_of_notMem h0]

/-- **The gap at a fractional filling with the center `ℤ_N`.** Let `Z` act on the `N` components of
the quarks as `e^{2πi/N}`. If the number `Q` of the quarks is not a multiple of `N L`, that is, if
the number `Q/(N L)` of baryons for every step of the ring is not an integer, then the gap is at
most `4 π² t₀ |S| / (N L²)`. -/
theorem gap_le_of_not_dvd [Nonempty n] (hF : IsFermionMatter bm matter τ par)
    (hN : IsNumberedMatter bm matter N) (hU : IsUnitaryLink b f (linkU D) (linkUrev D))
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹)) (hT : IsColourBasis T)
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) (hevn : ∀ k, 0 ≤ ev k)
    (hfin : ∀ r, {k | ev k ≤ r}.Finite) (r : V ↪ ℕ)
    (hσ : IsLatticeSymmetry Λ plaq σV σE σP) (hc : ∀ v, c (σV v) = c v + 1)
    (hS : ∀ e, σE e ∈ S ↔ e ∈ S) (hm : ∀ v, matter (σV v) = matter v) (hτ : ∀ v, τ (σV v) = τ v)
    (ha : ∀ e, a (σE e) = a e) (hβ : ∀ p, β (σP p) = β p) (ht : ∀ e, t (σE e) = t e)
    (hM : ∀ v, M (σV v) = M v)
    (hω : (ω : ℂ) = Complex.exp (2 * Real.pi * Complex.I / Fintype.card n))
    (hZ : Z ∈ Subgroup.center G) (hDZ : D Z = (ω : ℂ) • (1 : Matrix n n ℂ))
    (hcharge : ∀ v, (matter v).charge Z = numberUnit bm N ω) {t₀ : ℝ} (ht₀ : ∀ e ∈ S, ‖t e‖ ≤ t₀)
    {o : κ} {μ₀ : m} {Q : ℕ} (hQ : ¬Fintype.card n * L ∣ Q) {Ω : ConfigL2 (E ⊕ V) (κ × m)}
    {E₀ Δ : ℝ}
    (hΩ : IsGappedGroundStateOn
      (physicalSubspace b bm Λ matter o μ₀ ⊓ numberSubspace κ V E N Q) (latticeEnergy ev a M)
      (∑ p, fermionCoupling b bm Λ matter τ r plaq β t p) Ω E₀ Δ) (ht0 : 0 ≤ t₀) :
    Δ ≤ 4 * Real.pi ^ 2 * t₀ * S.card / (Fintype.card n * (L : ℝ) ^ 2) := by
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos (α := n)
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  set K := Fintype.card n * L with hK
  have hK0 : K ≠ 0 := Nat.mul_ne_zero Fintype.card_ne_zero (NeZero.ne L)
  have hprim := Complex.isPrimitiveRoot_exp K hK0
  set w : ℂ := Complex.exp (2 * Real.pi * Complex.I / K) with hw
  set θ : ℝ := 2 * Real.pi / K with hθ
  have hwθ : w = Complex.exp (Complex.I * θ) := by
    rw [hw, hθ]
    congr 1
    push_cast
    ring
  have h1 : ‖w‖ = 1 := by rw [hwθ, mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
  have h2 : (Units.mk0 w (Complex.exp_ne_zero _)) ^ L = ω := Units.ext <| by
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, hω, hw, ← Complex.exp_natCast_mul]
    congr 1
    have h3 : (L : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
    have h4 : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [hK]
    push_cast
    field_simp
  have h3 := h.gap_le (q := Units.mk0 w (Complex.exp_ne_zero _)) hF hN hU hl hr hT hev hevn hfin
    r hσ hc hS hm hτ ha hβ ht hM h1 h2 hZ hDZ hcharge ht₀
    (fun h0 ↦ hQ ((hprim.pow_eq_one_iff_dvd Q).1 h0)) hΩ
  have h4 : ‖w - 1‖ ≤ θ := by
    rw [hwθ]
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (le_of_eq ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine h3.trans ?_
  have h5 : ‖w - 1‖ ^ 2 ≤ θ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h4 2
  calc ‖w - 1‖ ^ 2 * Fintype.card n * t₀ * S.card ≤ θ ^ 2 * Fintype.card n * t₀ * S.card := by
        gcongr
    _ = _ := by
        rw [hθ, hK]
        push_cast
        field_simp
        ring

end IsRingDirection

/-! ### The number of the fermions of a ground state -/

section Definite

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} [Finite m] {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
  {V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype P]
  {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E}
  {matter : V → Matter D (Module.End ℂ Mm)} {τ : V → Module.End ℂ Mm} {par : V → m → ℂ}
  {plaq : P → Σ x : V, Λ.Path x x} {f : κ → ℕ} {β : P → ℂ} {t : E → ℂ} {N : m → ℕ}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D} {ev : κ → ℝ} {a : E → ℝ}
  {M : V → m → ℝ}

/-- **A ground state with a gap has a definite number of fermions**, since the Hamiltonian
preserves that number and the ground state is unique. -/
theorem exists_mem_numberSubspace (hF : IsFermionMatter bm matter τ par)
    (hN : IsNumberedMatter bm matter N) (hU : IsUnitaryLink b f (linkU D) (linkUrev D))
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹)) (hT : IsColourBasis T)
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) (hevn : ∀ k, 0 ≤ ev k)
    (hfin : ∀ r, {k | ev k ≤ r}.Finite) (r : V ↪ ℕ) {o : κ} {μ₀ : m}
    {Ω : ConfigL2 (E ⊕ V) (κ × m)} {E₀ Δ : ℝ} (hΔ : 0 < Δ)
    (hΩ : IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀) (latticeEnergy ev a M)
      (∑ p, fermionCoupling b bm Λ matter τ r plaq β t p) Ω E₀ Δ) :
    ∃ Q, Ω ∈ numberSubspace κ V E N Q := by
  -- a root of unity that separates the numbers of the fermions
  obtain ⟨B, hB⟩ := (Set.finite_range N).bddAbove
  set K := Fintype.card V * B + 1 with hK
  have hprim := Complex.isPrimitiveRoot_exp K (Nat.succ_ne_zero _)
  set w : ℂ := Complex.exp (2 * Real.pi * Complex.I / K) with hw
  set ζ : ℂˣ := Units.mk0 w (Complex.exp_ne_zero _) with hζdef
  have hζ : ‖(ζ : ℂ)‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hprim.pow_eq_one (Nat.succ_ne_zero _)
  have hlt : ∀ k : E ⊕ V → κ × m, totalNumber N k < K := fun k ↦ by
    refine Nat.lt_succ_of_le ((Finset.sum_le_card_nsmul _ _ B fun v _ ↦ ?_).trans (le_of_eq ?_))
    · exact hB ⟨_, rfl⟩
    · rw [Finset.card_univ, smul_eq_mul]
  have hev' : ∀ g k l, b.repr (leftHom D g (b l)) k ≠ 0 → ev k = ev l := fun g k l h0 ↦
    eq_of_translate_ne_zero hT hev g 1 k l (by rwa [map_one, mul_one])
  -- the operator commutes with the terms
  have hphase : ∀ p, twistPhase Λ plaq (fun _ ↦ ζ) (1 : E → ℂˣ) p = 1 := by
    rintro (p | e)
    · exact Lattice.Path.holonomy_one _
    · change ζ * ζ⁻¹ * 1 = 1
      rw [mul_inv_cancel, mul_one]
  have hW := isL2Bounded_twist (bm := bm) (N := N) (Λ := Λ) (matter := matter)
    (z := (1 : E → G)) hl (ζ := fun _ ↦ ζ) fun _ ↦ hζ
  have hcomm : Commute (twistL2 bm N b Λ matter 1 fun _ ↦ ζ)
      (∑ p, fermionCoupling b bm Λ matter τ r plaq β t p) :=
    Commute.sum_right _ _ _ fun p _ ↦ by
      obtain ⟨h1, h2⟩ := hF.isPhased_twist (b := b) (plaq := plaq) (z := (1 : E → G))
        (ζ := fun _ ↦ ζ) (χ := (1 : E → ℂˣ)) hN r
        (fun e ↦ by rw [Pi.one_apply, inv_one, map_one, Pi.one_apply, Units.val_one, one_smul]) p
      rw [hphase, Units.val_one] at h1
      rw [hphase, inv_one, Units.val_one] at h2
      exact hF.commute_fermionCoupling hU r hW p h1.commute h2.commute
  obtain ⟨z, hz, -⟩ := hΩ.exists_eigenvalue (B := energyBox E V m ev) (finite_energyBox hfin)
    monotone_energyBox (exists_mem_energyBox hevn)
    (fun j ψ hψ ↦ cut_energyBox_mem_physicalSubspace hl hr hF.unitary hT hev j hψ) hΔ
    (Unitary.mem_iff.1 (twistL2_mem_unitary hl fun _ ↦ hζ)).1
    (preservesEnergy_twistL2 hl (fun _ ↦ hζ) hev') hcomm
    (twistL2_mem_physicalSubspace hl (fun _ ↦ hζ) hr hF.unitary hN (fun _ ↦ one_mem _) hΩ.mem)
  have h1 : ∀ k, Ω k ≠ 0 → w ^ totalNumber N k = z := fun k hk ↦ by
    have h2 := congrArg (fun φ : ConfigL2 (E ⊕ V) (κ × m) ↦ φ k) hz
    simp only [twistL2, extendL2_apply_of_eigen hW (twist_one_left_basis fun _ ↦ ζ),
      Finset.prod_pow_eq_pow_sum, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at h2
    exact mul_right_cancel₀ hk h2
  obtain ⟨k₀, hk₀⟩ : ∃ k, Ω k ≠ 0 := by
    by_contra h0
    push Not at h0
    have h2 : Ω = 0 := lp.ext (funext h0)
    have h3 := hΩ.norm_eq_one
    rw [h2, norm_zero] at h3
    exact zero_ne_one h3
  refine ⟨totalNumber N k₀, fun k hk ↦ by_contra fun h0 ↦ hk ?_⟩
  exact hprim.pow_inj (hlt k) (hlt k₀) ((h1 k h0).trans (h1 k₀ hk₀).symm)

omit [DecidableEq ι] [Fintype ι] [Finite m] [Fintype P] in
/-- A ground state with the gap `Δ` on the physical states that has `Q` fermions is one on the
physical states with `Q` fermions. -/
theorem _root_.LGT.FluxTail.IsGappedGroundStateOn.inf_numberSubspace {o : κ} {μ₀ : m} {Q : ℕ}
    {A : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)} {d : (E ⊕ V → κ × m) → ℝ}
    {Ω : ConfigL2 (E ⊕ V) (κ × m)} {E₀ Δ : ℝ}
    (h : IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀) d A Ω E₀ Δ)
    (hQ : Ω ∈ numberSubspace κ V E N Q) :
    IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀ ⊓ numberSubspace κ V E N Q)
      d A Ω E₀ Δ :=
  ⟨⟨h.mem, hQ⟩, h.norm_eq_one, h.eigen, fun y hy ↦ h.gap y hy.1⟩

end Definite

end MatterSites

end YangMills

end LGT

end
