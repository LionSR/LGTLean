/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicOpenPathDistance
import LGTLean.Reduction.StrongCouplingGap

/-!
# Linear confinement and the mass gap at strong coupling

Let `G` be a commutative group, for example `ℤ`, the fluxes of a `U(1)` gauge theory, or `ZMod N`,
and let on the functions of the fluxes `l ∈ G^E` on the links of a finite lattice

`H = Σ_e φ(l_e) - c Σ_p (T_{w_p} + T_{-w_p})`

with the electric energy `φ(0) = 0`, `φ(b) ≥ Δ |b|`, and fluxes `w_p` without divergence. Let a
plaquette have at most `k₀` links with flux, let a link lie in at most `n` plaquettes, and let the
coupling be strong,

`4 (k₀ + 2) e n c < Δ`   (`e` Euler's number).

With `σ = Δ - 4 e n c > 0`, and with no truncation of the fluxes:

* the least energy with the static charges `q`, `div l = q`, is at least that without charges plus
  `σ` times the least value of `Σ_e |l_e|` under `div l = q`
  (`LGT.FluxTail.IsFluxSystem.add_mul_le_groundEnergy_charges`), hence plus `σ Σ_r |Q_r|` for the
  charges `Q_r` inside disjoint closed surfaces
  (`LGT.FluxTail.IsFluxSystem.add_surfaces_le_groundEnergy_charges`);
* **linear confinement**: on the open hypercubic lattice in any dimension, for a charge `q₀` at `x`
  and `-q₀` at `y`,

  `σ |q₀| |x - y| ≤ E(x, y) - E₀ ≤ φ(q₀) |x - y|`,   `|x - y| = Σ_i |x_i - y_i|`

  (`LGT.FluxTail.IsFluxSystem.add_mul_sumDist_le_groundEnergy`); the upper bound holds at every
  coupling (`LGT.FluxTail.IsFluxSystem.groundEnergy_chargePair_le`);
* **the mass gap**: the ground state without charges is unique, and the gap above it is at least
  `σ` times the least value of `Σ_e |l_e|` over the fluxes `l ≠ 0` without divergence
  (`LGT.FluxTail.IsFluxSystem.exists_isGappedGroundStateOn_gauss`), which is four on the open
  hypercubic lattice; among all states, with any charges, the gap is at least `σ`
  (`LGT.FluxTail.IsFluxSystem.exists_isGappedGroundState`).

The constants depend neither on the size of the lattice nor on a truncation of the fluxes. They
come from `LGTLean/Reduction/StrongCoupling.lean` and `LGTLean/Reduction/StrongCouplingGap.lean` and
are the library's own; the condition on the coupling is not optimal. That lattice gauge theories
confine and have a mass gap at strong coupling is known from the expansions of the Euclidean theory
(Osterwalder and Seiler, Ann. Phys. 110, 440 (1978)).

## Main definitions

* `LGT.Lattice.divergenceHom` — the divergence as a homomorphism.
* `LGT.FluxTail.IsFluxEnergy` — an energy that grows with the flux.
* `LGT.FluxTail.chargePair` — two opposite static charges.

## Main results

* `LGT.FluxTail.IsFluxSystem.add_mul_le_groundEnergy_charges`,
  `LGT.FluxTail.IsFluxSystem.add_surfaces_le_groundEnergy_charges` — the energy of static charges.
* `LGT.FluxTail.IsFluxSystem.add_mul_sumDist_le_groundEnergy`,
  `LGT.FluxTail.IsFluxSystem.groundEnergy_chargePair_le` — **linear confinement**.
* `LGT.FluxTail.IsFluxSystem.exists_isGappedGroundStateOn_gauss`,
  `LGT.FluxTail.IsFluxSystem.exists_isGappedGroundState` — **the mass gap**.
-/

open scoped ComplexConjugate lp

noncomputable section

namespace LGT

open Finset Filter

namespace Lattice

variable {V E X : Type*} (Λ : Lattice V E) [DecidableEq V] [Fintype E] [AddCommGroup X]

variable (X) in
/-- The divergence as a homomorphism. -/
def divergenceHom : (E → X) →+ V → X where
  toFun := Λ.divergence
  map_zero' := funext fun v ↦ divergence_zero v
  map_add' l k := funext fun v ↦ divergence_add l k v

theorem divergenceHom_eq_iff {l : E → X} {q : V → X} :
    Λ.divergenceHom X l = q ↔ ∀ v, Λ.divergence l v = q v := funext_iff

end Lattice

namespace FluxTail

/-- **An energy that grows with the flux**: a function `φ` on the group of the fluxes of a link with
`φ(0) = 0` and `φ(b) ≥ Δ |b|`, where `|·|` is an even subadditive function with natural values that
vanishes at zero only. -/
structure IsFluxEnergy {G : Type*} [AddCommGroup G] (φ : G → ℝ) (N : G → ℕ) (Δ : ℝ) : Prop where
  map_zero : φ 0 = 0
  size_eq_zero : ∀ b, N b = 0 ↔ b = 0
  size_add_le : ∀ a b, N (a + b) ≤ N a + N b
  size_neg : ∀ a, N (-a) = N a
  mul_size_le : ∀ b, Δ * N b ≤ φ b

variable {V E G P : Type*} {Λ : Lattice V E} [DecidableEq V] [Fintype E] [DecidableEq E]
  [AddCommGroup G] [DecidableEq G] [Fintype P] {𝓗 : HopData (E → G) P} {φ : G → ℝ} {c Δ : ℝ}
  {w : P → E → G} {N : G → ℕ} {n k₀ : ℕ}

/-- The coupling is strong enough for a positive string tension. -/
theorem four_mul_lt_of_strong (hc : 0 ≤ c) (hsmall : 4 * (k₀ + 2) * Real.exp 1 * n * c < Δ) :
    4 * Real.exp 1 * n * c < Δ := by
  have h1 : 0 ≤ Real.exp 1 * n * c := by positivity
  have h2 : (0 : ℝ) ≤ k₀ * (Real.exp 1 * n * c) := by positivity
  nlinarith

omit [DecidableEq G] in
theorem IsFluxEnergy.le_of_ne (hN : IsFluxEnergy φ N Δ) (hΔ : 0 < Δ) {b : G} (hb : b ≠ 0) :
    Δ ≤ φ b :=
  (le_mul_of_one_le_right hΔ.le (Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 fun h1 ↦
    hb ((hN.size_eq_zero b).1 h1)))).trans (hN.mul_size_le b)

omit [DecidableEq E] in
/-- The electric energy minus a constant for every link with flux grows with the flux. -/
theorem IsFluxEnergy.sub_mul_sum_le (hN : IsFluxEnergy φ N Δ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ Δ)
    (x : E → G) {A : ℕ} (hA : A ≤ ∑ e, N (x e)) :
    (Δ - θ) * A ≤ ∑ e, if x e = 0 then 0 else φ (x e) - θ := by
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hA) (sub_nonneg.2 hθ)).trans ?_
  rw [Nat.cast_sum, mul_sum]
  refine sum_le_sum fun e _ ↦ ?_
  split_ifs with he
  · rw [(hN.size_eq_zero _).2 he, Nat.cast_zero, mul_zero]
  · rw [sub_mul]
    exact sub_le_sub (hN.mul_size_le _) (le_mul_of_one_le_right hθ0
      (Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 fun h1 ↦ he ((hN.size_eq_zero _).1 h1))))

omit [DecidableEq E] in
/-- **The energy of static charges at strong coupling.** Let the plaquettes `w_p` have no
divergence, let a plaquette have at most `k₀` links and a link lie in at most `n` plaquettes, and
`4 (k₀ + 2) e n c < Δ`. If every flux with the divergence `q` has `Σ_e |l_e| ≥ A`, then the least
energy with the static charges `q` is at least that without charges plus `(Δ - 4 e n c) A`. -/
theorem IsFluxSystem.add_mul_le_groundEnergy_charges (h : IsFluxSystem 𝓗 φ c w)
    (hN : IsFluxEnergy φ N Δ) (hd : Tendsto 𝓗.diag cofinite atTop) (hc : 0 ≤ c) (hΔ : 0 < Δ)
    (hk₀ : 0 < k₀) (hk : ∀ p, (univ.filter fun e ↦ w p e ≠ 0).card ≤ k₀)
    (hn : ∀ e, (univ.filter fun p ↦ w p e ≠ 0).card ≤ n)
    (hsmall : 4 * (k₀ + 2) * Real.exp 1 * n * c < Δ) (hw : ∀ p v, Λ.divergence (w p) v = 0)
    {q : V → G} (hq : ∃ l : E → G, ∀ v, Λ.divergence l v = q v) {A : ℕ}
    (hA : ∀ l : E → G, (∀ v, Λ.divergence l v = q v) → A ≤ ∑ e, N (l e)) :
    𝓗.groundEnergy {l | ∀ v, Λ.divergence l v = 0} + (Δ - 4 * Real.exp 1 * n * c) * A ≤
      𝓗.groundEnergy {l | ∀ v, Λ.divergence l v = q v} := by
  classical
  by_cases hq0 : q = 0
  · subst hq0
    have h1 : A = 0 := Nat.le_zero.1 ((hA 0 fun v ↦ Lattice.divergence_zero v).trans_eq
      (sum_eq_zero fun e _ ↦ (hN.size_eq_zero 0).2 rfl))
    simp [h1]
  have h0 : {l : E → G | ∀ v, Λ.divergence l v = 0} = {l | Λ.divergenceHom G l = 0} :=
    Set.ext fun l ↦ (Λ.divergenceHom_eq_iff (q := 0)).symm
  have h1 : {l : E → G | ∀ v, Λ.divergence l v = q v} = {l | Λ.divergenceHom G l = q} :=
    Set.ext fun l ↦ Λ.divergenceHom_eq_iff.symm
  rw [h0, h1]
  exact h.add_le_groundEnergy_sector hd hc hN.map_zero (fun b hb ↦ hN.le_of_ne hΔ hb) hΔ hk₀ hk hn
    hsmall (fun p ↦ Λ.divergenceHom_eq_iff.2 (hw p)) hq0 (h1 ▸ hq) fun x hx ↦
      hN.sub_mul_sum_le (by positivity) (four_mul_lt_of_strong hc hsmall).le x
        (hA x (Λ.divergenceHom_eq_iff.1 hx))

omit [DecidableEq E] in
/-- **The energy of static charges and disjoint surfaces.** Let `δ` be a function of the vertices
that changes by at most one along a link, for example the distance from a vertex, and `Q_r` the
total charge in `δ ≤ r`. At strong coupling the least energy with the static charges `q` is at least
that without charges plus `(Δ - 4 e n c) Σ_{r < R} |Q_r|`. -/
theorem IsFluxSystem.add_surfaces_le_groundEnergy_charges [Fintype V] (h : IsFluxSystem 𝓗 φ c w)
    (hN : IsFluxEnergy φ N Δ) (hd : Tendsto 𝓗.diag cofinite atTop) (hc : 0 ≤ c) (hΔ : 0 < Δ)
    (hk₀ : 0 < k₀) (hk : ∀ p, (univ.filter fun e ↦ w p e ≠ 0).card ≤ k₀)
    (hn : ∀ e, (univ.filter fun p ↦ w p e ≠ 0).card ≤ n)
    (hsmall : 4 * (k₀ + 2) * Real.exp 1 * n * c < Δ) (hw : ∀ p v, Λ.divergence (w p) v = 0)
    {q : V → G} (hq : ∃ l : E → G, ∀ v, Λ.divergence l v = q v) {δ : V → ℕ}
    (hδ : ∀ e, δ (Λ.src e) ≤ δ (Λ.dst e) + 1 ∧ δ (Λ.dst e) ≤ δ (Λ.src e) + 1) (R : ℕ) :
    𝓗.groundEnergy {l | ∀ v, Λ.divergence l v = 0} +
        (Δ - 4 * Real.exp 1 * n * c) * ((∑ r ∈ range R, N (∑ v with δ v ≤ r, q v) : ℕ) : ℝ) ≤
      𝓗.groundEnergy {l | ∀ v, Λ.divergence l v = q v} := by
  classical
  refine h.add_mul_le_groundEnergy_charges hN hd hc hΔ hk₀ hk hn hsmall hw hq fun l hl ↦ ?_
  have h1 := Lattice.sum_size_charge_le (Λ := Λ) ((hN.size_eq_zero 0).2 rfl) hN.size_add_le
    hN.size_neg hδ R l
  simpa only [hl] using h1

omit [DecidableEq E] [DecidableEq G] in
/-- **The energy of static charges is at most the electric energy of any flux with the same
charges**, above the least energy without charges, at every coupling. -/
theorem IsFluxSystem.groundEnergy_charges_le (h : IsFluxSystem 𝓗 φ c w) (hφ0 : φ 0 = 0)
    (hφ : ∀ b, 0 ≤ φ b) (hφ2 : ∀ a b, φ (a + b) + φ (a - b) ≤ 2 * φ a + 2 * φ b) {q : V → G}
    {l₀ : E → G} (hl₀ : ∀ v, Λ.divergence l₀ v = q v) :
    𝓗.groundEnergy {l | ∀ v, Λ.divergence l v = q v} ≤
      𝓗.groundEnergy {l | ∀ v, Λ.divergence l v = 0} + ∑ e, φ (l₀ e) := by
  have h0 : {l : E → G | ∀ v, Λ.divergence l v = 0} = {l | Λ.divergenceHom G l = 0} :=
    Set.ext fun l ↦ (Λ.divergenceHom_eq_iff (q := 0)).symm
  have h1 : {l : E → G | ∀ v, Λ.divergence l v = q v} =
      {l | Λ.divergenceHom G l = Λ.divergenceHom G l₀} :=
    Set.ext fun l ↦ by
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Λ.divergenceHom_eq_iff.2 hl₀,
        Λ.divergenceHom_eq_iff]
  rw [h0, h1]
  exact h.groundEnergy_sector_le hφ0 hφ hφ2 _ l₀

/-! ### The mass gap -/

omit [DecidableEq E] in
/-- **The mass gap at strong coupling.** If every flux `l ≠ 0` without divergence has
`Σ_e |l_e| ≥ A`, `A > 0`, then among the states without static charges there is a unique ground
state, with a gap of at least `(Δ - 4 e n c) A`. -/
theorem IsFluxSystem.exists_isGappedGroundStateOn_gauss (h : IsFluxSystem 𝓗 φ c w)
    (hN : IsFluxEnergy φ N Δ) (hd : Tendsto 𝓗.diag cofinite atTop) (hc : 0 ≤ c) (hΔ : 0 < Δ)
    (hk₀ : 0 < k₀) (hk : ∀ p, (univ.filter fun e ↦ w p e ≠ 0).card ≤ k₀)
    (hn : ∀ e, (univ.filter fun p ↦ w p e ≠ 0).card ≤ n)
    (hsmall : 4 * (k₀ + 2) * Real.exp 1 * n * c < Δ) (hw : ∀ p v, Λ.divergence (w p) v = 0)
    {A : ℕ} (hA0 : 0 < A)
    (hA : ∀ l : E → G, l ≠ 0 → (∀ v, Λ.divergence l v = 0) → A ≤ ∑ e, N (l e)) :
    ∃ Ω, 𝓗.IsGappedGroundStateOn {l | ∀ v, Λ.divergence l v = 0} Ω
      (𝓗.groundEnergy {l | ∀ v, Λ.divergence l v = 0}) ((Δ - 4 * Real.exp 1 * n * c) * A) := by
  classical
  have h0 : {l : E → G | ∀ v, Λ.divergence l v = 0} = {l | Λ.divergenceHom G l = 0} :=
    Set.ext fun l ↦ (Λ.divergenceHom_eq_iff (q := 0)).symm
  have hθ := four_mul_lt_of_strong hc hsmall
  rw [h0]
  exact h.exists_isGappedGroundStateOn hd hc hN.map_zero (fun b hb ↦ hN.le_of_ne hΔ hb) hΔ hk₀ hk hn
    hsmall (fun p ↦ Λ.divergenceHom_eq_iff.2 (hw p))
    (mul_pos (sub_pos.2 hθ) (Nat.cast_pos.2 hA0)) fun x hx hx' ↦
      hN.sub_mul_sum_le (by positivity) hθ.le x (hA x hx (Λ.divergenceHom_eq_iff.1 hx'))

omit [DecidableEq E] in
/-- **The gap among all states at strong coupling**: the ground state is unique among the states
with any static charges, with a gap of at least `Δ - 4 e n c`. -/
theorem IsFluxSystem.exists_isGappedGroundState (h : IsFluxSystem 𝓗 φ c w)
    (hN : IsFluxEnergy φ N Δ) (hd : Tendsto 𝓗.diag cofinite atTop) (hc : 0 ≤ c) (hΔ : 0 < Δ)
    (hk₀ : 0 < k₀) (hk : ∀ p, (univ.filter fun e ↦ w p e ≠ 0).card ≤ k₀)
    (hn : ∀ e, (univ.filter fun p ↦ w p e ≠ 0).card ≤ n)
    (hsmall : 4 * (k₀ + 2) * Real.exp 1 * n * c < Δ) :
    ∃ Ω, 𝓗.IsGappedGroundState Ω (𝓗.groundEnergy Set.univ) (Δ - 4 * Real.exp 1 * n * c) := by
  classical
  have hθ := four_mul_lt_of_strong hc hsmall
  obtain ⟨Ω, hΩ⟩ := h.exists_isGappedGroundStateOn (D := (0 : (E → G) →+ ℤ)) hd hc hN.map_zero
    (fun b hb ↦ hN.le_of_ne hΔ hb) hΔ hk₀ hk hn hsmall (fun _ ↦ rfl) (sub_pos.2 hθ) fun x hx _ ↦ by
      refine le_of_eq_of_le (by rw [Nat.cast_one, mul_one])
        (hN.sub_mul_sum_le (A := 1) (by positivity) hθ.le x ?_)
      obtain ⟨e, he⟩ := Function.ne_iff.1 hx
      exact (Nat.one_le_iff_ne_zero.2 fun h1 ↦ he ((hN.size_eq_zero _).1 h1)).trans
        (single_le_sum (f := fun e ↦ N (x e)) (fun _ _ ↦ Nat.zero_le _) (mem_univ e))
  have h0 : {x : E → G | (0 : (E → G) →+ ℤ) x = 0} = Set.univ := Set.eq_univ_of_forall fun _ ↦ rfl
  rw [h0] at hΩ
  exact ⟨Ω, hΩ.norm_eq_one, hΩ.eigen, fun y ↦ hΩ.gap y fun x hx ↦ absurd (Set.mem_univ x) hx⟩

/-! ### Two opposite charges on the hypercubic lattice -/

section Hypercubic

variable {L d : ℕ}

/-- The static charge `q₀` at `x` and `-q₀` at `y`. -/
def chargePair (x y : Fin d → Fin L) (q₀ : G) (v : Fin d → Fin L) : G :=
  (if x = v then q₀ else 0) - if y = v then q₀ else 0

omit [DecidableEq G] in
/-- A flux from `x` to `y` along a shortest path. -/
theorem exists_flux_chargePair (x y : Fin d → Fin L) (q₀ : G) :
    ∃ l : HypercubicOpenLink L d → G,
      (∀ v, (hypercubicOpen L d).divergence l v = chargePair x y q₀ v) ∧
      ∀ f : G → ℝ, f 0 = 0 → f (-q₀) = f q₀ → ∑ e, f (l e) = sumDist x y * f q₀ := by
  obtain ⟨l, h1, h2, h3, -⟩ := exists_flux_sumDist x y
  refine ⟨fun e ↦ l e • q₀, fun v ↦ ?_, fun f hf hf' ↦ ?_⟩
  · rw [Lattice.divergence_zsmul_right, h1, chargePair, sub_smul]
    simp only [ite_smul, one_smul, zero_smul]
  · rw [← h3, card_filter, Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun e _ ↦ ?_
    rcases h2 e with h4 | h4 | h4 <;> simp [h4, hf, hf']

variable {𝓗 : HopData (HypercubicOpenLink L d → G) P} {w : P → HypercubicOpenLink L d → G}

/-- **Linear confinement at strong coupling.** On the open hypercubic lattice, in any dimension, the
least energy with a static charge `q₀` at `x` and `-q₀` at `y` is at least that without charges plus
`(Δ - 4 e n c) |q₀| Σ_i |x_i - y_i|`. -/
theorem IsFluxSystem.add_mul_sumDist_le_groundEnergy (h : IsFluxSystem 𝓗 φ c w)
    (hN : IsFluxEnergy φ N Δ) (hd : Tendsto 𝓗.diag cofinite atTop) (hc : 0 ≤ c) (hΔ : 0 < Δ)
    (hk₀ : 0 < k₀) (hk : ∀ p, (univ.filter fun e ↦ w p e ≠ 0).card ≤ k₀)
    (hn : ∀ e, (univ.filter fun p ↦ w p e ≠ 0).card ≤ n)
    (hsmall : 4 * (k₀ + 2) * Real.exp 1 * n * c < Δ)
    (hw : ∀ p v, (hypercubicOpen L d).divergence (w p) v = 0) (x y : Fin d → Fin L) (q₀ : G) :
    𝓗.groundEnergy {l | ∀ v, (hypercubicOpen L d).divergence l v = 0} +
        (Δ - 4 * Real.exp 1 * n * c) * (N q₀ * sumDist x y) ≤
      𝓗.groundEnergy {l | ∀ v, (hypercubicOpen L d).divergence l v = chargePair x y q₀ v} := by
  obtain ⟨l₀, hl₀, -⟩ := exists_flux_chargePair x y q₀
  have h1 := h.add_surfaces_le_groundEnergy_charges (Λ := hypercubicOpen L d) hN hd hc hΔ hk₀ hk hn
    hsmall hw ⟨l₀, hl₀⟩ (δ := fun v ↦ sumDist v x) (sumDist_step x) (sumDist x y)
  refine le_of_eq_of_le ?_ h1
  rw [sum_congr rfl fun r hr ↦ ?_, sum_const, card_range, smul_eq_mul, Nat.cast_mul,
    mul_comm (N q₀ : ℝ)]
  congr 1
  have h2 : ¬sumDist y x ≤ r := by
    rw [sumDist_comm y x, not_le]
    exact mem_range.1 hr
  simp only [chargePair]
  rw [sum_sub_distrib, sum_ite_eq, sum_ite_eq, ite_eq_left (by simp [sumDist_self]),
    ite_eq_right (by simpa using h2), sub_zero]

omit [DecidableEq G] in
/-- **The potential between two opposite charges grows at most linearly**, at every coupling. -/
theorem IsFluxSystem.groundEnergy_chargePair_le (h : IsFluxSystem 𝓗 φ c w) (hφ0 : φ 0 = 0)
    (hφ : ∀ b, 0 ≤ φ b) (hφ2 : ∀ a b, φ (a + b) + φ (a - b) ≤ 2 * φ a + 2 * φ b)
    (x y : Fin d → Fin L) (q₀ : G) :
    𝓗.groundEnergy {l | ∀ v, (hypercubicOpen L d).divergence l v = chargePair x y q₀ v} ≤
      𝓗.groundEnergy {l | ∀ v, (hypercubicOpen L d).divergence l v = 0} + φ q₀ * sumDist x y := by
  obtain ⟨l₀, hl₀, h1⟩ := exists_flux_chargePair x y q₀
  have heven : φ (-q₀) = φ q₀ := by
    have h1 := hφ2 0 q₀
    have h2 := hφ2 0 (-q₀)
    rw [zero_add, zero_sub, hφ0] at h1
    rw [zero_add, zero_sub, hφ0, neg_neg] at h2
    linarith
  have h2 := h.groundEnergy_charges_le (Λ := hypercubicOpen L d) hφ0 hφ hφ2 hl₀
  rwa [h1 φ hφ0 heven, mul_comm] at h2

/-- **The mass gap on the hypercubic lattice at strong coupling**: a unique ground state without
static charges and a gap of at least `4 (Δ - 4 e n c)`, in any dimension. -/
theorem IsFluxSystem.exists_isGappedGroundStateOn_hypercubicOpen (h : IsFluxSystem 𝓗 φ c w)
    (hN : IsFluxEnergy φ N Δ) (hd : Tendsto 𝓗.diag cofinite atTop) (hc : 0 ≤ c) (hΔ : 0 < Δ)
    (hk₀ : 0 < k₀) (hk : ∀ p, (univ.filter fun e ↦ w p e ≠ 0).card ≤ k₀)
    (hn : ∀ e, (univ.filter fun p ↦ w p e ≠ 0).card ≤ n)
    (hsmall : 4 * (k₀ + 2) * Real.exp 1 * n * c < Δ)
    (hw : ∀ p v, (hypercubicOpen L d).divergence (w p) v = 0) :
    ∃ Ω, 𝓗.IsGappedGroundStateOn {l | ∀ v, (hypercubicOpen L d).divergence l v = 0} Ω
      (𝓗.groundEnergy {l | ∀ v, (hypercubicOpen L d).divergence l v = 0})
      ((Δ - 4 * Real.exp 1 * n * c) * 4) := by
  refine h.exists_isGappedGroundStateOn_gauss (A := 4) hN hd hc hΔ hk₀ hk hn hsmall hw (by norm_num)
    fun l hl hdiv ↦ (four_le_card_of_isDivergenceFree hdiv hl).trans ?_
  rw [card_filter]
  refine sum_le_sum fun e _ ↦ ?_
  split_ifs with he
  · exact Nat.one_le_iff_ne_zero.2 fun h1 ↦ he ((hN.size_eq_zero _).1 h1)
  · exact Nat.zero_le _

end Hypercubic

end FluxTail

end LGT
