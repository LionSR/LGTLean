/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.Duality
import LGTLean.Gauge.Lattices.OpenBridgeless
import LGTLean.Reduction.FieldGap

/-!
# The gap of the `ℤ₂` gauge theory at strong coupling, with the plaquette term

The pure `ℤ₂` gauge theory `H = κ Σ_e (1 - X_e) - β Σ_p W_p` on the gauge-invariant states. At
`β = 0` the ground state is the state without electric flux and the gap is `8κ`, the energy of one
plaquette of flux (`LGTLean/Examples/Z2Square/StrongCoupling.lean`). This file proves that the
ground state stays unique and the gap stays open for small `β`, with constants that do not depend
on the size of the lattice:

* on the `L × L` torus for every `L ≥ 4`, and on every open rectangle, for `|β| ≤ (2/5) κ` the
  gap above the unique gauge-invariant ground state is at least `8 (κ - |β|)`; on the torus of
  any size, `L ≤ 3` included, it is at least `2 (κ - 4 |β|)` for `|β| ≤ κ / 10`;
* on the open hypercubic lattice in `d` dimensions, for `(d - 1) |β| ≤ (2/5) κ`, it is at least
  `8 (κ - (d - 1) |β|)`.

In the ground state `e^φ |0⟩` the function `φ` is a sum of products of link variables along closed
fluxes. On an arbitrary lattice the constants depend on two numbers: the largest number `n` of
plaquettes that contain a link and the smallest number `m` of links of a closed flux
(`LGT.Z2.hasGroundStateGap_lattice`). The gap is that of all gauge-invariant states; on the torus
this includes the fluxes winding around it.

The proof writes a state in the group-element basis as a function of the signs on the links. Then
`H` is the Hamiltonian of independent spins in a transverse field with a diagonal perturbation,
and the theorem is `ManyBody.exists_real_ground_fieldHamiltonian`, proved by the method of
Kirkwood and Thomas. The gauge-invariant states are the functions invariant under the
translations by pure gauges, and their Fourier coefficients live on the closed fluxes; this is
where the gap `8κ`, rather than the energy `2κ` of a single link, comes from.

Reference for the general method: D. A. Yarotsky, *Ground states in relatively bounded quantum
perturbations of classical lattice systems*, arXiv:math-ph/0412040. That theorem covers general
perturbations and is not formalized here; see the module docstring of
`LGTLean/Reduction/FieldGap.lean` for the sources of the proof. The Hamiltonian is that of
arXiv:1409.3085v2, `mag` (lines 387–390) and `electricp`, for `G = ℤ₂`.

## Main definitions

* `LGT.Z2.signWave` — the wave function of a state in the signs of the links.

## Main results

* `LGT.Z2.signWave_hamiltonian` — the Hamiltonian on wave functions.
* `LGT.Z2.hasGroundStateGap_lattice` — the gap on an arbitrary lattice.
* `LGT.Z2.hasGroundStateGap_torus`, `LGT.Z2.hasGroundStateGap_torus_all`,
  `LGT.Z2.hasGroundStateGap_rectangle`, `LGT.Z2.hasGroundStateGap_hypercubicOpen` — the gap on
  the torus, the rectangle and the open hypercubic lattice, uniformly in the size.
-/

open scoped TensorProduct
open ManyBody Finset

noncomputable section

namespace LGT

namespace Z2

section Lattice

variable {V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype P]
  (Λ : Lattice V E) (plaq : P → Σ x : V, Λ.Path x x)

variable (V E) in
/-- **The wave function of a state** of the pure `ℤ₂` gauge theory in the group-element basis, a
function of the signs on the links. -/
def signWave : StateSpace V E ≃ₗ[ℂ] ((E → ℤˣ) → ℂ) :=
  (configBasis V E).equivFun ≪≫ₗ LinearEquiv.funCongrLeft ℂ ℂ
    (Equiv.uniqueProd (E → ℤˣ) (V → Unit)).symm

omit [DecidableEq V] [DecidableEq E] in
theorem signWave_apply (ψ : StateSpace V E) (g : E → ℤˣ) :
    signWave V E ψ g = (configBasis V E).repr ψ (fun _ ↦ (), g) :=
  rfl

/-- The links that a closed path follows an odd number of times. -/
def oddLinks {x : V} (q : Λ.Path x x) : Finset E :=
  {e | pathFlux Λ q e}

omit [DecidableEq V] [Fintype V] in
/-- **The holonomy of a closed path is a monomial in the signs of the links.** -/
theorem holonomy_eq_signMonomial {x : V} (q : Λ.Path x x) (g : E → ℤˣ) :
    (((q.holonomy g : ℤˣ) : ℤ) : ℂ) = signMonomial (oddLinks Λ q) g := by
  let F : (E → ℤˣ) →* ℤˣ :=
    { toFun := q.holonomy
      map_one' := by
        have h := holonomy_mul (Λ := Λ) 1 1 q
        rw [mul_one] at h
        exact mul_eq_left.mp h.symm
      map_mul' := fun g g' ↦ holonomy_mul g g' q }
  let G : (E → ℤˣ) →* ℤˣ :=
    { toFun := fun g ↦ ∏ e ∈ oddLinks Λ q, g e
      map_one' := by simp
      map_mul' := fun g g' ↦ by simp [prod_mul_distrib] }
  have h : F = G := MonoidHom.functions_ext _ F G fun e u ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl
    · rw [Pi.mulSingle_one, map_one, map_one]
    · change q.holonomy _ = ∏ e' ∈ oddLinks Λ q, (Pi.mulSingle e (-1) : E → ℤˣ) e'
      rw [holonomy_mulSingle]
      simp only [Pi.mulSingle_apply, prod_ite_eq', oddLinks, mem_filter, mem_univ, true_and]
  have h' : q.holonomy g = ∏ e ∈ oddLinks Λ q, g e := DFunLike.congr_fun h g
  rw [h', signMonomial]
  push_cast
  rfl

/-- **The Hamiltonian on wave functions**: `κ Σ_e (1 - X_e) - β Σ_p W_p` is the Hamiltonian of
independent spins in a transverse field, with the sum of the plaquette monomials as diagonal
term. -/
theorem signWave_hamiltonian (κ : ℝ) (β : ℂ) (ψ : StateSpace V E) :
    signWave V E (((κ : ℂ) • electricHamiltonian Λ - β • magneticHamiltonian Λ plaq) ψ) =
      fieldHamiltonian κ (fun g ↦ β * ∑ p, signMonomial (oddLinks Λ (plaq p).2) g)
        (signWave V E ψ) := by
  have hX : ∀ e g, signWave V E ((latticeSystem Λ).linkEmb e flip ψ) g =
      signWave V E ψ (g * Pi.mulSingle e (-1)) := fun e g ↦ by
    let σ : (V → Unit) × (E → ℤˣ) ≃ (V → Unit) × (E → ℤˣ) :=
      (Equiv.refl _).prodCongr (Equiv.mulRight (Pi.mulSingle e (-1)))
    have h := (configBasis V E).repr_apply_eq_of_apply_eq_basis
      ((latticeSystem Λ).linkEmb e flip) σ (fun q ↦ by
        rw [tensorBasisBasis_apply, tensorBasisBasis_apply]
        exact linkEmb_flip_tensorBasis Λ e q.2) ψ (fun _ ↦ (), g * Pi.mulSingle e (-1))
    rw [show σ (fun _ ↦ (), g * Pi.mulSingle e (-1)) = (fun _ ↦ (), g) by
      simp only [σ, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, Equiv.coe_mulRight,
        mul_assoc, ← Pi.mulSingle_mul, Int.units_mul_self, Pi.mulSingle_one, mul_one]] at h
    exact h
  have hW : ∀ p g, signWave V E ((latticeSystem Λ).wilsonLoop (plaq p).2 ψ) g =
      signMonomial (oddLinks Λ (plaq p).2) g * signWave V E ψ g := fun p g ↦ by
    have h := (configBasis V E).repr_apply_eq_mul_of_apply_eq_smul
      ((latticeSystem Λ).wilsonLoop (plaq p).2)
      (fun q ↦ ((((plaq p).2.holonomy q.2 : ℤˣ) : ℤ) : ℂ))
      (fun q ↦ by
        rw [tensorBasisBasis_apply]
        exact wilsonLoop_tensorBasis' Λ (plaq p).2 q.2) ψ (fun _ ↦ (), g)
    rw [holonomy_eq_signMonomial] at h
    exact h
  funext g
  simp only [electricHamiltonian, magneticHamiltonian, electric_eq, map_sub, map_one,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply, Module.End.one_apply, map_sum,
    map_smul, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, hX, hW,
    fieldHamiltonian_apply, sum_mul, mul_assoc]

/-- The translations of the signs by pure gauges. -/
def pureGauges : Set (E → ℤˣ) :=
  Set.range fun k : V → ℤˣ ↦ GroupElement.gaugeAct (Λ := Λ) k 1

/-- A state is gauge invariant exactly when its wave function is invariant under the translations
by pure gauges. -/
theorem mem_physical_iff_signWave (ψ : StateSpace V E) :
    ψ ∈ (latticeSystem Λ).physical ↔
      ∀ h ∈ pureGauges Λ, ∀ g, signWave V E ψ (g * h) = signWave V E ψ g := by
  rw [GaugeSystem.mem_physical_iff, GroupElement.gauge_invariant_iff]
  constructor
  · rintro H _ ⟨k, rfl⟩ g
    have h := H k (fun _ ↦ (), g)
    rw [gaugeAct_eq_mul, mul_comm] at h
    exact h
  · intro H k q
    have h := H _ ⟨k, rfl⟩ q.2
    rw [mul_comm, ← gaugeAct_eq_mul] at h
    exact h

omit [Fintype V] in
/-- The monomials invariant under pure gauges are those of the closed fluxes. -/
theorem isClosedFlux_of_signMonomial_eq_one [Finite V] (X : Finset E)
    (h : ∀ g ∈ pureGauges Λ, signMonomial X g = 1) :
    IsClosedFlux Λ fun e ↦ decide (e ∈ X) := by
  rw [← fluxChar_eq_one_iff]
  intro k
  rw [← h _ ⟨k, rfl⟩, fluxChar, signMonomial]
  simp only [decide_eq_true_eq]
  rw [prod_ite_mem, univ_inter]
  refine prod_congr rfl fun e _ ↦ ?_
  simp only [GroupElement.gaugeAct, Pi.one_apply, mul_one, Int.units_inv_eq_self]

omit [DecidableEq V] [Fintype V] in
/-- A plaquette monomial is invariant under pure gauges. -/
theorem signMonomial_oddLinks_pureGauges {x : V} (q : Λ.Path x x) {h : E → ℤˣ}
    (hh : h ∈ pureGauges Λ) (g : E → ℤˣ) :
    signMonomial (oddLinks Λ q) (g * h) = signMonomial (oddLinks Λ q) g := by
  obtain ⟨k, rfl⟩ := hh
  simp only [← holonomy_eq_signMonomial]
  rw [mul_comm, ← gaugeAct_eq_mul, holonomy_gaugeAct_loop]

omit [DecidableEq V] [Fintype V] in
/-- The Fourier coefficients of the plaquette term through one link sum to at most `|β|` times
the number of plaquettes that contain the link. -/
theorem signNorm_plaquettes_le (β : ℂ) (a : E) :
    signNorm {X | a ∈ X} (fun g ↦ β * ∑ p, signMonomial (oddLinks Λ (plaq p).2) g) ≤
      ‖β‖ * #{p | pathFlux Λ (plaq p).2 a} := by
  have h1 : (fun g ↦ β * ∑ p, signMonomial (oddLinks Λ (plaq p).2) g) =
      β • ∑ p, signMonomial (oddLinks Λ (plaq p).2) := by
    funext g
    simp
  rw [h1, signNorm_smul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (signNorm_sum_le _ _ _).trans (le_of_eq ?_)
  rw [card_filter, Nat.cast_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  have h2 : signCoeff (signMonomial (oddLinks Λ (plaq p).2)) =
      fun X ↦ if X = oddLinks Λ (plaq p).2 then 1 else 0 := by
    rw [← signCoeff_sum fun X ↦ if X = oddLinks Λ (plaq p).2 then (1 : ℂ) else 0]
    congr 1
    funext g
    simp
  rw [signNorm, h2]
  simp only [apply_ite norm, norm_one, norm_zero, sum_ite_eq', mem_filter, mem_univ, true_and]
  simp [oddLinks]

/-- **The gap of the `ℤ₂` gauge theory at strong coupling on an arbitrary lattice.** Let every
link lie in at most `n` plaquettes and let every nonempty closed electric flux have at least
`m > 0` links. If `n |β| (2 + t) ≤ 2 m κ t (1 - t)` with `0 ≤ t ≤ 1`, then
`κ Σ_e (1 - X_e) - β Σ_p W_p` has a gauge-invariant ground state `Ω` of energy `E₀`, and every
gauge-invariant eigenvector is a multiple of `Ω` or has an energy at least `E₀ + 2 m κ (1 - t)`. -/
theorem hasGroundStateGap_lattice {κ β t : ℝ} {m n : ℕ} (hκ : 0 < κ) (hm : 0 < m)
    (hmin : ∀ c : E → Bool, IsClosedFlux Λ c → (∃ e, c e) → m ≤ #{e | c e})
    (hn : ∀ e, #{p | pathFlux Λ (plaq p).2 e} ≤ n)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hβ : n * |β| * (2 + t) ≤ 2 * m * κ * t * (1 - t)) :
    HasGroundStateGap
      ((κ : ℂ) • electricHamiltonian Λ - (β : ℂ) • magneticHamiltonian Λ plaq)
      (latticeSystem Λ).physical (2 * m * κ * (1 - t)) := by
  obtain ⟨E₀, Ω, hΩ, hΩK, hE, hgap⟩ := exists_real_ground_fieldHamiltonian (κ := κ)
    (V := fun g ↦ (β : ℂ) * ∑ p, signMonomial (oddLinks Λ (plaq p).2) g) (m := m) (B := n * |β|)
    (t := t) (K := pureGauges Λ) hκ hm
    (fun X hX h ↦ by
      obtain ⟨e, he⟩ := nonempty_iff_ne_empty.mpr hX
      simpa using hmin _ (isClosedFlux_of_signMonomial_eq_one Λ X h) ⟨e, by simpa using he⟩)
    (fun g ↦ by simp [signMonomial])
    (fun h hh g ↦ by simp only [signMonomial_oddLinks_pureGauges Λ _ hh])
    (fun a ↦ (signNorm_plaquettes_le Λ plaq β a).trans (by
      rw [Complex.norm_real, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn a) (abs_nonneg β)))
    ht ht1 hβ
  refine ⟨E₀, (signWave V E).symm Ω, ?_, ?_, ?_, fun ψ hψ hψ0 μ hμ ↦ ?_⟩
  · rw [mem_physical_iff_signWave]
    simpa using hΩK
  · intro h
    refine hΩ 1 ?_
    rw [← (signWave V E).apply_symm_apply Ω, h, map_zero, Pi.zero_apply]
  · refine (signWave V E).injective ?_
    rw [signWave_hamiltonian, LinearEquiv.apply_symm_apply, hE, map_smul,
      LinearEquiv.apply_symm_apply]
  · have h1 := congrArg (signWave V E) hμ
    rw [signWave_hamiltonian, map_smul] at h1
    refine (hgap _ μ (fun h ↦ hψ0 ((signWave V E).map_eq_zero_iff.mp h))
      ((mem_physical_iff_signWave Λ ψ).mp hψ) h1).imp_left ?_
    rintro ⟨⟨c, hc⟩, hμ'⟩
    refine ⟨⟨c, (signWave V E).injective ?_⟩, hμ'⟩
    rw [hc, map_smul, LinearEquiv.apply_symm_apply]

/-- **The gap when every closed flux has at least four links and every link lies in at most `2 s`
plaquettes**: for `s |β| ≤ (2/5) κ` the gap is at least `8 (κ - s |β|)`. -/
theorem hasGroundStateGap_lattice_four {κ β : ℝ} (s : ℕ) (hκ : 0 < κ)
    (hmin : ∀ c : E → Bool, IsClosedFlux Λ c → (∃ e, c e) → 4 ≤ #{e | c e})
    (hn : ∀ e, #{p | pathFlux Λ (plaq p).2 e} ≤ 2 * s) (hβ : s * |β| ≤ 2 / 5 * κ) :
    HasGroundStateGap
      ((κ : ℂ) • electricHamiltonian Λ - (β : ℂ) • magneticHamiltonian Λ plaq)
      (latticeSystem Λ).physical (8 * (κ - s * |β|)) := by
  have ht0 : 0 ≤ s * |β| / κ := by positivity
  have ht1 : s * |β| / κ ≤ 2 / 5 := (div_le_iff₀ hκ).mpr hβ
  have hts : κ * (s * |β| / κ) = s * |β| := mul_div_cancel₀ _ hκ.ne'
  have h := hasGroundStateGap_lattice Λ plaq (β := β) (t := s * |β| / κ) (m := 4) hκ
    (by norm_num) hmin hn ht0 (by linarith) (by
      have h1 := mul_nonneg (mul_nonneg hκ.le ht0) (sub_nonneg.mpr ht1)
      push_cast
      calc _ = 2 * (κ * (s * |β| / κ)) * (2 + s * |β| / κ) := by rw [hts, mul_assoc 2]
        _ ≤ _ := by linarith)
  have h2 : 2 * ((4 : ℕ) : ℝ) * κ * (1 - s * |β| / κ) = 8 * (κ - s * |β|) := by
    push_cast
    linear_combination -8 * hts
  rwa [h2] at h

end Lattice

section Torus

variable {L : ℕ} [NeZero L]

/-- Every link of the torus lies in at most two plaquettes. -/
theorem card_pathFlux_squarePlaquette_le (e : (ZMod L × ZMod L) × Bool) :
    #{v : ZMod L × ZMod L | pathFlux (squareTorus L) (squarePlaquette v) e} ≤ 2 := by
  have hmem : ∀ v, pathFlux (squareTorus L) (squarePlaquette v) e →
      e ∈ (squarePlaquette v).links := fun v hv ↦ by
    by_contra h
    simp [pathFlux, Lattice.Path.flow_eq_zero_of_notMem_links _ h] at hv
  obtain ⟨⟨x, y⟩, b⟩ := e
  refine (card_le_card (t := {(x, y), if b then (x - 1, y) else (x, y - 1)})
    fun v hv ↦ ?_).trans card_le_two
  have h := hmem v (mem_filter.mp hv).2
  simp only [squarePlaquette, Lattice.Path.links, mem_insert, Prod.mk.injEq] at h
  obtain ⟨v₁, v₂⟩ := v
  cases b <;> simp_all [eq_sub_iff_add_eq]
  all_goals tauto

/-- **The gap of the `ℤ₂` gauge theory on the torus at strong coupling, uniformly in the size.**
For `κ > 0` and `|β| ≤ (2/5) κ`, and for every `L ≥ 4`, the Hamiltonian
`κ Σ_e (1 - X_e) - β Σ_p W_p` on the `L × L` torus has a unique gauge-invariant ground state, and
every other gauge-invariant energy exceeds the ground state energy by at least `8 (κ - |β|)`. At
`β = 0` this is the exact gap `8κ` of `LGT.Z2.strongCoupling_gap`. -/
theorem hasGroundStateGap_torus (hL : 4 ≤ L) {κ β : ℝ} (hκ : 0 < κ) (hβ : |β| ≤ 2 / 5 * κ) :
    HasGroundStateGap (couplings (L := L) κ β).interaction.hamiltonian
      (system (L := L)).physical (8 * (κ - |β|)) := by
  have h := hasGroundStateGap_lattice_four (squareTorus L) (squareTorusPlaquettes L) (β := β) 1 hκ
    (fun c hc hne ↦ four_le_card_of_isClosedFlux hL hc hne) card_pathFlux_squarePlaquette_le
    (by simpa using hβ)
  rw [Nat.cast_one, one_mul] at h
  rw [hamiltonian_eq]
  exact h

/-- **The gap on the torus of any size.** On a torus with `L ≤ 3` the shortest closed flux winds
around the torus and has fewer than four links. With no use of the length of the closed fluxes,
the gap above the unique gauge-invariant ground state is at least `2 (κ - 4 |β|)` for every
`L ≥ 1` and `|β| ≤ κ / 10`. -/
theorem hasGroundStateGap_torus_all {κ β : ℝ} (hκ : 0 < κ) (hβ : |β| ≤ κ / 10) :
    HasGroundStateGap (couplings (L := L) κ β).interaction.hamiltonian
      (system (L := L)).physical (2 * (κ - 4 * |β|)) := by
  have ht0 : 0 ≤ |β| / κ := by positivity
  have ht1 : |β| / κ ≤ 1 / 10 := (div_le_iff₀ hκ).mpr (by linarith)
  have hts : κ * (|β| / κ) = |β| := mul_div_cancel₀ _ hκ.ne'
  have h := hasGroundStateGap_lattice (squareTorus L) (squareTorusPlaquettes L) (β := β)
    (t := 4 * (|β| / κ)) (m := 1) hκ one_pos
    (fun c _ ⟨e, he⟩ ↦ card_pos.mpr ⟨e, by simpa using he⟩) card_pathFlux_squarePlaquette_le
    (by linarith) (by linarith) (by
      have h1 := mul_nonneg (mul_nonneg hκ.le ht0) (sub_nonneg.mpr ht1)
      push_cast
      calc _ = 2 * (κ * (|β| / κ)) * (2 + 4 * (|β| / κ)) := by rw [hts]
        _ ≤ _ := by linarith)
  have h2 : 2 * ((1 : ℕ) : ℝ) * κ * (1 - 4 * (|β| / κ)) = 2 * (κ - 4 * |β|) := by
    push_cast
    linear_combination -8 * hts
  rw [h2] at h
  rw [hamiltonian_eq]
  exact h

end Torus

section Rectangle

variable {m n : ℕ}

/-- Every link of the rectangle lies in at most two plaquettes. -/
theorem card_pathFlux_rectanglePlaquette_le (e : (Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n)) :
    #{p : Fin m × Fin n | pathFlux (squareRectangle m n) (rectanglePlaquette p) e} ≤ 2 := by
  have key : ∀ (f : Fin m × Fin n → Bool), (∀ p q, f p = f q →
      pathFlux (squareRectangle m n) (rectanglePlaquette p) e →
      pathFlux (squareRectangle m n) (rectanglePlaquette q) e → p = q) →
      #{p : Fin m × Fin n | pathFlux (squareRectangle m n) (rectanglePlaquette p) e} ≤ 2 :=
    fun f hf ↦ (card_le_card_of_injOn f (t := univ) (fun _ _ ↦ mem_univ _)
      fun p hp q hq h ↦ hf p q h (by simpa using hp) (by simpa using hq)).trans (by simp)
  simp only [pathFlux_rectanglePlaquette, decide_eq_true_eq] at key ⊢
  rcases e with ⟨i, b⟩ | ⟨a, j⟩
  · refine key (fun p ↦ decide (b = p.2.castSucc)) fun p q h hp hq ↦ ?_
    simp only [Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq, false_or, or_false,
      decide_eq_decide] at h hp hq
    simp only [Prod.ext_iff, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h hp hq ⊢
    omega
  · refine key (fun p ↦ decide (a = p.1.castSucc)) fun p q h hp hq ↦ ?_
    simp only [Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq, false_or,
      decide_eq_decide] at h hp hq
    simp only [Prod.ext_iff, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h hp hq ⊢
    omega

/-- **The gap on the open rectangle at strong coupling, uniformly in the size**: for `κ > 0` and
`|β| ≤ (2/5) κ`, on every `m × n` rectangle, the gauge-invariant ground state is unique and every
other gauge-invariant energy is at least `8 (κ - |β|)` above it. -/
theorem hasGroundStateGap_rectangle (m n : ℕ) {κ β : ℝ} (hκ : 0 < κ) (hβ : |β| ≤ 2 / 5 * κ) :
    HasGroundStateGap
      ((κ : ℂ) • electricHamiltonian (squareRectangle m n) -
        (β : ℂ) • magneticHamiltonian (squareRectangle m n) (rectanglePlaquettes m n))
      (latticeSystem (squareRectangle m n)).physical (8 * (κ - |β|)) := by
  have h := hasGroundStateGap_lattice_four (squareRectangle m n) (rectanglePlaquettes m n)
    (β := β) 1 hκ (fun c hc hne ↦ four_le_card_rectangle (isBridgeless_of_isClosedFlux _ hc) hne)
    card_pathFlux_rectanglePlaquette_le (by simpa using hβ)
  rw [Nat.cast_one, one_mul] at h
  exact h

end Rectangle

section Hypercubic

variable {d L : ℕ}

/-- **The gap on the open hypercubic lattice at strong coupling, in every dimension and uniformly
in the size.** The plaquettes `(x, μ, ν)` with `μ ≠ ν` list every square twice, once for each
orientation, so the coupling of a square is `β` when each term has the coupling `β / 2`. For
`κ > 0` and `(d - 1) |β| ≤ (2/5) κ` the gauge-invariant ground state is unique and every other
gauge-invariant energy is at least `8 (κ - (d - 1) |β|)` above it. -/
theorem hasGroundStateGap_hypercubicOpen (d L : ℕ) {κ β : ℝ} (hκ : 0 < κ)
    (hβ : (d - 1 : ℕ) * |β| ≤ 2 / 5 * κ) :
    HasGroundStateGap
      ((κ : ℂ) • electricHamiltonian (hypercubicOpen L d) - ((β / 2 : ℝ) : ℂ) •
        magneticHamiltonian (hypercubicOpen L d)
          fun p : HypercubicOpenPlaquetteIndex L d ↦ ⟨_, hypercubicOpenPlaquette p⟩)
      (latticeSystem (hypercubicOpen L d)).physical (8 * (κ - (d - 1 : ℕ) * |β|)) := by
  have hs : ((2 * (d - 1) : ℕ) : ℝ) * |β / 2| = (d - 1 : ℕ) * |β| := by
    rw [abs_div, abs_two]
    push_cast
    ring
  have h := hasGroundStateGap_lattice_four (hypercubicOpen L d)
    (fun p : HypercubicOpenPlaquetteIndex L d ↦ ⟨_, hypercubicOpenPlaquette p⟩) (β := β / 2)
    (2 * (d - 1)) hκ
    (fun c hc hne ↦ four_le_card_hypercubicOpen (isBridgeless_of_isClosedFlux _ hc) hne)
    (fun e ↦ by
      refine (card_le_card fun p hp ↦ ?_).trans
        ((card_filter_mem_links_hypercubicOpenPlaquette_le e).trans (by omega))
      rw [mem_filter] at hp ⊢
      refine ⟨hp.1, ?_⟩
      by_contra h
      have hp2 := hp.2
      simp [pathFlux, Lattice.Path.flow_eq_zero_of_notMem_links _ h] at hp2)
    (by rw [hs]; exact hβ)
  rw [hs] at h
  exact h

end Hypercubic

end Z2

end LGT

end
