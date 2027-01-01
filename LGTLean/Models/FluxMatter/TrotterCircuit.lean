/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.UniformTrotter
import LGTLean.Reduction.UniformTrotter.HoppingCircuit

/-!
# `U(1)` gauge theory with fermions as a circuit of local gates

One step of length `τ` of the digital simulation of the Kogut–Susskind Hamiltonian of `U(1)` gauge
theory with fermionic matter (`LGTLean/Models/FluxMatter/UniformTrotter.lean`) is the circuit of

* the electric gates `e^{-i τ g² l_e² / 4}` of the links and the mass gates `e^{-i τ m_v n_v / 2}`
  of the vertices, all of them phases;
* the plaquette gates `e^{i τ (U_p + U_p†) / (2g²)}`, which commute;
* the hopping gates `e^{-i τ k_e / 2}`, `k_e = t_e ψ†_x U_e ψ_y + h.c.`, of the links in some order,
  and again in the opposite order;
* the electric gates and the mass gates a second time

(`LGT.FluxMatter.circuitStep`): `4 |E| + 2 |V| + |P|` gates. The gates of the links, the vertices
and the plaquettes are exact in any order (`LGT.FluxMatter.circuitStep_eq`). The hopping gates of
links with a common vertex do not commute, but the hopping terms are bounded and do not contain the
coupling, so that the splitting costs at most `(2/3) |E| D² κ³ τ³` in each step, `D` the largest
number of links that share an end with one link, itself included, and `κ` a bound of the `|t_e|`.
With the error of the product formula the circuit of `r` steps, `t = rτ`, `n q τ ≤ 1`, satisfies

`‖S(τ)^r u(0) - u(t)‖ ≤ t τ² ((nq/2 + κ (nq/2 + Γ + 4μ² + κ) + D κ² (1 + 2μ + κ))
  (ω + (Γ + 2κ) |E| + 2 Γ q |P| + 2 μ |V|) + (2/3) D² κ³ |E|) ‖u(0)‖`,  `Γ = max(1, g²)`,

on every evolution `u` of energy at most `ω` above the ground state
(`LGT.FluxMatter.norm_circuit_evolution_sub_le`). For `g ≤ 1` the number of gates for a given error
does not depend on the coupling. For a general initial state `ψ` in the domain of `H`, compared with
the dynamics `e^{-i t H}` of `LGTLean/Reduction/Propagator.lean`, the bound contains
`‖(H + |P|/g²) ψ‖ / ‖ψ‖` in the place of `ω` (`LGT.FluxMatter.norm_circuit_propagator_sub_le`).

The hopping gates of links without a common vertex commute, the parity strings of the fermions
included (`LGT.FluxMatter.commute_hoppingGate`). If the order of the links follows a proper edge
colouring of the lattice, the depth of the circuit in these gates is therefore independent of the
volume. A hopping gate rotates pairs of configurations by the angle `|t_e| s`
(`LGT.FluxMatter.hoppingGate_apply`).

The gates are local in the fermions. On qubits a hopping gate carries the parity string between its
two vertices, whose length depends on the order of the vertices. The file makes no statement on the
cost of the strings, nor on the truncation of the fluxes to a finite register, which is done for the
theory without matter in `LGTLean/Examples/CompactQEDCircuit.lean`.

Sources: the Hamiltonian is that of arXiv:1503.02312 (lines 450–530 and 1960–2010); the digital
simulation by gates of the separate terms is that of arXiv:1607.03656. The bound is the library's
own statement.

## Main definitions

* `LGT.FluxMatter.linkGate`, `LGT.FluxMatter.massGate`, `LGT.FluxMatter.hoppingGate` — the gates;
  the plaquette gate is `LGT.UniformTrotter.cellGate`.
* `LGT.FluxMatter.circuitStep` — one step.

## Main results

* `LGT.FluxMatter.hoppingGate_apply` — the action of a hopping gate.
* `LGT.FluxMatter.commute_hoppingGate` — hopping gates of disjoint links commute.
* `LGT.FluxMatter.norm_circuitStep_pow_sub_le` — the error of the splitting of the hopping terms.
* `LGT.FluxMatter.norm_circuit_propagator_sub_le` — **the error of the circuit, uniformly in the
  coupling**.
* `LGT.FluxMatter.norm_circuit_evolution_sub_le` — the same in terms of the energies above the
  ground state.
-/

open scoped ComplexConjugate lp

noncomputable section

namespace LGT

namespace FluxMatter

open FluxTail UniformTrotter

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-! ### The gates -/

variable (V) in
/-- **The gate of the electric energy of one link**, `e^{-i s (g²/2) l_e²}`: a phase that depends on
the flux of `e`. -/
def linkGate (g : ℝ) (e : E) (s : ℝ) :
    ℓ²((V → Bool) × (E → ℤ), ℂ) →L[ℂ] ℓ²((V → Bool) × (E → ℤ), ℂ) :=
  phase (fun c ↦ g ^ 2 / 2 * (c.2 e : ℝ) ^ 2) s

variable (E) in
/-- **The gate of the mass of one vertex**, `e^{-i s m_v n_v}`: a phase that depends on the
occupation of `v`. -/
def massGate (m : V → ℝ) (v : V) (s : ℝ) :
    ℓ²((V → Bool) × (E → ℤ), ℂ) →L[ℂ] ℓ²((V → Bool) × (E → ℤ), ℂ) :=
  phase (fun c ↦ m v * if c.1 v then 1 else 0) s

variable [Fintype V] [LinearOrder V] (Λ : Lattice V E) {P : Type*} [Fintype P]
  (plaq : P → Σ x : V, Λ.Path x x) (g : ℝ) (m : V → ℝ) (t : E → ℂ)

/-- **The gate of the hopping term of one link**, `e^{-i s (t_e ψ†_x U_e ψ_y + h.c.)}`. -/
def hoppingGate (e : E) (s : ℝ) :
    ℓ²((V → Bool) × (E → ℤ), ℂ) →L[ℂ] ℓ²((V → Bool) × (E → ℤ), ℂ) :=
  expI (hoppingEnergy Λ t e) s

/-- The gates of time `s` of the diagonal energies: one for every link of the list `lE` and one for
every vertex of `lV`. -/
def diagonalCircuit (lE : List E) (lV : List V) (s : ℝ) :
    ℓ²((V → Bool) × (E → ℤ), ℂ) →L[ℂ] ℓ²((V → Bool) × (E → ℤ), ℂ) :=
  (lE.map fun e ↦ linkGate V g e s).prod * (lV.map fun v ↦ massGate E m v s).prod

/-- **One step of the digital simulation**: the diagonal gates for the time `τ/2`, the plaquette
gates for the time `τ`, the hopping gates for the time `τ/2` in the order of the list `lK` and in
the opposite one, and the diagonal gates again. -/
def circuitStep (lE : List E) (lV : List V) (lP : List P) (lK : List E) (τ : ℝ) :
    ℓ²((V → Bool) × (E → ℤ), ℂ) →L[ℂ] ℓ²((V → Bool) × (E → ℤ), ℂ) :=
  diagonalCircuit g m lE lV (τ / 2) *
    ((lP.map fun p ↦ cellGate g (plaq p).2.flow τ).prod *
      ((lK.map fun e ↦ hoppingGate Λ t e (τ / 2)).prod *
        (lK.map fun e ↦ hoppingGate Λ t e (τ / 2)).reverse.prod)) *
          diagonalCircuit g m lE lV (τ / 2)

variable [Fintype E] {Λ plaq g m t}

omit [Fintype E] in
theorem hopGate_matterHopping {κ μ : ℝ} {hκ0 : 0 ≤ κ} {hκ : ∀ e, ‖t e‖ ≤ κ} {hμ0 : 0 ≤ μ}
    {hμ : ∀ v, |m v| ≤ μ} (e : E) (s : ℝ) :
    (matterHopping Λ m t hκ0 hκ hμ0 hμ).hopGate e s = hoppingGate Λ t e s :=
  congrArg (expI · s) (hop_matterHopping e)

omit [Fintype E] in
/-- **The hopping gate rotates pairs of configurations**: it does nothing if the ends of the link
are both empty or both occupied, and otherwise rotates the two configurations that the hop connects
by the angle `|t_e| s`. Apart from the Jordan–Wigner sign it depends on the two occupations and
changes the flux of the link only. -/
theorem hoppingGate_apply [Finite E] {e : E} (ht : t e ≠ 0) (s : ℝ)
    (ψ : ℓ²((V → Bool) × (E → ℤ), ℂ)) (c : (V → Bool) × (E → ℤ)) :
    hoppingGate Λ t e s ψ c = if hopCoeff Λ t e c.1 = 0 then ψ c else
      Real.cos (‖t e‖ * s) * ψ c - Complex.I * (Real.sin (‖t e‖ * s) / ‖t e‖) *
        (hopCoeff Λ t e c.1 * ψ (hopPerm (Λ.src e) (Λ.dst e) e c)) := by
  cases nonempty_fintype E
  rw [← (hopGate_matterHopping e s : (masslessHopping Λ t).hopGate e s = _)]
  exact (masslessHopping Λ t).hopGate_apply (norm_ne_zero_iff.2 ht)
    (fun c ↦ hopCoeff_eq_zero_or Λ t e c.1) s ψ c

omit [Fintype E] in
/-- **The hopping gates of links without a common vertex commute.** So the gates of a set of
pairwise disjoint links can be applied at the same time; with the links in the order of a proper
edge colouring, the hopping gates of a step form at most twice as many layers as there are
colours. -/
theorem commute_hoppingGate [Finite E] {e e' : E}
    (hd : Disjoint {Λ.src e, Λ.dst e} ({Λ.src e', Λ.dst e'} : Finset V)) (s s' : ℝ) :
    Commute (hoppingGate Λ t e s) (hoppingGate Λ t e' s') := by
  cases nonempty_fintype E
  rw [← (hopGate_matterHopping e s : (masslessHopping Λ t).hopGate e s = _),
    ← (hopGate_matterHopping e' s' : (masslessHopping Λ t).hopGate e' s' = _)]
  exact (masslessHopping Λ t).commute_hopGate (fun c ↦ ⟨(matterHopping_comm hd c).1,
    (matterHopping_comm hd c).2.1⟩) s s'

/-! ### The step -/

omit [Fintype P] in
/-- The diagonal gates of all links and all vertices, in any order, are the phase of the electric
energy and the mass term. -/
theorem diagonalCircuit_eq {lE : List E} (hE : lE.Nodup) (hE' : ∀ e, e ∈ lE) {lV : List V}
    (hV : lV.Nodup) (hV' : ∀ v, v ∈ lV) (s : ℝ) :
    diagonalCircuit g m lE lV s = phase (hopData Λ plaq g m t).diag s := by
  rw [diagonalCircuit]
  simp only [linkGate, massGate]
  rw [← phase_sum _ s hE hE', ← phase_sum _ s hV hV', ← phase_add]
  congr 1
  funext c
  rw [← Finset.mul_sum]
  rfl

/-- **The step of the circuit** is the step of the product formula in which the evolution of the
hopping terms is replaced by the circuit of their gates. The gates of the links, the vertices and
the plaquettes are exact, in any order. -/
theorem circuitStep_eq {κ μ : ℝ} {hκ0 : 0 ≤ κ} {hκ : ∀ e, ‖t e‖ ≤ κ} {hμ0 : 0 ≤ μ}
    {hμ : ∀ v, |m v| ≤ μ} {lE : List E} (hE : lE.Nodup) (hE' : ∀ e, e ∈ lE) {lV : List V}
    (hV : lV.Nodup) (hV' : ∀ v, v ∈ lV) {lP : List P} (hP : lP.Nodup) (hP' : ∀ p, p ∈ lP)
    (lK : List E) (τ : ℝ) :
    circuitStep Λ plaq g m t lE lV lP lK τ = phase (hopData Λ plaq g m t).diag (τ / 2) *
      (expI (∑ p, cellEnergy g (plaq p).2.flow) τ *
        (matterHopping Λ m t hκ0 hκ hμ0 hμ).hopCircuit lK τ) *
          phase (hopData Λ plaq g m t).diag (τ / 2) := by
  rw [circuitStep, diagonalCircuit_eq (Λ := Λ) (plaq := plaq) (t := t) hE hE' hV hV',
    expI_sum (fun p p' ↦ commute_cellEnergy g _ _) τ hP hP', FluxHopping.hopCircuit]
  simp only [hopGate_matterHopping]
  rfl

variable {n q D : ℕ}

/-- The error of the splitting of the hopping terms into their gates, `r` steps. -/
theorem norm_circuitStep_pow_sub_le {κ μ : ℝ} (hκ0 : 0 ≤ κ) (hκ : ∀ e, ‖t e‖ ≤ κ)
    (hμ0 : 0 ≤ μ) (hμ : ∀ v, |m v| ≤ μ) (hD : ∀ e, (Finset.univ.filter fun e' ↦
      ¬Disjoint {Λ.src e, Λ.dst e} ({Λ.src e', Λ.dst e'} : Finset V)).card ≤ D)
    {lE lK : List E} (hE : lE.Nodup) (hE' : ∀ e, e ∈ lE) (hK : lK.Nodup) (hK' : ∀ e, e ∈ lK)
    {lV : List V} (hV : lV.Nodup) (hV' : ∀ v, v ∈ lV) {lP : List P} (hP : lP.Nodup)
    (hP' : ∀ p, p ∈ lP) {τ : ℝ} (hτ : 0 ≤ τ) (r : ℕ) (ψ : ℓ²((V → Bool) × (E → ℤ), ℂ)) :
    ‖(circuitStep Λ plaq g m t lE lV lP lK τ ^ r) ψ -
        (strangStep (hopData Λ plaq g m t).diag (hoppingPart (hopData Λ plaq g m t)) τ ^ r) ψ‖ ≤
      r * τ * τ ^ 2 * (2 / 3 * D ^ 2 * κ ^ 3 * Fintype.card E) * ‖ψ‖ := by
  have h := (matterHopping Λ m t hκ0 hκ hμ0 hμ).norm_pow_hopCircuit_sub_le
    (isLocal_matterHopping hD) hK hK' (hopData Λ plaq g m t).diag
    (norm_expI_apply (isSelfAdjoint_sum Finset.univ fun p _ ↦
      isSelfAdjoint_cellEnergy g (plaq p).2.flow) τ) τ r ψ
  rw [← circuitStep_eq hE hE' hV hV' hP hP', op_matterHopping, ← strangStep_eq,
    abs_of_nonneg hτ] at h
  refine h.trans (le_of_eq ?_)
  change r * (2 / 3 * Fintype.card E * D ^ 2 * κ ^ 3 * τ ^ 3) * _ = _
  ring

/-- **The error of the digital simulation of `U(1)` gauge theory with fermions, for a general
initial state.** Under the hypotheses of `LGT.FluxMatter.norm_trotter_propagator_sub_le`, let one
step be the circuit of the gates of single links, vertices, plaquettes and hops, each kind in any
order, and let `U(s) = e^{-i s H}` be the dynamics with no truncation of the fluxes. For `ψ` in the
domain of `H` with `‖(H + |P|/g²) ψ‖ ≤ 𝓔 ‖ψ‖`, `r` steps with `n q τ ≤ 1` satisfy, for
`Γ = max(1, g²)`,

`‖S(τ)^r ψ - U(rτ) ψ‖ ≤ (rτ) τ² ((nq/2 + κ (nq/2 + Γ + 4μ² + κ) + D κ² (1 + 2μ + κ))
  (𝓔 + κ |E| + μ |V| + Γ (|E| + q |P|) / 2) + (2/3) D² κ³ |E|) ‖ψ‖`.

The last term is the error of the splitting of the hopping terms; it does not contain the
coupling. The bound is the library's own statement. -/
theorem norm_circuit_propagator_sub_le (hg : g ≠ 0) {κ μ : ℝ} (hκ0 : 0 ≤ κ) (hκ : ∀ e, ‖t e‖ ≤ κ)
    (hμ0 : 0 ≤ μ) (hμ : ∀ v, |m v| ≤ μ) (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) (hn1 : 1 ≤ n)
    (hn : ∀ e, (Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n) (hq2 : 2 ≤ q)
    (hq : ∀ p, (plaq p).2.length ≤ q) (hD : ∀ e, (Finset.univ.filter fun e' ↦
      ¬Disjoint {Λ.src e, Λ.dst e} ({Λ.src e', Λ.dst e'} : Finset V)).card ≤ D)
    {ψ h : ℓ²((V → Bool) × (E → ℤ), ℂ)} (hh : ∀ x, h x = (hopData Λ plaq g m t).act ψ x) {𝓔 : ℝ}
    (h𝓔 : 0 ≤ 𝓔) (hE𝓔 : ‖h + ((Fintype.card P / g ^ 2 : ℝ) : ℂ) • ψ‖ ≤ 𝓔 * ‖ψ‖) {τ : ℝ}
    (hτ : 0 ≤ τ) (hτ1 : n * q * τ ≤ 1)
    {lE lK : List E} (hE : lE.Nodup) (hE' : ∀ e, e ∈ lE) (hK : lK.Nodup) (hK' : ∀ e, e ∈ lK)
    {lV : List V} (hV : lV.Nodup) (hV' : ∀ v, v ∈ lV) {lP : List P} (hP : lP.Nodup)
    (hP' : ∀ p, p ∈ lP) (r : ℕ) :
    ‖(circuitStep Λ plaq g m t lE lV lP lK τ ^ r) ψ -
        (hopData Λ plaq g m t).propagator (r * τ) ψ‖ ≤
      r * τ * τ ^ 2 * ((n * q / 2 + κ * (n * q / 2 + max 1 (g ^ 2) + 4 * μ ^ 2 + κ) +
          D * κ ^ 2 * (1 + 2 * μ + κ)) *
        (𝓔 + κ * Fintype.card E + μ * Fintype.card V +
          max 1 (g ^ 2) * (Fintype.card E + q * Fintype.card P) / 2) +
            2 / 3 * D ^ 2 * κ ^ 3 * Fintype.card E) * ‖ψ‖ := by
  have h2 := norm_trotter_propagator_sub_le hg hκ0 hκ hμ0 hμ hflow hn1 hn hq2 hq hD hh h𝓔 hE𝓔 hτ
    hτ1 r
  have h3 := norm_circuitStep_pow_sub_le (plaq := plaq) (g := g) hκ0 hκ hμ0 hμ hD hE hE' hK hK' hV
    hV' hP hP' hτ r ψ
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h3 h2).trans (le_of_eq ?_))
  ring

/-- **The error of the digital simulation of `U(1)` gauge theory with fermions, uniformly in the
coupling.** Under the hypotheses of `LGT.FluxMatter.norm_trotter_evolution_sub_le`, let one step be
the circuit of the gates of single links, vertices, plaquettes and hops, each kind in any order.
Then `r` steps with `n q τ ≤ 1` satisfy, for `Γ = max(1, g²)`,

`‖S(τ)^r u(0) - u(rτ)‖ ≤ (rτ) τ² ((nq/2 + κ (nq/2 + Γ + 4μ² + κ) + D κ² (1 + 2μ + κ))
  (ω + (Γ + 2κ) |E| + 2 Γ q |P| + 2 μ |V|) + (2/3) D² κ³ |E|) ‖u(0)‖`.

The last term is the error of the splitting of the hopping terms; it does not contain the
coupling. The bound is the library's own statement. -/
theorem norm_circuit_evolution_sub_le (hg : g ≠ 0) {E₀ ω κ μ : ℝ}
    (hE₀ : (hopData Λ plaq g m t).IsLowerBound E₀) (hκ0 : 0 ≤ κ) (hκ : ∀ e, ‖t e‖ ≤ κ)
    (hμ0 : 0 ≤ μ) (hμ : ∀ v, |m v| ≤ μ) (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) (hn1 : 1 ≤ n)
    (hn : ∀ e, (Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n) (hq2 : 2 ≤ q)
    (hq : ∀ p, (plaq p).2.length ≤ q) (hD : ∀ e, (Finset.univ.filter fun e' ↦
      ¬Disjoint {Λ.src e, Λ.dst e} ({Λ.src e', Λ.dst e'} : Finset V)).card ≤ D) (hω : 0 ≤ ω)
    {ι : Type*} [Fintype ι] {ψ : ι → ℓ²((V → Bool) × (E → ℤ), ℂ)} (ho : Orthonormal ℂ ψ)
    {ε : ι → ℝ} (hε : ∀ i x, (hopData Λ plaq g m t).act (ψ i) x = ε i * ψ i x)
    (h1 : ∀ i, ε i ≤ E₀ + ω) (c : ι → ℂ) {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : n * q * τ ≤ 1)
    {lE lK : List E} (hE : lE.Nodup) (hE' : ∀ e, e ∈ lE) (hK : lK.Nodup) (hK' : ∀ e, e ∈ lK)
    {lV : List V} (hV : lV.Nodup) (hV' : ∀ v, v ∈ lV) {lP : List P} (hP : lP.Nodup)
    (hP' : ∀ p, p ∈ lP) (r : ℕ) :
    ‖(circuitStep Λ plaq g m t lE lV lP lK τ ^ r) (evolution ψ ε c 0) -
        evolution ψ ε c (r * τ)‖ ≤
      r * τ * τ ^ 2 * ((n * q / 2 + κ * (n * q / 2 + max 1 (g ^ 2) + 4 * μ ^ 2 + κ) +
          D * κ ^ 2 * (1 + 2 * μ + κ)) *
        (ω + (max 1 (g ^ 2) + 2 * κ) * Fintype.card E + 2 * max 1 (g ^ 2) * q * Fintype.card P +
          2 * μ * Fintype.card V) + 2 / 3 * D ^ 2 * κ ^ 3 * Fintype.card E) *
            ‖evolution ψ ε c 0‖ := by
  have h2 := norm_trotter_evolution_sub_le hg hE₀ hκ0 hκ hμ0 hμ hflow hn1 hn hq2 hq hD hω ho hε h1
    c hτ hτ1 r
  have h3 := norm_circuitStep_pow_sub_le (plaq := plaq) (g := g) hκ0 hκ hμ0 hμ hD hE hE' hK hK' hV
    hV' hP hP' hτ r (evolution ψ ε c 0)
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h3 h2).trans (le_of_eq ?_))
  ring

end FluxMatter

end LGT
