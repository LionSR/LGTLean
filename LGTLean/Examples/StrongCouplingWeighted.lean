/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.StrongCouplingUntruncated
import LGTLean.Gauge.PathNodup
import LGTLean.Gauge.ShortestPath
import LGTLean.Models.FluxMatter.FluxCutoff
import LGTLean.Models.PureFlux.WeightedLinks

/-!
# Mass gap and linear confinement of abelian theories with bounded link operators

The pure Kogut–Susskind Hamiltonian of an abelian group on a finite lattice,

  `H = Σ_e f_e(l_e) + Σ_p (β_p U_p + β̄_p U_p†)`,

for links whose operators are not unitary (`LGTLean/Models/PureFlux/WeightedLinks.lean`): the link
variable of `e` sends the flux `|m⟩` to `w_e(m) |m + u⟩` with `|w_e(m)| ≤ 1`, that is, it has
operator norm at most one, and the reverse link variable is its adjoint. The flux of `e` takes
values in a finite set `K_e ∋ 0`, and the electric energy vanishes at the flux `0` and is at least
`Δ > 0` at the other fluxes of `K_e`. If the plaquettes have at most `k` links, at most `d` of them
contain a link, `|β_p| ≤ b` and

  `4 e b d (k + 1) ≤ Δ`,  `δ = Δ - 4 e b d ≥ Δ k / (k + 1)`,

then (`LGT.StrongCoupling.IsWeakPlaquette.strongCoupling`)

* the least energy `E₀` is attained on the states without charges, which are the gauge-invariant
  states (`LGT.PureFlux.weightedSystem_physical`), and is a simple eigenvalue;
* the second eigenvalue on the gauge-invariant states is at least `E₀ + δ n`, `n` the least number
  of links of a nonzero closed flux: four on the hypercubic torus of side at least four;
* the energy with static charges `±q ≠ 0` at `x ≠ y` is at least `E₀ + δ n` if every path from `x`
  to `y` has at least `n` links.

The constants do not depend on the size of the lattice, on the sets `K_e`, or on the weights: they
are uniform in the size of the links. The links may differ from each other. Examples are the links
of `U(1)` truncated to `|m| ≤ M`, the links of the `ℤ_N` theory with their clock energy, the spin
links of the spin-gauge model for every integer spin
(`LGTLean/Examples/SpinGaugeStrongCoupling.lean`), and quantum links in the basis of the electric
field, provided one flux of the link has an electric energy below all others by `Δ`. This excludes
half-integer spins with the energy `L_z²`, whose least value belongs to two fluxes.

Eigenvalues are the min–max values `LGT.Compression.minMaxValue` on the finite set of fluxes. If the
link variables vanish on the transitions that leave the sets `K_e`, as for the examples above, `H`
preserves the span of these fluxes and they are eigenvalues of `H`.

**Scope restriction (strong coupling, fixed lattice spacing):** nothing is said about weak coupling
or a continuum limit.

The Hamiltonian is that of arXiv:1503.02312v2, `eq:abKS` (line 726) and `eq:HSG` (lines
1895–1898). The source treats strong coupling at the order zero in the magnetic term (lines
1075–1157); the statements here are at nonzero magnetic coupling and are not statements of the
source, see `docs/paper-gaps/zcr16_strong_coupling_string_tension.tex`.

## Main definitions

* `LGT.StrongCoupling.IsWeakPlaquette` — the hypotheses above.

## Main results

* `LGT.StrongCoupling.IsWeakPlaquette.exists_isConfiningVacuum` — there is a confining vacuum.
* `LGT.StrongCoupling.IsWeakPlaquette.strongCoupling` — the vacuum energy, the mass gap and linear
  confinement for the eigenvalues.
* `LGT.StrongCoupling.IsWeakPlaquette.hypercubic` — on the hypercubic torus.
-/

open ManyBody LGT.Compression LGT.AbelianFlux LGT.PureFlux LGT.ZNLimit Real

noncomputable section

namespace LGT

namespace StrongCoupling

variable {V E F P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype P]
  [AddCommGroup F] {G : Type*} [Group G]

/-- **The Hamiltonian** `Σ_e f_e(l_e) + Σ_p (β_p U_p + β̄_p U_p†)` with weighted links. -/
abbrev weightedKS (χ : Multiplicative F →* G →* ℂˣ) (u : F) {c : G →* ℂˣ}
    (hc : χ (Multiplicative.ofAdd u) = c) (Λ : Lattice V E) (w w' : E → F → ℂ)
    (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (f : E → F → ℝ) :
    Module.End ℂ ((E → F) →₀ ℂ) :=
  weightedHamiltonian χ u hc Λ w w' (withReverse Λ plaq) (Sum.elim β fun p ↦ star (β p))
    fun e m ↦ (f e m : ℂ)

/-- **An abelian theory with link operators of norm at most one at strong coupling**: the reverse
link variables are the adjoints of the link variables, whose matrix elements `w` are bounded by one;
the electric energy `f` of a link vanishes at the flux `0` and is at least `Δ > 0` at the other
fluxes of the finite set `K e`; the couplings of the plaquettes are at most `b`; the plaquettes have
at most `k` links, at most `d` of them contain a link, and `4 e b d (k + 1) ≤ Δ`. -/
structure IsWeakPlaquette (Λ : Lattice V E) (u : F) (w w' : E → F → ℂ) (K : E → Finset F)
    (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (f : E → F → ℝ) (Δ b : ℝ) (k d : ℕ) : Prop where
  /-- The reverse link variable is the adjoint of the link variable. -/
  adjoint : ∀ e m, w' e (m + u) = star (w e m)
  /-- The link variables have norm at most one. -/
  norm_le : ∀ e m, ‖w e m‖ ≤ 1
  /-- The flux zero is allowed on every link. -/
  zero_mem : ∀ e, 0 ∈ K e
  /-- The flux zero has no electric energy. -/
  energy_zero : ∀ e, f e 0 = 0
  /-- The electric energy of every other flux is at least `Δ`. -/
  le_energy : ∀ e, ∀ m ∈ K e, m ≠ 0 → Δ ≤ f e m
  /-- The gap of a link is positive. -/
  pos : 0 < Δ
  /-- The bound of the couplings is not negative. -/
  nonneg : 0 ≤ b
  /-- The couplings of the plaquettes are at most `b`. -/
  coupling_le : ∀ p, ‖β p‖ ≤ b
  /-- Links of a plaquette. -/
  one_le : 1 ≤ k
  /-- A plaquette has at most `k` links. -/
  card_links_le : ∀ p, (plaq p).2.links.card ≤ k
  /-- A link lies in at most `d` plaquettes. -/
  card_plaquettes_le : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ d
  /-- The magnetic term is weak. -/
  weak : 4 * exp 1 * b * d * (k + 1) ≤ Δ

namespace IsWeakPlaquette

variable {χ : Multiplicative F →* G →* ℂˣ} {u : F} {c : G →* ℂˣ}
  {hc : χ (Multiplicative.ofAdd u) = c} {Λ : Lattice V E} {w w' : E → F → ℂ} {K : E → Finset F}
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {f : E → F → ℝ} {Δ b : ℝ} {k d : ℕ}

omit [Fintype V] [DecidableEq V] in
theorem zero_mem_piFinset (h : IsWeakPlaquette Λ u w w' K plaq β f Δ b k d) :
    (0 : E → F) ∈ Fintype.piFinset K :=
  Fintype.mem_piFinset.2 h.zero_mem

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- The energy of an excited link is at least `Δ k / (k + 1)`. -/
theorem le_sub (h : IsWeakPlaquette Λ u w w' K plaq β f Δ b k d) :
    Δ * (k / (k + 1)) ≤ Δ - 4 * exp 1 * b * d := by
  have h1 : 4 * exp 1 * b * d ≤ Δ / (k + 1) := by
    rw [le_div_iff₀ (by positivity)]
    exact h.weak
  have h2 : Δ * (k / (k + 1)) = Δ - Δ / (k + 1) := by field_simp; ring
  linarith

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem sub_nonneg (h : IsWeakPlaquette Λ u w w' K plaq β f Δ b k d) :
    0 ≤ Δ - 4 * exp 1 * b * d :=
  (mul_nonneg h.pos.le (by positivity)).trans h.le_sub

omit [Fintype V] [Fintype P] in
theorem isDivergenceFree_flow [Finite V] (u : F) (plaq : P → Σ x : V, Λ.Path x x)
    (p : P) :
    Λ.IsDivergenceFree fun e ↦ (plaq p).2.flow e • u := fun v ↦ by
  rw [Lattice.divergence_zsmul_right, (plaq p).2.divergence_flow_loop, zero_smul]

omit [Fintype V] [Fintype E] [Fintype P] in
/-- The matrix elements of the Wilson loops of a plaquette and of its reverse, with their
couplings. -/
theorem smul_wilsonLoop_single [Finite V] [Finite E] (hc : χ (Multiplicative.ofAdd u) = c)
    (p : P ⊕ P) (l : E → F) :
    (Sum.elim β (fun p ↦ star (β p)) p • (weightedSystem χ u hc Λ w w').wilsonLoop
        (withReverse Λ plaq p).2) (Finsupp.single l 1) =
      Finsupp.single (l + fun e ↦ (withReverse Λ plaq p).2.flow e • u)
        (Sum.elim β (fun p ↦ star (β p)) p * pathWeight u w w' (withReverse Λ plaq p).2 l) := by
  rw [LinearMap.smul_apply, weightedSystem_wilsonLoop_single, Finsupp.smul_single, smul_eq_mul]

/-- **The Hamiltonian is symmetric.** -/
theorem isHermitianKernel (h : IsWeakPlaquette Λ u w w' K plaq β f Δ b k d) :
    IsHermitianKernel (weightedKS χ u hc Λ w w' plaq β f) := by
  classical
  rw [weightedKS, weightedHamiltonian_eq]
  refine .add (isHermitianKernel_diagEnd fun l ↦ by
    simp only [map_sum, Complex.conj_ofReal]) ?_
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine .sum _ fun p _ l l' ↦ ?_
  have key : ∀ l l', (β p • (weightedSystem χ u hc Λ w w').wilsonLoop (plaq p).2)
      (Finsupp.single l 1) l' = star ((star (β p) • (weightedSystem χ u hc Λ w w').wilsonLoop
        (plaq p).2.reverse) (Finsupp.single l' 1) l) := fun l l' ↦ by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, weightedSystem_wilsonLoop_single,
      weightedSystem_wilsonLoop_single, Finsupp.smul_single, Finsupp.smul_single,
      Finsupp.single_apply, Finsupp.single_apply]
    have h1 : (l' + fun e ↦ (plaq p).2.reverse.flow e • u) = l ↔
        (l + fun e ↦ (plaq p).2.flow e • u) = l' := by
      have h2 : (fun e ↦ (plaq p).2.reverse.flow e • u) = -fun e ↦ (plaq p).2.flow e • u := by
        funext e; simp [Lattice.Path.flow_reverse]
      rw [h2, ← sub_eq_add_neg, sub_eq_iff_eq_add, eq_comm]
    have h' : l = l' + (fun e ↦ (plaq p).2.reverse.flow e • u) ↔
        l' = l + (fun e ↦ (plaq p).2.flow e • u) :=
      eq_comm.trans (h1.trans eq_comm)
    simp only [h']
    split_ifs with h2
    · rw [h2, pathWeight_reverse h.adjoint, smul_eq_mul, smul_eq_mul, star_mul', star_star,
        star_star]
    · exact (star_zero _).symm
  simp only [Sum.elim_inl, Sum.elim_inr, withReverse]
  rw [LinearMap.add_apply, LinearMap.add_apply, Finsupp.add_apply, Finsupp.add_apply, map_add,
    add_comm]
  congr 1
  · exact (star_star _).symm.trans (congrArg star (key l' l).symm)
  · exact key l l'

/-- **The Hamiltonian preserves the static charges.** -/
theorem divergence_eq {w w' : E → F → ℂ} {l l' : E → F}
    (h : weightedKS χ u hc Λ w w' plaq β f (Finsupp.single l 1) l' ≠ 0) :
    Λ.divergence l' = Λ.divergence l := by
  classical
  by_contra hne
  refine h ?_
  rw [weightedKS, weightedHamiltonian_eq, LinearMap.add_apply, Finsupp.add_apply, diagEnd_single,
    LinearMap.sum_apply, Finsupp.finsetSum_apply, Finsupp.single_apply,
    ite_eq_right (fun h0 ↦ hne (by rw [h0])), zero_add]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [smul_wilsonLoop_single, Finsupp.single_apply]
  refine ite_eq_right ?_
  rintro rfl
  refine hne (funext fun v ↦ ?_)
  rw [Lattice.divergence_add, isDivergenceFree_flow u (withReverse Λ plaq) p v, add_zero]

/-- **A theory with link operators of norm at most one has a confining vacuum at strong
coupling**, with the energy `δ = Δ - 4 e b d` of an excited link. The constants do not depend on the
lattice, on the sets of fluxes or on the link operators. -/
theorem exists_isConfiningVacuum [DecidableEq F] (h : IsWeakPlaquette Λ u w w' K plaq β f Δ b k d) :
    ∃ E₀ Ω, IsConfiningVacuum Λ (Fintype.piFinset K) h.zero_mem_piFinset
      (compress (Fintype.piFinset K) (weightedKS χ u hc Λ w w' plaq β f))
      (Δ - 4 * exp 1 * b * d) E₀ Ω := by
  have hw' : ∀ e m, ‖w' e m‖ ≤ 1 := fun e m ↦ by
    have := h.adjoint e (m - u)
    rw [sub_add_cancel] at this
    rw [this, norm_star]
    exact h.norm_le _ _
  have hlinks : ∀ p : P ⊕ P, (withReverse Λ plaq p).2.links =
      (plaq (Sum.elim id id p)).2.links := by
    rintro (p | p)
    · rfl
    · exact (plaq p).2.links_reverse
  have := exists_isConfiningVacuum_of_weights Λ (K := K) (s := Fintype.piFinset K)
    (fun l ↦ Fintype.mem_piFinset) h.zero_mem_piFinset
    (S := fun p ↦ (withReverse Λ plaq p).2.links)
    (w := fun p e ↦ (withReverse Λ plaq p).2.flow e • u)
    (T := weightedKS χ u hc Λ w w' plaq β f) (f := f) (v := b) (k := k) (d := d + d)
    (by
      rw [weightedKS, weightedHamiltonian_eq]
      simp only [Complex.ofReal_sum]
      rfl)
    (smul_wilsonLoop_single hc) h.isHermitianKernel h.energy_zero h.le_energy h.pos
    (isDivergenceFree_flow u _)
    (fun p e he ↦ by rw [(withReverse Λ plaq p).2.flow_eq_zero_of_notMem_links he, zero_smul])
    (fun p l l' hl ↦ by rw [pathWeight_congr u w w' _ hl])
    (fun p ↦ by rw [hlinks]; exact h.card_links_le _) h.one_le (fun e ↦ ?_) h.nonneg
    (fun p l ↦ ?_) (by push_cast; linarith [h.weak])
  · obtain ⟨E₀, Ω, h1⟩ := this
    refine ⟨E₀, Ω, ?_⟩
    convert h1 using 1
    push_cast
    ring
  · simp only [hlinks]
    rw [Finset.card_filter, Fintype.sum_sum_type]
    have h1 := h.card_plaquettes_le e
    rw [Finset.card_filter] at h1
    exact add_le_add h1 h1
  · rw [norm_mul]
    refine (mul_le_mul ?_ (norm_pathWeight_le_one u h.norm_le hw' _ l) (norm_nonneg _)
      h.nonneg).trans_eq (mul_one b)
    rcases p with p | p
    · exact h.coupling_le p
    · exact (norm_star _).trans_le (h.coupling_le p)

variable (χ hc) in
/-- **Mass gap and linear confinement at strong coupling for link operators of norm at most one.**
Let `H = Σ_e f_e(l_e) + Σ_p (β_p U_p + β̄_p U_p†)` satisfy `LGT.StrongCoupling.IsWeakPlaquette`, in
particular `4 e b d (k + 1) ≤ Δ`, and let `δ = Δ - 4 e b d ≥ Δ k / (k + 1)`. For the eigenvalues of
the compression to the configurations of the fluxes in the sets `K_e`, with `E₀` the least one on
the states without charges:

* `E₀` is the least eigenvalue on all states;
* the second eigenvalue on the states without charges is at least `E₀ + δ n`, if every nonzero
  closed flux occupies at least `n` links;
* every eigenvalue with static charges `q ≠ 0` at `x` and `-q` at `y ≠ x` is at least `E₀ + δ n`, if
  every path from `x` to `y` has at least `n` links.

No constant depends on the size of the lattice, on the sets `K_e` or on the link operators. -/
theorem strongCoupling [DecidableEq F] (h : IsWeakPlaquette Λ u w w' K plaq β f Δ b k d) :
    let δ := Δ - 4 * exp 1 * b * d
    let H := weightedKS χ u hc Λ w w' plaq β f
    let s : Set (E → F) := Fintype.piFinset K
    let E₀ := minMaxValue H (s ∩ fluxSector Λ 0) 0
    Δ * (k / (k + 1)) ≤ δ ∧ minMaxValue H s 0 = E₀ ∧
      (∀ n : ℕ, (∀ l ∈ s, Λ.IsDivergenceFree l → l ≠ 0 →
          n ≤ (Finset.univ.filter fun e ↦ l e ≠ 0).card) →
        (∃ l ∈ s, Λ.IsDivergenceFree l ∧ l ≠ 0) →
          E₀ + δ * n ≤ minMaxValue H (s ∩ fluxSector Λ 0) 1) ∧
      ∀ (x y : V) (q : F) (n : ℕ), x ≠ y → q ≠ 0 → (∀ p : Λ.Path x y, n ≤ p.length) →
        (∃ l ∈ s, Λ.divergence l = Lattice.pairCharge x y q) →
          E₀ + δ * n ≤ minMaxValue H (s ∩ fluxSector Λ (Lattice.pairCharge x y q)) 0 := by
  intro δ H s E₀
  obtain ⟨E₁, Ω, hΩ⟩ := h.exists_isConfiningVacuum (χ := χ) (hc := hc)
  have hT : IsHermitianKernel H := h.isHermitianKernel
  have hdiv : ∀ l l', H (Finsupp.single l 1) l' ≠ 0 → Λ.divergence l' = Λ.divergence l :=
    fun _ _ ↦ divergence_eq
  obtain ⟨h1, h2⟩ := hΩ.minMaxValue_eq hT h.sub_nonneg
  have hE : E₀ = E₁ := h2
  rw [hE]
  exact ⟨h.le_sub, h1, fun n hn hne ↦ hΩ.add_mul_le_minMaxValue_one hT hdiv hn hne,
    fun x y q n hxy hq hn hne ↦ hΩ.add_mul_le_minMaxValue_pairCharge hT hdiv hxy hq hn hne⟩

variable (χ hc) in
/-- **Link operators of norm at most one on the hypercubic torus** `(ℤ_L)^D`, `L ≥ 4`: if the
electric energy of an excited link is at least `Δ`, the couplings of the plaquettes are at most `b`,
and `40 e b (D - 1) ≤ Δ`, then with `δ = Δ - 8 e b (D - 1) ≥ (4/5) Δ` and `E₀` the least energy
without charges

* `E₀` is the least energy on all states;
* every other eigenvalue on the gauge-invariant states is at least `E₀ + 4 δ`, if a flux `m ≠ 0` is
  allowed on every link;
* the energy with static charges `q ≠ 0` at `x` and `-q` at `y ≠ x` is at least `E₀ + δ n`, if every
  path from `x` to `y` has at least `n` links and the fluxes `±q` are allowed on every link.

The constants depend on `Δ`, `b` and `D` only. -/
theorem hypercubic [DecidableEq F] {L D : ℕ} [NeZero L] (hL : 4 ≤ L) (hD : 1 ≤ D)
    {w w' : (Fin D → ZMod L) × Fin D → F → ℂ} {K : (Fin D → ZMod L) × Fin D → Finset F}
    {β : (Fin D → ZMod L) × {μν : Fin D × Fin D // μν.1 < μν.2} → ℂ}
    {f : (Fin D → ZMod L) × Fin D → F → ℝ} {Δ b : ℝ}
    (adjoint : ∀ e m, w' e (m + u) = star (w e m)) (norm_le : ∀ e m, ‖w e m‖ ≤ 1)
    (zero_mem : ∀ e, 0 ∈ K e) (energy_zero : ∀ e, f e 0 = 0)
    (le_energy : ∀ e, ∀ m ∈ K e, m ≠ 0 → Δ ≤ f e m) (pos : 0 < Δ) (nonneg : 0 ≤ b)
    (coupling_le : ∀ p, ‖β p‖ ≤ b) (weak : 40 * exp 1 * b * (D - 1 : ℕ) ≤ Δ) :
    let Λ := hypercubicTorus L D
    let δ := Δ - 8 * exp 1 * b * (D - 1 : ℕ)
    let H := weightedKS χ u hc Λ w w' (hypercubicSquares L D) β f
    let s : Set ((Fin D → ZMod L) × Fin D → F) := Fintype.piFinset K
    let E₀ := minMaxValue H (s ∩ fluxSector Λ 0) 0
    4 / 5 * Δ ≤ δ ∧ minMaxValue H s 0 = E₀ ∧
      ((∃ m : F, m ≠ 0 ∧ ∀ e, m ∈ K e) →
        E₀ + 4 * δ ≤ minMaxValue H (s ∩ fluxSector Λ 0) 1) ∧
      ∀ (x y : Fin D → ZMod L) (q : F) (n : ℕ), x ≠ y → q ≠ 0 → (∀ e, q ∈ K e ∧ -q ∈ K e) →
        (∀ p : Λ.Path x y, n ≤ p.length) →
          E₀ + δ * n ≤ minMaxValue H (s ∩ fluxSector Λ (Lattice.pairCharge x y q)) 0 := by
  have : Fact (1 < L) := ⟨by omega⟩
  intro Λ δ H s E₀
  have h : IsWeakPlaquette Λ u w w' K (hypercubicSquares L D) β f Δ b 4 (2 * (D - 1)) :=
    { adjoint, norm_le, zero_mem, energy_zero, le_energy, pos, nonneg, coupling_le
      one_le := by norm_num
      card_links_le := fun p ↦ (card_links_hypercubicSquares p).le
      card_plaquettes_le := card_filter_mem_links_hypercubicSquares_le
      weak := by push_cast; linarith }
  have hδ : Δ - 4 * exp 1 * b * (2 * (D - 1) : ℕ) = δ := by
    simp only [δ]
    push_cast
    ring
  obtain ⟨h1, h2, h3, h4⟩ := h.strongCoupling χ hc
  rw [hδ] at h1 h3 h4
  refine ⟨le_trans (le_of_eq (by norm_num; ring)) h1, h2, fun ⟨m, hm, hmK⟩ ↦ ?_,
    fun x y q n hxy hq hqK hn ↦ h4 x y q n hxy hq hn ?_⟩
  · have h5 := h3 4 (fun l _ hl h0 ↦ four_le_card_support_hypercubic hL hl h0) ?_
    · rwa [Nat.cast_ofNat, mul_comm δ] at h5
    · -- The flux `m` on every link of the first direction is closed.
      let μ : Fin D := ⟨0, hD⟩
      refine ⟨fun e ↦ if e.2 = μ then m else 0, ?_, fun v ↦ ?_, fun h ↦ ?_⟩
      · refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun e ↦ ?_)
        split_ifs
        · exact hmK e
        · exact zero_mem e
      · simp [Λ, Lattice.divergence, Fintype.sum_prod_type, ← eq_sub_iff_add_eq,
          Finset.sum_comm (s := (Finset.univ : Finset (Fin D → ZMod L)))]
      · exact hm (by simpa using congrFun h (0, μ))
  · -- The flux `q` along a shortest path.
    obtain ⟨p, hp⟩ : ∃ p : Λ.Path x y, ∀ p' : Λ.Path x y, p.length ≤ p'.length := by
      have : Nonempty (Λ.Path x y) := hypercubicTorus_connected x y
      exact ⟨Function.argmin Lattice.Path.length, fun p' ↦ Function.argmin_le _ _⟩
    have hf := p.abs_flow_le_one_of_nodup
      (Lattice.Path.nodup_linkList_of_card (p.card_links_eq_length_of_shortest hp))
    refine ⟨fun e ↦ p.flow e • q, Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun e ↦ ?_),
      funext fun v ↦ ?_⟩
    · rcases Int.abs_le_one_iff.1 (hf e) with h | h | h <;> simp only [h]
      · simpa using zero_mem e
      · simpa using (hqK e).1
      · simpa using (hqK e).2
    · rw [Lattice.divergence_zsmul_right, Lattice.Path.divergence_flow]
      simp only [Lattice.pairCharge, Pi.sub_apply, Pi.single_apply, eq_comm (a := v)]
      split_ifs <;> simp

end IsWeakPlaquette

end StrongCoupling

end LGT

end
