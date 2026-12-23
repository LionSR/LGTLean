/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU2Lattice.MassGap

/-!
# Linear confinement of static `SU(2)` charges at strong coupling, with the magnetic term

For the Hamiltonian `H = (g²/2) Σ_e j_e(j_e + 1) + β Σ_p (Tr U_p + Tr U_p†)` of
`LGTLean/Models/SU2Lattice/MassGap.lean`, with the spins cut off at `j ≤ N/2` and `|β|` smaller than
an explicit multiple of `g²`, put a static charge of half-integer spin at the vertex `x` and
charges of integer spin at the vertices other than `x` and `y`; gauge invariance then needs a
half-integer spin at `y ≠ x`. Every energy of the gauge-invariant states is at least
`E₀ + δ dist(x, y)`, where `E₀` is the energy of the vacuum without charges and
`δ = (3/8) g² - 4 e |β| (5/2)^k d > 0`. So the static potential grows at least linearly, with a
string tension at least `δ`, uniformly in the size of the lattice and in the cutoff `N`.

On the hypercubic torus `(ℤ_L)^d` with `L ≥ 4`, a plaquette has four links and a link lies in at
most `2(d - 1)` plaquettes, so `δ = (3/8) g² - (625/2) e |β| (d - 1)`, and the first
gauge-invariant excitation is at least `4 δ` above the ground state, close to the energy
`4·(3/8) g²` of the plaquette at `β = 0`.

These are statements at a fixed lattice spacing and at strong coupling. They are not statements
about the continuum limit, which is approached at weak coupling, and only lower bounds of the string
tension are proved.

**Scope restriction (finite lattice, spin cutoff):** see
`docs/paper-gaps/zcr16_su2_mass_gap_confinement.tex`.

Source of the strong-coupling picture, at order zero in the magnetic term: arXiv:1503.02312v2,
lines 1106–1157. The bounds with the magnetic term are ours.

## Main results

* `LGT.SU2Lattice.Untruncated.linear_confinement_of_isSymmetricDressing` — the energies with two
  static charges, from the dressing of the vacuum.
* `LGT.SU2Lattice.Untruncated.massGap_and_linearConfinement` — the mass gap and linear confinement
  on any finite lattice.
* `LGT.SU2Lattice.Untruncated.hypercubic_massGap_and_linearConfinement` — on the hypercubic torus.
* `LGT.SU2Lattice.Untruncated.strongCoupling_kogutSusskind` — for the coupling `β = -1/(2g²)` of
  Kogut and Susskind, the condition on `β` is `g⁴ ≥ (6250/3) e (d - 1)`.
-/

open ManyBody
open scoped TensorProduct Matrix

noncomputable section

namespace LGT

namespace SU2Lattice

namespace Untruncated

open SU2Irreps

variable {G : Type*} [Group G] (D : G →* Matrix (Fin 2) (Fin 2) ℂ) (hD : ∀ g, (D g).det = 1)
  {V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype P]
  (Λ : Lattice V E) (N : ℕ) (plaq : P → Σ x : V, Λ.Path x x) (g2 β : ℝ)

/-- The state space of the links and of static charges of spin `q_v/2`. -/
abbrev StaticSpace (E : Type*) (q : V → ℕ) : Type _ :=
  (⨂[ℂ] v, (Fin (q v + 1) → ℂ)) ⊗[ℂ] (⨂[ℂ] _ : E, RepBasis.Space fun k : ℕ ↦ Fin (k + 1))

/-- The states of the theory with static charges with `j_e ≤ N/2` on every link. -/
abbrev staticTruncatedStates (E : Type*) [Fintype E] [DecidableEq E] (q : V → ℕ) (N : ℕ) :
    Submodule ℂ (StaticSpace E q) :=
  truncatedStates E (fun v ↦ Fin (q v + 1) → ℂ) N

/-- The Hamiltonian of the theory with static charges of spin `q_v/2`. The charges do not enter
the Hamiltonian, only the Gauss law. -/
abbrev staticHamiltonian (q : V → ℕ) : Module.End ℂ (StaticSpace E q) :=
  gaugeHamiltonian D hD Λ N plaq g2 β fun v ↦ Matter.static D (irrep D (q v))

/-- **Linear confinement** above the energy `E₀`: every energy of the gauge-invariant states with a
static charge of half-integer spin at `x` and charges of integer spin at the vertices other than
`x` and `y` is real and at least `E₀ + δ R`, if every path from `x` to `y` has at least `R` links.
This includes spin `½` at `x` and `y` and no other charge. -/
def IsLinearlyConfining (δ E₀ : ℝ) : Prop :=
  ∀ (q : V → ℕ) (x y : V), Odd (q x) → (∀ v, v ≠ x → v ≠ y → Even (q v)) →
    ∀ R : ℕ, (∀ p : Λ.Path x y, R ≤ p.length) →
      ∀ Ψ ∈ staticTruncatedStates E q N,
        Ψ ∈ (staticSystem D (truncatedCoupling D hD N) Λ q).physical → Ψ ≠ 0 → ∀ lam : ℂ,
          staticHamiltonian D hD Λ N plaq g2 β q Ψ = lam • Ψ →
            ∃ t : ℝ, lam = t ∧ E₀ + δ * R ≤ t

variable {D hD Λ N plaq g2 β} {δ E₀ : ℝ}
  {S : (Matrix (Config fun _ : E ↦ TruncatedLabel N) (Config fun _ : E ↦ TruncatedLabel N) ℂ)ˣ}

/-- The image of `D` contains `-1` when it contains `SU(2)`. -/
theorem exists_eq_neg_one (hSU : ∀ M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, ∃ g, D g = M) :
    ∃ z, D z = -1 :=
  hSU _ (by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    exact ⟨by simp [Matrix.mem_unitaryGroup_iff], by simp [Matrix.det_neg]⟩)

/-- **The energies with two static charges, from the dressing of the vacuum.** Every configuration
of the undressed state has at least `dist(x, y)` excited links by the Gauss law. -/
theorem linear_confinement_of_isSymmetricDressing (hδ : 0 ≤ δ)
    (hSU : ∀ M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, ∃ g, D g = M)
    (hS : ProductVacuum.IsSymmetricDressing (zeroFlux E N) (hamiltonianMatrix D hD Λ N plaq g2 β)
      δ (Matrix.piKronecker '' Set.range (gaugeMatrix D hD Λ N)) S E₀) :
    IsLinearlyConfining D hD Λ N plaq g2 β δ E₀ := by
  intro q x y hx hv R hR Ψ hΨ hphys hne lam h
  obtain ⟨z, hz⟩ := exists_eq_neg_one hSU
  let bM := fun v ↦ Pi.basisFun ℂ (Fin (q v + 1))
  obtain ⟨t, rfl, ht⟩ := exists_eq_ofReal_of_mem_truncatedStates hS bM hΨ hne h
  refine ⟨t, rfl, ?_⟩
  rcases Nat.eq_zero_or_pos R with rfl | hR0
  · rw [Nat.cast_zero, mul_zero, add_zero]
    rcases ht with rfl | ht
    · exact le_rfl
    · linarith
  · obtain ⟨φ, hφ, hφH, Ψ', hΨ', m, hrepr⟩ := exists_undressed hS bM hΨ hphys hne h
    have key := hS.le_of_forall_le hR0 hφ hφH fun k hk ↦ by
      rw [hrepr] at hk
      rw [excited_zeroFlux]
      exact le_card_excitedLinks_static D _ Λ hz hx hv hΨ' hR bM hk
    rwa [Complex.ofReal_re, Complex.ofReal_re] at key

variable (D hD Λ N plaq) {k d : ℕ}

/-- **Mass gap and linear confinement of `SU(2)` lattice gauge theory at strong coupling**, with the
magnetic term and with the spins cut off at `j ≤ N/2`, on any finite lattice. Let the plaquettes
have at least one and at most `k` links, let every link lie in at most `d` plaquettes, and let
`4 e |β| (5/2)^k d (k + 1) ≤ (3/8) g²`. With `δ = (3/8) g² - 4 e |β| (5/2)^k d`, which is at least
`(3/8) g² k/(k + 1) > 0`, the Hamiltonian
`H = (g²/2) Σ_e j_e(j_e + 1) + β Σ_p (Tr U_p + Tr U_p†)` has

* a unique ground state `Ω`, of energy `E₀`, and it is gauge invariant; every other energy with a
  gauge-invariant eigenstate is at least `E₀ + δ·girth(Λ)`;
* only energies `≥ E₀ + δ·dist(x, y)` on the gauge-invariant states with static charges of
  half-integer spin at `x` and `y`.

No constant depends on the size of the lattice or on the cutoff `N`. -/
theorem massGap_and_linearConfinement
    (hSU : ∀ M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, ∃ g, D g = M) (hg : 0 < g2)
    (h0 : ∀ p, (plaq p).2.length ≠ 0) (hk : ∀ p, (plaq p).2.length ≤ k) (hk1 : 1 ≤ k)
    (hd : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ d)
    (hstrong : 4 * Real.exp 1 * |β| * (5 / 2) ^ k * d * (k + 1) ≤ g2 / 2 * (3 / 4)) :
    ∃ E₀ Ω, IsGappedVacuum D hD Λ N plaq g2 β (linkGap g2 β k d) E₀ Ω ∧
      IsLinearlyConfining D hD Λ N plaq g2 β (linkGap g2 β k d) E₀ := by
  obtain ⟨S, E₀, hS⟩ := exists_isSymmetricDressing D hD Λ N plaq hg h0 hk hk1 hd hstrong
  exact ⟨E₀, _, isGappedVacuum_of_isSymmetricDressing hSU hS,
    linear_confinement_of_isSymmetricDressing
      ((by positivity : 0 ≤ g2 / 2 * (3 / 4) * ((k : ℝ) / (k + 1))).trans (le_linkGap hstrong))
      hSU hS⟩

/-! ### The hypercubic torus -/

section Hypercubic

variable {L n : ℕ} [NeZero L]

/-- **Mass gap and linear confinement of `SU(2)` lattice gauge theory on the hypercubic torus**
`(ℤ_L)^n` with `L ≥ 4`, `n ≥ 2`, uniformly in `L` and in the spin cutoff `N`. For
`(3125/2) e |β| (n - 1) ≤ (3/8) g²` put `δ = (3/8) g² - (625/2) e |β| (n - 1)`. Then
`δ ≥ (4/5)(3/8) g² > 0`, and the Hamiltonian
`H = (g²/2) Σ_e j_e(j_e + 1) + β Σ_p (Tr U_p + Tr U_p†)` on the states with `j_e ≤ N/2` has an
energy `E₀` such that

1. `E₀` has a gauge-invariant eigenstate `Ω`, and every eigenstate of energy `E₀` is a multiple of
   it;
2. every other energy with a gauge-invariant eigenstate is real and at least `E₀ + 4 δ`;
3. every energy of the gauge-invariant states with static charges of half-integer spin at `x` and
   integer spin away from `x` and `y` is real and at least `E₀ + δ R`, if every path from `x` to
   `y` has at least `R` links.

At `β = 0` the bounds are the energies `4·(3/8) g²` of a plaquette and `(3/8) g² dist(x, y)` of a
string of spin `½`. The lattice spacing is fixed; this is not a statement about the continuum
theory. -/
theorem hypercubic_massGap_and_linearConfinement (hL : 4 ≤ L) (hn : 2 ≤ n)
    (hSU : ∀ M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, ∃ g, D g = M) (hg : 0 < g2)
    (hstrong : 3125 / 2 * Real.exp 1 * |β| * (n - 1 : ℕ) ≤ 3 / 8 * g2) :
    let Λ := hypercubicTorus L n
    let plaq := hypercubicSquares L n
    let δ := 3 / 8 * g2 - 625 / 2 * Real.exp 1 * |β| * (n - 1 : ℕ)
    4 / 5 * (3 / 8 * g2) ≤ δ ∧ ∃ E₀ : ℝ,
      (∃ Ω ∈ pureTruncatedStates (Fin n → ZMod L) ((Fin n → ZMod L) × Fin n) N,
        Ω ≠ 0 ∧ Ω ∈ (RepBasis.pureSystem (truncatedCoupling D hD N) Λ).physical ∧
        pureHamiltonian D hD Λ N plaq g2 β Ω = (E₀ : ℂ) • Ω ∧
        ∀ Ψ ∈ pureTruncatedStates (Fin n → ZMod L) ((Fin n → ZMod L) × Fin n) N,
          pureHamiltonian D hD Λ N plaq g2 β Ψ = (E₀ : ℂ) • Ψ → ∃ c : ℂ, Ψ = c • Ω) ∧
      (∀ Ψ ∈ pureTruncatedStates (Fin n → ZMod L) ((Fin n → ZMod L) × Fin n) N,
        Ψ ∈ (RepBasis.pureSystem (truncatedCoupling D hD N) Λ).physical → Ψ ≠ 0 → ∀ lam : ℂ,
          pureHamiltonian D hD Λ N plaq g2 β Ψ = lam • Ψ →
            ∃ t : ℝ, lam = t ∧ (t = E₀ ∨ E₀ + 4 * δ ≤ t)) ∧
      ∀ (q : (Fin n → ZMod L) → ℕ) (x y : Fin n → ZMod L), Odd (q x) →
        (∀ v, v ≠ x → v ≠ y → Even (q v)) →
        ∀ R : ℕ, (∀ p : Λ.Path x y, R ≤ p.length) →
          ∀ Ψ ∈ staticTruncatedStates ((Fin n → ZMod L) × Fin n) q N,
            Ψ ∈ (staticSystem D (truncatedCoupling D hD N) Λ q).physical → Ψ ≠ 0 → ∀ lam : ℂ,
              staticHamiltonian D hD Λ N plaq g2 β q Ψ = lam • Ψ →
                ∃ t : ℝ, lam = t ∧ E₀ + δ * R ≤ t := by
  intro Λ plaq δ
  have : Fact (1 < L) := ⟨by omega⟩
  have hlen : ∀ p, (hypercubicSquares L n p).2.length = 4 := fun p ↦ by
    simp [hypercubicSquares, hypercubicPlaquette, Lattice.Path.length]
  have hδ : linkGap g2 β 4 (2 * (n - 1)) = δ := by
    simp only [linkGap, δ]
    push_cast
    ring
  obtain ⟨E₀, Ω, hΩ, hconf⟩ := massGap_and_linearConfinement D hD (hypercubicTorus L n) N
    (hypercubicSquares L n) (β := β) (k := 4) (d := 2 * (n - 1)) hSU hg
    (fun p ↦ by rw [hlen]; norm_num) (fun p ↦ (hlen p).le) (by norm_num)
    card_filter_mem_links_hypercubicSquares_le (by push_cast; linarith)
  rw [hδ] at hΩ hconf
  refine ⟨?_, E₀, ⟨Ω, hΩ.mem_truncatedStates, hΩ.ne_zero, hΩ.mem_physical, hΩ.apply_eq,
    hΩ.exists_eq_smul⟩, ?_, hconf⟩
  · simp only [δ]
    linarith
  · intro Ψ hΨ hphys hne lam h
    have := hΩ.mass_gap Ψ hΨ hphys hne lam h
    rwa [girth_hypercubicTorus hL hn, Nat.cast_ofNat, mul_comm δ] at this

variable (n) in
/-- **The condition for the coupling of Kogut and Susskind**: for `β = -1/(2g²)`, the coupling of
arXiv:1503.02312v2, `KS_Ham`, the hypothesis of
`LGT.SU2Lattice.Untruncated.hypercubic_massGap_and_linearConfinement` is
`(6250/3) e (n - 1) ≤ g⁴`, and `δ = (3/8) g² - (625/4) e (n - 1)/g²`. -/
theorem strongCoupling_kogutSusskind {g : ℝ} (hg : g ≠ 0)
    (hstrong : 6250 / 3 * Real.exp 1 * (n - 1 : ℕ) ≤ g ^ 4) :
    3125 / 2 * Real.exp 1 * |(-(1 / (2 * g ^ 2)) : ℝ)| * (n - 1 : ℕ) ≤ 3 / 8 * g ^ 2 ∧
      3 / 8 * g ^ 2 - 625 / 2 * Real.exp 1 * |(-(1 / (2 * g ^ 2)) : ℝ)| * (n - 1 : ℕ) =
        3 / 8 * g ^ 2 - 625 / 4 * Real.exp 1 * (n - 1 : ℕ) / g ^ 2 := by
  have hg2 : 0 < g ^ 2 := by positivity
  rw [abs_neg, abs_of_pos (by positivity)]
  constructor
  · have : 3125 / 2 * Real.exp 1 * (1 / (2 * g ^ 2)) * (n - 1 : ℕ) =
        (3125 / 4 * Real.exp 1 * (n - 1 : ℕ)) / g ^ 2 := by
      field_simp
      ring
    rw [this, div_le_iff₀ hg2]
    nlinarith
  · field_simp
    ring

end Hypercubic

end Untruncated

end SU2Lattice

end LGT

end
