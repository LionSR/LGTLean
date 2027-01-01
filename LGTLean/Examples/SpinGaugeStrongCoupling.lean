/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.SpinGaugeLimit
import LGTLean.Examples.StrongCouplingWeighted

/-!
# The spin-gauge model has a mass gap at strong coupling, uniformly in the volume and in the spin

The spin-gauge model of Zohar, Cirac and Reznik, arXiv:1503.02312v2, `eq:HSG` (lines 1895–1898),

  `H_SG = (g²/2) Σ_e L_{z,e}² - (1/(2g²)) Σ_p (U_p + U_p†)`,  `U_e = L_{+,e} / √(ℓ(ℓ+1))`,

with an integer spin `ℓ ≥ 1` on every link, is an abelian theory with link operators of norm at most
one (`LGT.SpinGauge.isWeakPlaquette`). So the general theorem of
`LGTLean/Examples/StrongCouplingWeighted.lean` applies, with the constants of compact QED. If the
plaquettes have at most `k` links, at most `d` of them contain a link, and

  `4 e d (k + 1) ≤ g⁴`,  `δ = g²/2 - 2 e d / g²`,

the least energy `E₀` belongs to the states without charges, the gap on the gauge-invariant states
is at least `δ` times the least number of links of a nonzero closed flux, and two static charges
`±q ≠ 0` cost at least `δ` times their distance (`LGT.SpinGauge.strongCoupling`). On the hypercubic
torus of side `L ≥ 4` in dimension `D` the condition is `g⁴ ≥ 40 e (D - 1)` and the gap on the
gauge-invariant states is at least `4 δ`, `δ = g²/2 - 4 e (D - 1) / g² ≥ (4/5) g²/2`
(`LGT.SpinGauge.hypercubic_strongCoupling`). **Neither the condition nor the bounds depend on the
size of the lattice or on `ℓ`.** At the order zero in the magnetic term the gap is `4 (g²/2)` and
the string tension `g²/2`.

The eigenvalues are those of `LGTLean/Examples/SpinGaugeLimit.lean`, on the fluxes `|l_e| ≤ ℓ`,
whose span `H_SG` preserves. For `ℓ → ∞` on a fixed lattice they converge to those of compact QED.

**Half-integer spins** are not covered: the least value `1/4` of `L_z²` belongs to the two states
`m = ±1/2`, so the electric energy of a link has no gap above a single state.

**The limit `ℓ → ∞` uniformly in the volume.** The bounds above hold for all `ℓ` and for compact
QED with the same constants, so they do not bound the difference of the gaps by a quantity that
tends to zero with `ℓ` uniformly in the volume, and no such estimate is proved. The form bound
`|⟨x, (H_SG - H) x⟩| ≤ (4 d / (g⁴ ℓ(ℓ+1))) ⟨x, H_E x⟩` (`LGT.SpinGauge.abs_re_basisInner_sub_le`)
has a factor that does not depend on the volume, but the electric energy of the low states grows
with the volume. In the difference of the two lowest energies this growth should cancel. To prove
it one needs a bound of `|⟨φ, D φ⟩ - ⟨Ω, D Ω⟩|`, for `D = H_SG - H`, the vacuum `Ω` and the first
excited state `φ`, by a small multiple of the excitation energy. It would follow from a local
unitary transformation after which `D` has the vacuum as an eigenvector. The dressing of
`LGTLean/Reduction/ProductVacuum/Gap.lean` is not unitary: it controls the operators in the norm
`Σ_x |φ(x)|`, uniformly in the volume, and there the lowest excitation energy, an eigenvalue of an
operator that is not normal, is not known to depend on `D` continuously with a constant that is
uniform in the volume.

**Scope restriction (strong coupling, fixed lattice spacing):** nothing is said about weak coupling
or a continuum limit. The source treats the strong-coupling limit of compact QED at the order zero
in the magnetic term (lines 1075–1157), and arXiv:1204.6574v2, line 86, compares the ground states
of the two models in perturbation theory in `1/g`. The statements here are at nonzero magnetic
coupling and are not statements of the sources; see
`docs/paper-gaps/zcr16_strong_coupling_string_tension.tex`.
-/

open LGT.AbelianFlux LGT.Compression LGT.PureFlux LGT.StrongCoupling LGT.ZNLimit Real

noncomputable section

namespace LGT

namespace SpinGauge

variable {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]

section Lattice

variable {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x} {g : ℝ} {ℓ : ℕ}

/-- The reverse link variable is the adjoint of the link variable. -/
theorem wDown_add_one (hℓ : 0 < ℓ) (m : ℤ) : wDown ℓ (m + 1) = star (wUp ℓ m) := by
  rw [wDown_eq, wUp_eq, stepWeight_neg_add hℓ (by norm_num)]
  exact (Complex.conj_ofReal _).symm

theorem norm_wUp_le_one (m : ℤ) : ‖wUp ℓ m‖ ≤ 1 := by
  rw [wUp_eq, Complex.norm_real, Real.norm_of_nonneg (stepWeight_nonneg _ _ _)]
  exact stepWeight_le_one (by norm_num) m

/-- The spin-gauge Hamiltonian as an abelian theory with weighted links. -/
theorem hamiltonian_eq_weightedKS : hamiltonian ℓ Λ plaq g =
    weightedKS (integerPairing Circle.toUnits) 1 (integerPairing_one _) Λ (fun _ ↦ wUp ℓ)
      (fun _ ↦ wDown ℓ) plaq (fun _ ↦ ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ))
      fun _ m ↦ g ^ 2 / 2 * (m : ℝ) ^ 2 := by
  have h1 : (fun _ : P ↦ star ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ)) =
      fun _ ↦ ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ) := funext fun _ ↦ Complex.conj_ofReal _
  have h2 : (fun (_ : E) (m : ℤ) ↦ ((g ^ 2 / 2 * (m : ℝ) ^ 2 : ℝ) : ℂ)) =
      fun (_ : E) (m : ℤ) ↦ ((g ^ 2 / 2 : ℝ) : ℂ) * (m : ℂ) ^ 2 := by
    funext _ m
    push_cast
    rfl
  rw [weightedKS, h1, h2]
  rfl

/-- The eigenvalues are the min–max values on the fluxes `|l_e| ≤ ℓ`. -/
theorem eigenvalue_eq (S : Set (E → ℤ)) (k : ℕ) : eigenvalue Λ plaq g S ℓ k =
    minMaxValue (hamiltonian ℓ Λ plaq g)
      ((Fintype.piFinset fun _ : E ↦ Finset.Icc (-(ℓ : ℤ)) ℓ : Finset _) ∩ S) k := by
  rw [eigenvalue, Set.inter_comm]
  rfl

theorem le_electric (g : ℝ) {m : ℤ} (hm : m ≠ 0) : g ^ 2 / 2 ≤ g ^ 2 / 2 * (m : ℝ) ^ 2 := by
  refine le_mul_of_one_le_right (by positivity) ?_
  exact_mod_cast (one_le_sq_iff_one_le_abs m).2 (Int.one_le_abs hm)

theorem norm_coupling (g : ℝ) : ‖((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ)‖ = (g ^ 2)⁻¹ / 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- **The spin-gauge model is at strong coupling** for `4 e d (k + 1) ≤ g⁴`, whatever the spin. -/
theorem isWeakPlaquette (hℓ : 0 < ℓ) (hg : g ≠ 0) {k d : ℕ} (hk : 1 ≤ k)
    (hplaq : ∀ p, (plaq p).2.links.card ≤ k)
    (hlink : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ d)
    (hstrong : 4 * exp 1 * d * (k + 1) ≤ g ^ 4) :
    IsWeakPlaquette Λ 1 (fun _ ↦ wUp ℓ) (fun _ ↦ wDown ℓ) (fun _ ↦ Finset.Icc (-(ℓ : ℤ)) ℓ) plaq
      (fun _ ↦ ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ)) (fun _ m ↦ g ^ 2 / 2 * (m : ℝ) ^ 2) (g ^ 2 / 2)
      ((g ^ 2)⁻¹ / 2) k d where
  adjoint _ := wDown_add_one hℓ
  norm_le _ := norm_wUp_le_one
  zero_mem _ := by simp
  energy_zero _ := by simp
  le_energy _ _ _ := le_electric g
  pos := by positivity
  nonneg := by positivity
  coupling_le _ := (norm_coupling g).le
  one_le := hk
  card_links_le := hplaq
  card_plaquettes_le := hlink
  weak := by
    have hg2 : 0 < g ^ 2 := by positivity
    have : 4 * exp 1 * ((g ^ 2)⁻¹ / 2) * d * (k + 1) =
        (4 * exp 1 * d * (k + 1)) / (2 * g ^ 2) := by
      field_simp
    rw [this, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith

variable (Λ plaq) in
/-- **Mass gap and linear confinement of the spin-gauge model at strong coupling** on a finite
lattice, uniformly in the lattice and in the integer spin `ℓ ≥ 1`. If every plaquette has at most
`k` links, every link lies in at most `d` plaquettes and `4 e d (k + 1) ≤ g⁴`, then with
`δ = g²/2 - 2 e d / g²` and `E₀` the least energy without charges:

* `E₀` is the least energy on all states with `|l_e| ≤ ℓ`;
* the second eigenvalue on the gauge-invariant states is at least `E₀ + δ n`, if every nonzero
  closed flux occupies at least `n` links and there is one with `|l_e| ≤ ℓ`;
* the energy with static charges `q ≠ 0` at `x` and `-q` at `y ≠ x` is at least `E₀ + δ n`, if every
  path from `x` to `y` has at least `n` links and there is a flux `|l_e| ≤ ℓ` with these
  charges.

Hamiltonian: arXiv:1503.02312v2, `eq:HSG` (lines 1895–1898). -/
theorem strongCoupling (hℓ : 0 < ℓ) (hg : g ≠ 0) {k d : ℕ} (hk : 1 ≤ k)
    (hplaq : ∀ p, (plaq p).2.links.card ≤ k)
    (hlink : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ d)
    (hstrong : 4 * exp 1 * d * (k + 1) ≤ g ^ 4) :
    let δ := g ^ 2 / 2 - 2 * exp 1 * d / g ^ 2
    let E₀ := eigenvalue Λ plaq g (fluxSector Λ 0) ℓ 0
    g ^ 2 / 2 * (k / (k + 1)) ≤ δ ∧ eigenvalue Λ plaq g Set.univ ℓ 0 = E₀ ∧
      (∀ n : ℕ, (∀ l : E → ℤ, Λ.IsDivergenceFree l → l ≠ 0 →
          n ≤ (Finset.univ.filter fun e ↦ l e ≠ 0).card) →
        (∃ l : E → ℤ, (∀ e, |l e| ≤ ℓ) ∧ Λ.IsDivergenceFree l ∧ l ≠ 0) →
          E₀ + δ * n ≤ eigenvalue Λ plaq g (fluxSector Λ 0) ℓ 1) ∧
      ∀ (x y : V) (q : ℤ) (n : ℕ), x ≠ y → q ≠ 0 → (∀ p : Λ.Path x y, n ≤ p.length) →
        (∃ l : E → ℤ, (∀ e, |l e| ≤ ℓ) ∧ Λ.divergence l = Lattice.pairCharge x y q) →
          E₀ + δ * n ≤ eigenvalue Λ plaq g (fluxSector Λ (Lattice.pairCharge x y q)) ℓ 0 := by
  intro δ E₀
  have h := (isWeakPlaquette (Λ := Λ) hℓ hg hk hplaq hlink hstrong).strongCoupling
    (integerPairing Circle.toUnits) (integerPairing_one _)
  have hδ : g ^ 2 / 2 - 4 * exp 1 * ((g ^ 2)⁻¹ / 2) * d = δ := by
    simp only [δ]
    ring
  rw [hδ] at h
  simp only [← hamiltonian_eq_weightedKS] at h
  simp only [eigenvalue_eq, E₀, Set.inter_univ]
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, h2, fun n hn ⟨l, hl, hl'⟩ ↦ h3 n (fun l _ ↦ hn l) ⟨l, mem_window.2 hl, hl'⟩,
    fun x y q n hxy hq hn ⟨l, hl, hl'⟩ ↦ h4 x y q n hxy hq hn ⟨l, mem_window.2 hl, hl'⟩⟩

end Lattice

/-- **Mass gap and linear confinement of the spin-gauge model on the hypercubic torus** `(ℤ_L)^D`,
`L ≥ 4`, for every integer spin `ℓ ≥ 1` and `g⁴ ≥ 40 e (D - 1)`. With
`δ = g²/2 - 4 e (D - 1) / g² ≥ (4/5) g²/2` and `E₀` the least energy without charges:

* `E₀` is the least energy on all states;
* every other eigenvalue on the gauge-invariant states is at least `E₀ + 4 δ`;
* the energy with static charges `q` at `x` and `-q` at `y ≠ x`, `0 < |q| ≤ ℓ`, is at least
  `E₀ + δ n`, if every path from `x` to `y` has at least `n` links.

Nothing depends on `L` or on `ℓ`. Hamiltonian: arXiv:1503.02312v2, `eq:HSG` (lines 1895–1898). -/
theorem hypercubic_strongCoupling {L D : ℕ} [NeZero L] (hL : 4 ≤ L) (hD : 1 ≤ D) {g : ℝ}
    (hg : g ≠ 0) (hstrong : 40 * exp 1 * (D - 1 : ℕ) ≤ g ^ 4) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    let Λ := hypercubicTorus L D
    let δ := g ^ 2 / 2 - 4 * exp 1 * (D - 1 : ℕ) / g ^ 2
    let μ := fun (q : (Fin D → ZMod L) → ℤ) k ↦
      eigenvalue Λ (hypercubicSquares L D) g (fluxSector Λ q) ℓ k
    4 / 5 * (g ^ 2 / 2) ≤ δ ∧
      eigenvalue Λ (hypercubicSquares L D) g Set.univ ℓ 0 = μ 0 0 ∧
      μ 0 0 + 4 * δ ≤ μ 0 1 ∧
      ∀ (x y : Fin D → ZMod L) (q : ℤ) (n : ℕ), x ≠ y → q ≠ 0 → |q| ≤ ℓ →
        (∀ p : Λ.Path x y, n ≤ p.length) →
          μ 0 0 + δ * n ≤ μ (Lattice.pairCharge x y q) 0 := by
  intro Λ δ μ
  have hg2 : 0 < g ^ 2 := by positivity
  have h := IsWeakPlaquette.hypercubic (integerPairing Circle.toUnits) (integerPairing_one _)
    (w := fun _ ↦ wUp ℓ) (w' := fun _ ↦ wDown ℓ) (K := fun _ ↦ Finset.Icc (-(ℓ : ℤ)) ℓ)
    (β := fun _ ↦ ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ)) (f := fun _ m ↦ g ^ 2 / 2 * (m : ℝ) ^ 2)
    (Δ := g ^ 2 / 2) (b := (g ^ 2)⁻¹ / 2) hL hD (fun _ ↦ wDown_add_one hℓ)
    (fun _ ↦ norm_wUp_le_one) (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ _ _ ↦ le_electric g)
    (by positivity) (by positivity) (fun _ ↦ (norm_coupling g).le) (by
      have : 40 * exp 1 * ((g ^ 2)⁻¹ / 2) * (D - 1 : ℕ) =
          (40 * exp 1 * (D - 1 : ℕ)) / (2 * g ^ 2) := by
        field_simp
      rw [this, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith)
  have hδ : g ^ 2 / 2 - 8 * exp 1 * ((g ^ 2)⁻¹ / 2) * (D - 1 : ℕ) = δ := by
    simp only [δ]
    ring
  rw [hδ] at h
  simp only [← hamiltonian_eq_weightedKS] at h
  simp only [μ, eigenvalue_eq, Set.inter_univ]
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, h2, h3 ⟨1, one_ne_zero, fun _ ↦ Finset.mem_Icc.2 (by omega)⟩,
    fun x y q n hxy hq hqℓ ↦ h4 x y q n hxy hq fun _ ↦ by
      rw [Finset.mem_Icc, Finset.mem_Icc]
      have := abs_le.1 hqℓ
      omega⟩

end SpinGauge

end LGT

end
