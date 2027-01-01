/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquareTorusBridgeless
import LGTLean.Gauge.VacuumEnergy
import LGTLean.Models.SU2Lattice.FluxTruncation
import LGTLean.Models.SU2Lattice.FluxTubeNonzero

/-!
# The strong-coupling vacuum energy of `SU(2)` lattice gauge theory, uniformly in the volume

The untruncated `SU(2)` gauge theory on a finite lattice with static fermions, that is, the
Hamiltonian `LGT.SU2Lattice.Untruncated.hermitianHamiltonian` without hopping:

`H = Σ_e (g² / 2) j_e (j_e + 1) + Σ_v m_v n_v + Σ_p (β_p tr W(p) + h.c.)`.

With `m_v > 0` the ground state has no fermions and `H` is the pure gauge theory. A plaquette on the
state without flux creates spin `1/2` on each of its links, of energy `3 g² / 8`, and
`(β tr W(p) + h.c.) Ω = 2 Re β tr W(p) Ω` with `‖tr W(p) Ω‖ = 1`. The ground state energy is
`Σ_v min(0, 2 m_v) - Σ_p 4 (Re β_p)² / ((3 g² / 8) |p|)` with an error proportional to the number of
plaquettes, under a condition on the coupling per link only
(`LGT.SU2Lattice.Untruncated.abs_lowestEnergy_staticFermionHamiltonian_sub_le`). On the periodic
square lattice of any side `L ≥ 2` with `β = -1 / (2 g²)` and positive masses it is `-2 / (3 g⁶)`
for each plaquette up to `1821 / g¹⁰`, for `g⁴ ≥ 86` and `g² m ≥ 32`
(`LGT.SU2Lattice.Untruncated.abs_lowestEnergy_squareTorus_kogutSusskind_sub_le`).

*Sources.* Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 1077–1157, for the strong-coupling
states; Kogut and Susskind, Phys. Rev. D 11 (1975) 395, for the expansion; Bravyi, DiVincenzo and
Loss, arXiv:1105.0675, `thm:local`, line 1938, for the method. The error bounds are not in the
sources.

**Scope restriction (no hopping):** the hopping of the fermions is not included; see
`docs/paper-gaps/bdl11_local_vacuum.tex`.
-/

open scoped TensorProduct lp
open ManyBody Finset LGT.SU2Irreps

noncomputable section

namespace LGT

namespace SU2Lattice

namespace Untruncated

variable {G : Type*} [Group G] (D : G →* Matrix (Fin 2) (Fin 2) ℂ) (hD : ∀ g, (D g).det = 1)

/-! ### One link -/

section Link

/-- The label of the singlet of a link. -/
def singletLabel : LinkLabel := ⟨0, 0, 0⟩

theorem eq_singletLabel {k : LinkLabel} (h : k.1 = 0) : k = singletLabel := by
  obtain ⟨_, a, b⟩ := k
  subst h
  rw [show a = 0 from Fin.fin_one_eq_zero a, show b = 0 from Fin.fin_one_eq_zero b]
  rfl

theorem linkBasis_singletLabel : linkBasis singletLabel = linkVacuum := by
  rw [linkBasis_apply, linkVacuum]
  refine congrArg _ (Matrix.ext fun a b ↦ ?_)
  rw [show a = 0 from Fin.fin_one_eq_zero a, show b = 0 from Fin.fin_one_eq_zero b]
  change Matrix.single (0 : Fin 1) (0 : Fin 1) ((monoNorm 0 0 / monoNorm 0 0 : ℝ) : ℂ) 0 0 = 1
  rw [div_self (monoNorm_pos 0 0).ne']
  simp

variable {D} in
/-- The link variable creates spin `1/2` with amplitude `1 / √2`. -/
theorem U_singlet (a b : Fin 2) : (normCoupling D hD).U a b (linkBasis singletLabel) =
    pairWeight 0 • linkBasis ⟨1, a, b⟩ := by
  rw [linkBasis_singletLabel, U_linkVacuum, linkBasis_apply, DFinsupp.single_smul]
  fin_cases a <;> fin_cases b <;> simp [monoNorm]

theorem star_pairWeight_mul_self : star (pairWeight 0) * pairWeight 0 = 2⁻¹ := by
  have h1 : star (pairWeight 0) = pairWeight 0 := by
    rw [pairWeight, Complex.invSqrt]
    simp
  rw [h1, pairWeight_mul_self]
  norm_num

variable {D} in
theorem basisInner_U_singlet (i j k l : Fin 2) :
    basisInner linkBasis ((normCoupling D hD).U i j (linkBasis singletLabel))
      ((normCoupling D hD).U k l (linkBasis singletLabel)) =
        if i = k ∧ j = l then (2⁻¹ : ℂ) else 0 := by
  classical
  rw [U_singlet, U_singlet, map_smul, map_smulₛₗ, LinearMap.smul_apply, basisInner_basis]
  have h1 : ((⟨1, i, j⟩ : LinkLabel) = ⟨1, k, l⟩) ↔ i = k ∧ j = l := by simp
  simp only [h1]
  split_ifs
  · rw [smul_eq_mul, smul_eq_mul, mul_one, starRingEnd_apply, mul_comm, star_pairWeight_mul_self]
  · rw [smul_zero, smul_zero]

variable {D} in
theorem basisInner_Urev_singlet (i j k l : Fin 2) :
    basisInner linkBasis ((normCoupling D hD).Urev i j (linkBasis singletLabel))
      ((normCoupling D hD).Urev k l (linkBasis singletLabel)) =
        if i = k ∧ j = l then (2⁻¹ : ℂ) else 0 := by
  rw [normCoupling_Urev, normCoupling_Urev]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [Fin.sum_univ_two, eps_apply_zero_zero, eps_apply_zero_one, eps_apply_one_zero,
      eps_apply_one_one, basisInner_U_singlet]

variable {D} in
/-- `U' = ε Uᵀ εᵀ`. -/
theorem Urev_eq_dualMatrix : (normCoupling D hD).gaugeLink.Urev =
    GaugeSystem.dualMatrix eps eps (normCoupling D hD).gaugeLink.U := by
  ext1 i j
  exact normCoupling_Urev hD i j

variable {D} in
/-- `U = ε U'ᵀ εᵀ`. -/
theorem U_eq_dualMatrix : (normCoupling D hD).gaugeLink.U =
    GaugeSystem.dualMatrix eps eps (normCoupling D hD).gaugeLink.Urev := by
  rw [Urev_eq_dualMatrix]
  ext1 i j
  simp only [GaugeSystem.dualMatrix, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_two, eps_apply_zero_zero, eps_apply_zero_one, eps_apply_one_zero,
      eps_apply_one_one]

theorem eps_transpose_mul_eps : eps.transpose * eps = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, eps_apply_zero_zero, eps_apply_zero_one,
      eps_apply_one_zero, eps_apply_one_one]

end Link

/-! ### The lattice -/

/-- Without hopping the Hamiltonian is the diagonal energy plus the loop terms. -/
theorem hermitianHamiltonian_zero_eq {V E : Type*} [LinearOrder V] [DecidableEq E] [Fintype V]
    [Fintype E] (Λ : Lattice V E) {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x)
    (β : P → ℂ) (g2 : ℝ) (m : V → ℝ) :
    hermitianHamiltonian D hD Λ plaq β g2 m 0 = diagTerm D hD Λ g2 m +
      ∑ p, GaugeSystem.loopTerm Λ (fun _ ↦ (normCoupling D hD).gaugeLink)
        (fun _ ↦ FermionFock.matter D) plaq β p := by
  rw [hermitianHamiltonian_eq, Fintype.sum_sum_type]
  have h1 : ∀ e, GaugeSystem.fluxTerms (RepBasis.system D (normCoupling D hD) Λ)
      (fun _ ↦ FermionFock.parity) plaq β Λ.linkPath 0 (.inr e) = 0 := fun e ↦ by
    rw [GaugeSystem.fluxTerms, Sum.elim_inr, Pi.zero_apply, zero_smul, star_zero, zero_smul,
      add_zero]
  rw [sum_eq_zero fun e _ ↦ h1 e, add_zero]
  rfl

section Lattice

variable {V E : Type*} [DecidableEq V] [DecidableEq E] (Λ : Lattice V E)

/-- The state of a site of lowest mass energy `m n`: empty for `m ≥ 0`, doubly occupied for
`m < 0`. -/
def siteVacuum (m : ℝ) : SiteLabel := if 0 ≤ m then .inl () else .inr (.inr ())

theorem mul_occupation_siteVacuum (m : ℝ) : m * occupation (siteVacuum m) = min 0 (2 * m) := by
  rw [siteVacuum]
  split_ifs with h
  · rw [min_eq_left (by linarith)]
    simp [occupation]
  · rw [min_eq_right (by linarith)]
    simp [occupation, mul_comm]

/-- The mass energy of a site has the gap `|m|`. -/
theorem mul_occupation_siteVacuum_add_le {m : ℝ} {k : SiteLabel} (hk : k ≠ siteVacuum m) :
    m * occupation (siteVacuum m) + |m| ≤ m * occupation k := by
  rw [siteVacuum] at hk ⊢
  split_ifs at hk ⊢ with h
  · rw [abs_of_nonneg h]
    rcases k with k | k | k
    · exact absurd rfl hk
    · simp [occupation]
    · simp only [occupation, Sum.elim_inl, Sum.elim_inr]
      linarith
  · rw [abs_of_neg (not_le.mp h)]
    rcases k with k | k | k
    · simp only [occupation, Sum.elim_inl, Sum.elim_inr]
      linarith [not_le.mp h]
    · simp only [occupation, Sum.elim_inl, Sum.elim_inr]
      linarith
    · exact absurd rfl hk

/-- The electric energy of a link has the gap `3 g² / 8`. -/
theorem le_spinEnergy {g2 : ℝ} (hg : 0 ≤ g2) {k : LinkLabel} (hk : k ≠ singletLabel) :
    3 * g2 / 8 ≤ spinEnergy g2 k := by
  have h1 : (1 : ℝ) ≤ k.1 := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr fun h ↦ hk (eq_singletLabel h)
  have h2 : (3 / 4 : ℝ) ≤ (k.1 : ℝ) / 2 * ((k.1 : ℝ) / 2 + 1) := by nlinarith
  rw [spinEnergy]
  nlinarith

variable [Fintype V] [Fintype E] {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x)
  (β : P → ℂ) (g2 : ℝ) (m : V → ℝ)

/-- **The untruncated `SU(2)` gauge theory with static fermions** on its Hilbert space: electric
energy, masses and loop terms, without hopping. -/
def staticFermionHamiltonian : ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ) →ₗ.[ℂ]
    ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ) :=
  GaugeSystem.loopHamiltonian Λ (fun _ ↦ (normCoupling D hD).gaugeLink)
    (fun _ ↦ FermionFock.matter D) (fun _ ↦ SU2Fermion.siteBasis) (fun _ ↦ linkBasis) plaq β
    (diagEnergy g2 m)

omit [Fintype V] [Fintype E] [Fintype P] in
variable {plaq} [Finite V] [Finite E] in
/-- **A loop on the vacuum**: `‖(β tr W(p) + h.c.) Ω‖² = 4 (Re β)²`. -/
theorem norm_loopTerm_vacuum_sq {p : P} (hp : (plaq p).2.links.card = (plaq p).2.length)
    (hp0 : 0 < (plaq p).2.length) (oM : V → SiteLabel) :
    ‖toL2 (configBasis V E) (GaugeSystem.loopTerm Λ (fun _ ↦ (normCoupling D hD).gaugeLink)
      (fun _ ↦ FermionFock.matter D) plaq β p
        (configBasis V E (oM, fun _ ↦ singletLabel)))‖ ^ 2 = 4 * (β p).re ^ 2 := by
  have h1 := GaugeSystem.norm_wilsonLoop_vacuum Λ (fun _ ↦ (normCoupling D hD).gaugeLink)
    (fun _ ↦ FermionFock.matter D) (fun _ ↦ SU2Fermion.siteBasis) (fun _ ↦ linkBasis) oM
    (fun _ ↦ singletLabel) (fun _ ↦ isAdjoint_U hD) (fun _ ↦ basisInner_U_singlet hD)
    (fun _ ↦ basisInner_Urev_singlet hD) (by simp) (plaq p).2 hp hp0
  have h2 := (GaugeSystem.tensor Λ (fun _ ↦ (normCoupling D hD).gaugeLink)
    (fun _ ↦ FermionFock.matter D)).wilsonLoop_reverse (A := eps) (B := eps) eps_transpose_mul_eps
      (fun _ ↦ Urev_eq_dualMatrix hD) (fun _ ↦ U_eq_dualMatrix hD) (plaq p).2 hp
  have h3 : β p + star (β p) = ((2 * (β p).re : ℝ) : ℂ) := Complex.add_conj _
  rw [GaugeSystem.loopTerm, h2, ← add_smul, h3, LinearMap.smul_apply, map_smul, norm_smul, h1,
    mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

variable {g2 m} {J Δ : ℝ} {k n : ℕ}

/-- **The vacuum energy of `SU(2)` gauge theory at strong coupling, uniformly in the volume**, for
the untruncated theory with static fermions on any finite lattice, with `g2 = g²`. Let every loop
follow no link twice and have between `n ≥ 1` and `k` links, with different sets of links for
different loops, and let `4 Σ_{p ∋ e} |β_p| ≤ J` for every link. If `8 J ≤ Δ` for a `Δ > 0` with
`Δ ≤ 3 g² / 8` and `Δ ≤ |m_v|`, and `32 k J ≤ 3 g² n`, the ground state energy is
`Σ_v min(0, 2 m_v) - Σ_p 4 (Re β_p)² / ((3 g² / 8) |p|)` up to
`8 (8 k J / (3 g² n))² Σ_p 4 |β_p|`. -/
theorem abs_lowestEnergy_staticFermionHamiltonian_sub_le (hΔ : 0 < Δ) (hΔg : Δ ≤ 3 * g2 / 8)
    (hΔm : ∀ v, Δ ≤ |m v|) (hplaq : ∀ p, (plaq p).2.links.card = (plaq p).2.length) (hn0 : 0 < n)
    (hn : ∀ p, n ≤ (plaq p).2.length) (hk : ∀ p, (plaq p).2.length ≤ k)
    (hinj : Function.Injective fun p ↦ (plaq p).2.links) (hJ0 : 0 ≤ J)
    (hJ : ∀ e, 4 * ∑ p with e ∈ (plaq p).2.links, ‖β p‖ ≤ J) (hJΔ : 8 * J ≤ Δ)
    (hkJ : 32 * (k * J) ≤ 3 * g2 * n) :
    |lowestEnergy (staticFermionHamiltonian D hD Λ plaq β g2 m) -
        (∑ v, min 0 (2 * m v) -
          ∑ p, 4 * (β p).re ^ 2 / (3 * g2 / 8 * (plaq p).2.length))| ≤
      8 * (k * J / (3 * g2 / 8 * n)) ^ 2 * ∑ p, 4 * ‖β p‖ := by
  have hg : 0 < g2 := by linarith
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hC : ∀ A : Module.End ℂ (LGT.RepBasis.Space fun k : ℕ ↦ Fin (k + 1)),
      LGT.RepBasis.electric (casimir (g2 : ℂ)) * A *
        LGT.RepBasis.blockProj (fun k : ℕ ↦ Fin (k + 1)) 0 = (g2 / 2 * (3 / 4) : ℂ) •
          (A * LGT.RepBasis.blockProj (fun k : ℕ ↦ Fin (k + 1)) 0) →
      LGT.RepBasis.electric (casimir (g2 : ℂ)) (A (linkBasis singletLabel)) =
        ((3 * g2 / 8 : ℝ) : ℂ) • A (linkBasis singletLabel) := fun A hA ↦ by
    have h1 := LinearMap.congr_fun hA linkVacuum
    simp only [mul_apply_eq_comp, LinearMap.smul_apply,
      LGT.RepBasis.blockProj_linkVacuum] at h1
    rw [linkBasis_singletLabel, h1]
    congr 1
    push_cast
    ring
  have hcard : ∀ p, (2 : ℝ) * Fintype.card (Fin 2) * ‖β p‖ = 4 * ‖β p‖ := fun p ↦ by
    rw [Fintype.card_fin]
    push_cast
    ring
  have key := GaugeSystem.abs_lowestEnergy_loopHamiltonian_sub_le Λ
    (fun _ ↦ (normCoupling D hD).gaugeLink) (fun _ ↦ FermionFock.matter D)
    (fun _ ↦ SU2Fermion.siteBasis) (fun _ ↦ linkBasis) (fun v ↦ siteVacuum (m v))
    (fun _ ↦ singletLabel) (isUnitary D hD Λ)
    (C := fun _ ↦ LGT.RepBasis.electric (casimir (g2 : ℂ))) (a := fun _ ↦ spinEnergy g2)
    (c := 3 * g2 / 8) (fun _ ↦ electric_casimir_linkBasis g2)
    (fun _ ↦ by simp [spinEnergy, singletLabel])
    (fun _ i j ↦ hC _ (electric_mul_U_mul_blockProj D hD g2 i j))
    (fun _ i j ↦ hC _ (electric_mul_Urev_mul_blockProj D hD g2 i j)) plaq β
    (d := fun v k ↦ m v * occupation k) (Δ := Δ) (ε := 3 * g2 / 8 * n) (J := J) (k := k) hΔ
    (fun _ _ h ↦ hΔg.trans (le_spinEnergy hg.le h))
    (fun v _ h ↦ (add_le_add_right (hΔm v) _).trans (mul_occupation_siteVacuum_add_le h))
    hplaq hk hinj (by positivity)
    (fun p ↦ mul_le_mul_of_nonneg_left (by exact_mod_cast hn p) (by positivity)) hJ0
    (fun e ↦ by simp only [hcard, ← mul_sum]; exact hJ e) hJΔ (by linarith)
  simp only [hcard, mul_occupation_siteVacuum,
    norm_loopTerm_vacuum_sq D hD Λ β (hplaq _) (hn0.trans_le (hn _))] at key
  exact key

end Lattice

/-! ### The periodic square lattice -/

section Torus

variable {L : ℕ} [NeZero L] {g2 : ℝ}

/-- **The strong-coupling vacuum energy of `SU(2)` on the periodic square lattice** of any side
`L ≥ 2`: if `512 |β| ≤ 3 g²` and `64 |β| ≤ |m_v|`, it is
`Σ_v min(0, 2 m_v) - L² · 8 (Re β)² / (3 g²)` up to `L² · 14564 |β|³ / g⁴`. -/
theorem abs_lowestEnergy_squareTorus_sub_le (hL : 2 ≤ L) (hg : 0 < g2) {β : ℂ}
    {m : ZMod L × ZMod L → ℝ} (hm0 : ∀ v, m v ≠ 0) (hm : ∀ v, 64 * ‖β‖ ≤ |m v|)
    (hβ : 512 * ‖β‖ ≤ 3 * g2) :
    |lowestEnergy (staticFermionHamiltonian D hD (squareTorus L) (squareTorusPlaquettes L)
        (fun _ ↦ β) g2 m) - (∑ v, min 0 (2 * m v) - L ^ 2 * (8 * β.re ^ 2 / (3 * g2)))| ≤
      L ^ 2 * (14564 * ‖β‖ ^ 3 / g2 ^ 2) := by
  have hcard : ((univ : Finset (ZMod L × ZMod L)).card : ℝ) = L ^ 2 := by
    rw [card_univ, Fintype.card_prod, ZMod.card]
    push_cast
    ring
  -- the gap: the least of `3 g² / 8` and the masses
  obtain ⟨Δ, hΔ, hΔg, hΔm, hΔβ⟩ : ∃ Δ : ℝ, 0 < Δ ∧ Δ ≤ 3 * g2 / 8 ∧ (∀ v, Δ ≤ |m v|) ∧
      64 * ‖β‖ ≤ Δ := by
    obtain ⟨v, -, hv⟩ := exists_min_image univ (fun v ↦ |m v|) univ_nonempty
    exact ⟨min (3 * g2 / 8) |m v|, lt_min (by positivity) (abs_pos.mpr (hm0 v)),
      min_le_left _ _, fun w ↦ (min_le_right _ _).trans (hv w (mem_univ w)),
      le_min (by linarith) (hm v)⟩
  have key := abs_lowestEnergy_staticFermionHamiltonian_sub_le D hD (squareTorus L)
    (plaq := squareTorusPlaquettes L) (fun _ ↦ β) (J := 8 * ‖β‖) (k := 4) (n := 4) hΔ hΔg hΔm
    (card_links_squarePlaquette hL) (by norm_num) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (injective_links_squarePlaquette hL) (by positivity)
    (fun e ↦ by
      rw [sum_const, nsmul_eq_mul]
      have h1 : (#{v : ZMod L × ZMod L | e ∈ (squarePlaquette v).links} : ℝ) ≤ 2 := by
        exact_mod_cast card_filter_mem_links_squarePlaquette_le e
      have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg β)
      change 4 * ((#{v : ZMod L × ZMod L | e ∈ (squarePlaquette v).links} : ℝ) * ‖β‖) ≤ _
      linarith)
    (by linarith) (by push_cast; linarith)
  have h7 : ∀ v : ZMod L × ZMod L, 4 * β.re ^ 2 /
      (3 * g2 / 8 * ((squareTorusPlaquettes L v).2.length : ℝ)) = 8 * β.re ^ 2 / (3 * g2) := by
    intro v
    rw [show (squareTorusPlaquettes L v).2.length = 4 from length_squarePlaquette v]
    push_cast
    field_simp
  simp only [h7] at key
  rw [sum_const, nsmul_eq_mul, hcard, sum_const, nsmul_eq_mul, hcard] at key
  refine key.trans ?_
  have h8 : 8 * (((4 : ℕ) : ℝ) * (8 * ‖β‖) / (3 * g2 / 8 * ((4 : ℕ) : ℝ))) ^ 2 *
      (L ^ 2 * (4 * ‖β‖)) = L ^ 2 * (131072 / 9 * ‖β‖ ^ 3 / g2 ^ 2) := by
    push_cast
    field_simp
    ring
  rw [h8]
  gcongr
  norm_num

/-- **The strong-coupling vacuum energy of the Kogut–Susskind Hamiltonian of `SU(2)`** with
`β = -1 / (2 g²)`, the magnetic term `-(1 / (2 g²)) Σ_p (tr W(p) + h.c.)`, on the periodic square
lattice of any side `L ≥ 2`, with static fermions of masses `m_v ≥ 32 / g²`: for `g⁴ ≥ 86` it is
`-2 / (3 g⁶)` per plaquette up to `1821 / g¹⁰`. Here `g2 = g²`. -/
theorem abs_lowestEnergy_squareTorus_kogutSusskind_sub_le (hL : 2 ≤ L) (hg : 0 < g2)
    {m : ZMod L × ZMod L → ℝ} (hm : ∀ v, 32 / g2 ≤ m v) (hg4 : 86 ≤ g2 ^ 2) :
    |lowestEnergy (staticFermionHamiltonian D hD (squareTorus L) (squareTorusPlaquettes L)
        (fun _ ↦ ((-1 / (2 * g2) : ℝ) : ℂ)) g2 m) / L ^ 2 + 2 / (3 * g2 ^ 3)| ≤
      1821 / g2 ^ 5 := by
  have hn : ‖((-1 / (2 * g2) : ℝ) : ℂ)‖ = 1 / (2 * g2) := by
    rw [Complex.norm_real, Real.norm_eq_abs, neg_div, abs_neg, abs_of_pos (by positivity)]
  have hL2 : (0 : ℝ) < L ^ 2 := by
    have : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
    positivity
  have hm0 : ∀ v, 0 < m v := fun v ↦ (by positivity : (0 : ℝ) < 32 / g2).trans_le (hm v)
  have key := abs_lowestEnergy_squareTorus_sub_le D hD hL hg (β := ((-1 / (2 * g2) : ℝ) : ℂ))
    (fun v ↦ (hm0 v).ne')
    (fun v ↦ by
      rw [hn, abs_of_pos (hm0 v)]
      refine le_trans (le_of_eq ?_) (hm v)
      field_simp
      norm_num)
    (by
      rw [hn, mul_one_div, div_le_iff₀ (by positivity)]
      nlinarith)
  rw [hn, sum_eq_zero fun v _ ↦ min_eq_left (by linarith [hm0 v]), Complex.ofReal_re] at key
  set e := lowestEnergy (staticFermionHamiltonian D hD (squareTorus L) (squareTorusPlaquettes L)
        (fun _ ↦ ((-1 / (2 * g2) : ℝ) : ℂ)) g2 m)
  have h1 : e / L ^ 2 + 2 / (3 * g2 ^ 3) =
      (e - (0 - L ^ 2 * (8 * (-1 / (2 * g2)) ^ 2 / (3 * g2)))) / L ^ 2 := by
    field_simp
    ring
  rw [h1, abs_div, abs_of_pos hL2, div_le_iff₀ hL2]
  refine key.trans ?_
  have h2 : (L : ℝ) ^ 2 * (14564 * (1 / (2 * g2)) ^ 3 / g2 ^ 2) =
      (14564 / 8) / g2 ^ 5 * L ^ 2 := by
    field_simp
    norm_num
  rw [h2]
  gcongr
  norm_num

end Torus

end Untruncated

end SU2Lattice

end LGT

end
