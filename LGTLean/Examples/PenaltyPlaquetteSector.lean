/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PenaltyPlaquette
import LGTLean.Realization.Compression
import LGTLean.Reduction.GaussPenaltyBound

/-!
# Plaquettes from a Gauss-law penalty: the sector of fixed atom number

The bosonic proposal of `LGT.PenaltyPlaquette` lives on the Fock space of the links, where the
hops `a†_p a_q` are unbounded. The hops conserve the total number of atoms, so the Hamiltonian
`H = λ Σ_n G_n² + V`, `V = Σ_k t_k a†_{p k} a_{q k}`, preserves the sector of `N` atoms, which is
finite dimensional. There `‖a†_p a_q‖ ≤ (N + 1) / 2` for `p ≠ q`, because the hop has the matrix
elements `√n_q √(n_p + 1)` and `n_p + n_q ≤ N`, and the sum Gauss law with integer charges has the
gap `Σ_n ‖G_n x‖² ≥ ‖x‖²` off the gauge-invariant subspace (commuting diagonal generators with
integer eigenvalues). `LGT.GaussPenaltyBound` therefore applies with `g = 1`, `c = 2` and any
`v ≥ Σ_k |t_k| (N + 1) / 2` with `4 v ≤ λ`: the eigenvalues of `H` with `2 |e| ≤ λ` and those of
the second-order term `-(2λ)⁻¹ P V² P` on the gauge-invariant subspace match in both directions
up to `2 v³ / λ²`, and their number is the dimension of that subspace.

*Uniformity in the atom number.* With amplitudes `t_k / N₀`, `N₀` the condensate occupation, and
`N + 1 ≤ C N₀` atoms, `v = Σ_k |t_k| C / 2` does not depend on `N₀`.

The sector operators are the compressions (`LGT.Compression.compress`) of the Fock-space operators
of `LGT.Boson` and `LGT.PenaltyPlaquette`, not new definitions.

**Scope restriction (sector of fixed atom number):** the source has the Fock space. The constant
`v` grows with `N` and with the number of hops, or, with amplitudes `t_k / N₀`, with `C`, which is
at least of the order of the number of links. The quantum-rotor approximation `a ≈ √N₀ e^{iθ}` near
the condensate is in `LGTLean.Examples.PenaltyPlaquetteRotor`. See
`docs/paper-gaps/zcr16_penalty_second_order.tex`.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312, `eq:HG` (lines 1749–1760), lines 1773–1793
(condensates of `N₀` atoms), the figure `fig:Generation-of-plaquette` (lines 1815–1834) and
`eq:modgauss` (lines 1842–1844), where no error bound is given.

## Main definitions

* `LGT.PenaltyPlaquette.sector` — the configurations of `N` atoms.
* `LGT.PenaltyPlaquette.gaussSector`, `LGT.PenaltyPlaquette.gaugeSector`,
  `LGT.PenaltyPlaquette.hopSector` — the sum Gauss law, the gauge-invariant subspace and the hops
  on the sector.
* `LGT.PenaltyPlaquette.HopFamily.hops`, `LGT.PenaltyPlaquette.HopFamily.hamiltonian`,
  `LGT.PenaltyPlaquette.HopFamily.secondOrder` — `V`, `H = H_G + V` and `-(2λ)⁻¹ P V² P`.

## Main results

* `LGT.Compression.norm_sq_le_sum_norm_sq_compress_diagEnd` — the gap `1` of integer-valued
  diagonal generators.
* `LGT.PenaltyPlaquette.norm_hopSector_le` — `‖a†_p a_q‖ ≤ (N + 1) / 2` on the sector.
* `LGT.PenaltyPlaquette.exists_hasEigenvalue_secondOrder_sector`,
  `LGT.PenaltyPlaquette.exists_hasEigenvalue_of_hasEigenvalue_secondOrder_sector`,
  `LGT.PenaltyPlaquette.card_two_mul_abs_eigenvalues_le_sector` — the second-order effective
  Hamiltonian on the sector, in both directions and with multiplicities.
* `LGT.PenaltyPlaquette.exists_hasEigenvalue_secondOrder_sector_uniform`,
  `LGT.PenaltyPlaquette.exists_hasEigenvalue_of_hasEigenvalue_secondOrder_sector_uniform` — the
  same with constants uniform in `N₀`.
-/

namespace LGT

namespace Compression

variable {X : Type*} [DecidableEq X] {s : Finset X}

/-- **The gap of commuting diagonal operators with integer entries**: if `g_n` takes integer
values on `s`, then `Σ_n ‖G_n x‖² ≥ ‖x‖²` for `G_n` the compression of `g_n` and `x`
orthogonal to the common kernel of the `G_n`. This is the gap `g = 1` of the penalty for an
integer Gauss law, arXiv:1503.02312, `eq:HG` (lines 1749–1760). -/
theorem norm_sq_le_sum_norm_sq_compress_diagEnd {ι : Type*} [Fintype ι] {g : ι → X → ℂ}
    (hg : ∀ n, ∀ c ∈ s, ∃ z : ℤ, g n c = z) {x : EuclideanSpace ℂ s}
    (hx : x ∈ (GaussPenaltyBound.gaugeInvariant fun n ↦ compress s (diagEnd (g n)))ᗮ) :
    1 * ‖x‖ ^ 2 ≤ ∑ n, ‖compress s (diagEnd (g n)) x‖ ^ 2 := by
  have hx0 : ∀ c : s, (∀ n, g n c = 0) → x c = 0 := by
    intro c hc
    have hmem : EuclideanSpace.single c (1 : ℂ) ∈
        GaussPenaltyBound.gaugeInvariant fun n ↦ compress s (diagEnd (g n)) := by
      rw [GaussPenaltyBound.mem_gaugeInvariant]
      intro n
      ext c'
      rw [compress_diagEnd_apply, PiLp.single_apply]
      by_cases h : c' = c
      · subst h
        simp [hc n]
      · simp [h]
    have := Submodule.inner_right_of_mem_orthogonal hmem hx
    rwa [EuclideanSpace.inner_single_left, map_one, one_mul] at this
  rw [one_mul, EuclideanSpace.norm_sq_eq]
  simp_rw [EuclideanSpace.norm_sq_eq, compress_diagEnd_apply, norm_mul, mul_pow]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  by_cases h : ∀ n, g n c = 0
  · simp [hx0 c h]
  · obtain ⟨n, hn⟩ := not_forall.mp h
    obtain ⟨z, hz⟩ := hg n c c.property
    have hz0 : z ≠ 0 := by rintro rfl; exact hn (by simp [hz])
    have h1 : 1 ≤ ‖g n c‖ ^ 2 := by
      rw [hz, Complex.norm_intCast]
      have : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz0
      nlinarith [abs_nonneg (z : ℝ)]
    calc ‖x c‖ ^ 2 ≤ ‖g n c‖ ^ 2 * ‖x c‖ ^ 2 := by nlinarith [sq_nonneg ‖x c‖]
      _ ≤ ∑ n, ‖g n c‖ ^ 2 * ‖x c‖ ^ 2 :=
        Finset.single_le_sum (f := fun n ↦ ‖g n c‖ ^ 2 * ‖x c‖ ^ 2)
          (fun _ _ ↦ by positivity) (Finset.mem_univ n)

/-- **Compression preserves the shift relation with diagonal generators**, for every operator:
matrix elements that are left out do not matter. -/
theorem shifts_compress_diagEnd {ι : Type*} {g : ι → X → ℂ} {Y : Module.End ℂ (X →₀ ℂ)}
    {δ : ι → ℂ} (h : GaussPenalty.Shifts (fun n ↦ diagEnd (g n)) Y δ) :
    GaussPenalty.Shifts (fun n ↦ compress s (diagEnd (g n))) (compress s Y) δ := by
  intro n
  ext x c'
  have h1 : ∀ c : s, g n c' * Y (Finsupp.single (c : X) 1) c' =
      Y (Finsupp.single (c : X) 1) c' * (g n c + δ n) := fun c ↦ by
    have h2 := DFunLike.congr_fun (LinearMap.congr_fun (h n) (Finsupp.single (c : X) 1)) (c' : X)
    simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply,
      one_apply_eq_self, diagEnd_single, diagEnd_apply, mul_one] at h2
    rw [h2, ← Finsupp.smul_single_one, ← add_smul, map_smul, Finsupp.smul_apply, smul_eq_mul,
      mul_comm]
  rw [mul_apply_eq_comp, compress_diagEnd_apply, compress_apply, mul_apply_eq_comp,
    compress_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, PiLp.add_apply,
    PiLp.smul_apply, compress_diagEnd_apply, smul_eq_mul, ← add_mul, ← mul_assoc, ← mul_assoc,
    h1 c]

end Compression

namespace PenaltyPlaquette

open Boson GaussPenalty GaussPenaltyBound Compression Module.End

open scoped InnerProductSpace

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-! ### The hops on number states -/

section Hop

variable {p q : E}

omit [Fintype E] in
/-- **The hop on a number state**, with the weight `√n_q √(n_p + 1)`. -/
theorem hop_single (p q : E) (n : E → ℕ) :
    (cr p * an q) (Finsupp.single n 1) =
      Finsupp.single (n - Boson.e q + Boson.e p)
        (Boson.sq (n q) * Boson.sq ((n - Boson.e q) p + 1)) := by
  rw [mul_apply_eq_comp, an_single, cr_single, mul_one, mul_comm]

omit [Fintype E] in
/-- A hop is injective on the occupations with `n_q ≠ 0`, where its weight does not vanish. -/
theorem hop_injOn {s : Finset (E → ℕ)} {w : (E → ℕ) → ℂ} (hw : ∀ n, w n ≠ 0 → n q ≠ 0) :
    ∀ n ∈ s, ∀ m ∈ s, w n ≠ 0 → w m ≠ 0 →
      n - Boson.e q + Boson.e p = m - Boson.e q + Boson.e p → n = m := by
  intro n _ m _ hn hm h
  have h' := congrArg (· - Boson.e p) h
  simp only [add_e_sub_e] at h'
  rw [← sub_e_add_e (hw n hn), h', sub_e_add_e (hw m hm)]

/-- **The adjoint of a weighted hop**: an operator `|n⟩ ↦ w(n) |n - e_q + e_p⟩` and an operator
`|n⟩ ↦ z(n) |n - e_p + e_q⟩`, whose weights vanish when there is no atom to move, are adjoint on
every finite set of configurations if `z(n - e_q + e_p) = conj w(n)` for `n_q ≠ 0`. -/
theorem inner_compress_hop {s : Finset (E → ℕ)} {Y Z : Module.End ℂ (Fock E)}
    {w z : (E → ℕ) → ℂ}
    (hY : ∀ n, Y (Finsupp.single n 1) = Finsupp.single (n - Boson.e q + Boson.e p) (w n))
    (hZ : ∀ n, Z (Finsupp.single n 1) = Finsupp.single (n - Boson.e p + Boson.e q) (z n))
    (hw : ∀ n, w n ≠ 0 → n q ≠ 0) (hz : ∀ n, z n ≠ 0 → n p ≠ 0)
    (h : ∀ n, n q ≠ 0 → z (n - Boson.e q + Boson.e p) = starRingEnd ℂ (w n))
    (x y : EuclideanSpace ℂ s) : ⟪compress s Y x, y⟫_ℂ = ⟪x, compress s Z y⟫_ℂ := by
  have key : ∀ {a b : E} {n : E → ℕ}, n a ≠ 0 →
      n - Boson.e a + Boson.e b - Boson.e b + Boson.e a = n := fun hn ↦ by
    rw [add_e_sub_e, sub_e_add_e hn]
  refine inner_compress_of_single hY hZ (fun n hn ↦ ⟨key (hw n hn), h n (hw n hn)⟩)
    (fun n hn ↦ ⟨key (hz n hn), ?_⟩) x y
  have h1 := h (n - Boson.e p + Boson.e q) (by simp)
  rw [key (hz n hn)] at h1
  rw [h1, Complex.conj_conj]

/-- **The hops `a†_p a_q` and `a†_q a_p` are adjoint** on every finite set of configurations. -/
theorem inner_compress_cr_mul_an (s : Finset (E → ℕ)) (p q : E) (x y : EuclideanSpace ℂ s) :
    ⟪compress s (cr p * an q) x, y⟫_ℂ = ⟪x, compress s (cr q * an p) y⟫_ℂ := by
  have h0 : ∀ {a b : E} {n : E → ℕ}, Boson.sq (n a) * Boson.sq ((n - Boson.e a) b + 1) ≠ 0 →
      n a ≠ 0 := fun h h0 ↦ h (by rw [h0, Boson.sq_zero, zero_mul])
  refine inner_compress_hop (hop_single p q) (hop_single q p) (fun _ ↦ h0) (fun _ ↦ h0)
    (fun n hn ↦ ?_) x y
  rw [add_e_sub_e, Pi.add_apply, e_self, Pi.sub_apply n _ q, e_self,
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn), map_mul, mul_comm]
  simp only [Boson.sq, Complex.conj_ofReal]

end Hop

/-! ### The sector of `N` atoms -/

variable (E) in
/-- The configurations of `N` atoms on the links: `n : E → ℕ` with `Σ_e n_e = N`. -/
def sector (N : ℕ) : Finset (E → ℕ) :=
  (Fintype.piFinset fun _ ↦ Finset.range (N + 1)).filter fun n ↦ ∑ e, n e = N

/-- Membership in the sector of `N` atoms. -/
theorem mem_sector {N : ℕ} {n : E → ℕ} : n ∈ sector E N ↔ ∑ e, n e = N := by
  simp only [sector, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h e
  have := Finset.single_le_sum (f := n) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ e)
  omega

/-- A hop conserves the number of atoms. -/
theorem sum_sub_e_add_e {n : E → ℕ} {q : E} (hn : n q ≠ 0) (p : E) :
    ∑ e, (n - Boson.e q + Boson.e p) e = ∑ e, n e := by
  have h1 : ∀ i : E, ∑ e, Boson.e i e = 1 := fun i ↦ by simp [Boson.e]
  have h2 : ∑ e, n e = ∑ e, (n - Boson.e q) e + 1 := by
    conv_lhs => rw [← sub_e_add_e hn]
    simp only [Pi.add_apply, Finset.sum_add_distrib, h1]
  simp only [Pi.add_apply, Finset.sum_add_distrib, h1, h2]

/-- A hop preserves the sector of `N` atoms. -/
theorem preserves_hop (N : ℕ) (p q : E) : Preserves (sector E N) (cr p * an q) := by
  intro c hc m hm
  rw [mul_apply_eq_comp, an_single, cr_single, Finsupp.single_apply]
  refine ite_eq_right_iff.mpr fun h ↦ ?_
  by_cases hq : c q = 0
  · rw [hq, Boson.sq_zero, zero_mul, mul_zero]
  · exact absurd (mem_sector.mpr (h ▸ (sum_sub_e_add_e hq p).trans (mem_sector.mp hc))) hm

variable (Λ : Lattice V E)

/-- The sum Gauss law `G_n` on the sector of `N` atoms, with integer charges `d`: the
compression of `LGT.PenaltyPlaquette.gauss`. Source: arXiv:1503.02312, `eq:modgauss`. -/
noncomputable def gaussSector (d : V → ℤ) (N : ℕ) (v : V) :
    Module.End ℂ (EuclideanSpace ℂ (sector E N)) :=
  compress (sector E N) (gauss Λ (fun v ↦ (d v : ℂ)) v)

omit [Fintype V] in
/-- `gaussSector` unfolds to the compression of a diagonal operator. -/
theorem gaussSector_eq (d : V → ℤ) (N : ℕ) :
    gaussSector Λ d N =
      fun v ↦ compress (sector E N) (diagEnd fun n ↦ ∑ e, inc Λ v e * (n e : ℂ) - (d v : ℂ)) :=
  rfl

omit [Fintype V] [DecidableEq E] in
/-- With integer charges, the sum Gauss law takes integer values. -/
theorem gauss_int (d : V → ℤ) (v : V) (n : E → ℕ) :
    ∃ z : ℤ, ∑ e, inc Λ v e * (n e : ℂ) - (d v : ℂ) = z :=
  ⟨∑ e, ((if Λ.src e = v then 1 else 0) + (if Λ.dst e = v then 1 else 0)) * (n e : ℤ) - d v, by
    simp [inc, apply_ite (Int.cast : ℤ → ℂ)]⟩

omit [Fintype V] in
/-- The Gauss generators on the sector are symmetric. -/
theorem isSymmetric_gaussSector (d : V → ℤ) (N : ℕ) (v : V) :
    (gaussSector Λ d N v).IsSymmetric := by
  rw [gaussSector_eq]
  exact isSymmetric_compress_diagEnd fun c _ ↦ by
    obtain ⟨z, hz⟩ := gauss_int Λ d v c
    rw [hz, map_intCast]

/-- **The Gauss law with integer charges has gap `1` on the sector**:
`Σ_n ‖G_n x‖² ≥ ‖x‖²` off the gauge-invariant subspace. Source: arXiv:1503.02312, `eq:HG`
(lines 1749–1760) and `eq:modgauss`. -/
theorem gap_gaussSector (d : V → ℤ) (N : ℕ) :
    ∀ x ∈ (gaugeInvariant (gaussSector Λ d N))ᗮ,
      1 * ‖x‖ ^ 2 ≤ ∑ v, ‖gaussSector Λ d N v x‖ ^ 2 := by
  rw [gaussSector_eq]
  intro x hx
  have hg : ∀ v, ∀ c ∈ sector E N, ∃ z : ℤ, ∑ e, inc Λ v e * (c e : ℂ) - (d v : ℂ) = z :=
    fun v c _ ↦ gauss_int Λ d v c
  exact norm_sq_le_sum_norm_sq_compress_diagEnd hg hx

/-- **The gauge-invariant subspace of the sector of `N` atoms.** -/
noncomputable abbrev gaugeSector (d : V → ℤ) (N : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ (sector E N)) :=
  gaugeInvariant (gaussSector Λ d N)

/-- The penalty vanishes on the gauge-invariant subspace. -/
theorem penalty_apply_of_mem_gaugeSector (d : V → ℤ) (N : ℕ) (l : ℂ) :
    ∀ x ∈ gaugeSector Λ d N, penalty (gaussSector Λ d N) l x = 0 := fun _ hx ↦
  penalty_apply_of_isGaugeInvariant _ (mem_gaugeInvariant.mp hx)

/-- **The penalty is at least `λ`** off the gauge-invariant subspace. -/
theorem gap_penalty_gaussSector (d : V → ℤ) (N : ℕ) {l : ℝ} (hl : 0 ≤ l) :
    ∀ x ∈ (gaugeSector Λ d N)ᗮ,
      l * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, penalty (gaussSector Λ d N) (l : ℂ) x⟫_ℂ := by
  simpa only [mul_one] using gap_penalty (isSymmetric_gaussSector Λ d N) hl (gap_gaussSector Λ d N)

/-- The hop `a†_p a_q` on the sector of `N` atoms: the compression of the hop on the Fock
space. Source: arXiv:1503.02312, `fig:Generation-of-plaquette`. -/
noncomputable def hopSector (N : ℕ) (p q : E) : Module.End ℂ (EuclideanSpace ℂ (sector E N)) :=
  compress (sector E N) (cr p * an q)

omit [Fintype V] in
/-- **A hop on the sector shifts the Gauss law by `inc p - inc q`.** -/
theorem shifts_hopSector (d : V → ℤ) (N : ℕ) {p q : E} (hpq : p ≠ q) :
    Shifts (gaussSector Λ d N) (hopSector N p q) fun v ↦ inc Λ v p - inc Λ v q :=
  shifts_compress_diagEnd (shifts_hop Λ _ hpq)

/-- **A hop on the sector of `N` atoms has norm at most `(N + 1) / 2`**: its matrix elements are
`√n_q √(n_p + 1)` with `n_p + n_q ≤ N`. -/
theorem norm_hopSector_le (N : ℕ) {p q : E} (hpq : p ≠ q) (x : EuclideanSpace ℂ (sector E N)) :
    ‖hopSector N p q x‖ ≤ (N + 1) / 2 * ‖x‖ := by
  refine norm_compress_le_of_single (fun n _ ↦ hop_single p q n)
    (hop_injOn fun n h h0 ↦ h (by rw [h0, Boson.sq_zero, zero_mul])) (by positivity) fun n _ ↦ ?_
  have h : (n : E → ℕ) p + (n : E → ℕ) q ≤ N := by
    refine le_of_le_of_eq ?_ (mem_sector.mp n.property)
    rw [← Finset.sum_pair hpq]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have h' : ((n : E → ℕ) p : ℝ) + (n : E → ℕ) q ≤ N := by exact_mod_cast h
  rw [sub_e_apply_of_ne hpq, norm_mul, Boson.sq, Boson.sq, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h1 := two_mul_le_add_sq √(((n : E → ℕ) q : ℕ) : ℝ) √(((n : E → ℕ) p + 1 : ℕ) : ℝ)
  rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)] at h1
  push_cast at h1 ⊢
  linarith

variable {Λ}

/-! ### The Hamiltonian and its second-order effective Hamiltonian -/

section Effective

variable {κ : Type*} [Fintype κ] (h : HopFamily Λ κ) (d : V → ℤ) (N : ℕ)

namespace HopFamily

/-- **The hops `V = Σ_k t_k a†_{p k} a_{q k}`** on the sector of `N` atoms. -/
noncomputable def hops : Module.End ℂ (EuclideanSpace ℂ (sector E N)) :=
  ∑ k, h.amp k • hopSector N (h.p k) (h.q k)

/-- **The Hamiltonian `H = λ Σ_n G_n² + V`** on the sector of `N` atoms. Source:
arXiv:1503.02312, `eq:HG` (lines 1749–1760). -/
noncomputable def hamiltonian (l : ℝ) : Module.End ℂ (EuclideanSpace ℂ (sector E N)) :=
  penalty (gaussSector Λ d N) (l : ℂ) + h.hops N

/-- **The second-order effective Hamiltonian `-(2λ)⁻¹ P V² P`** on the gauge-invariant subspace of
the sector of `N` atoms. Source: arXiv:1503.02312, lines 1815–1834. -/
noncomputable def secondOrder (l : ℝ) : Module.End ℂ (gaugeSector Λ d N) :=
  Feshbach.effectiveOn (gaugeSector Λ d N) (h.hops N) (((l * 2 : ℝ) : ℂ)⁻¹ • 1)

theorem hops_apply (x : EuclideanSpace ℂ (sector E N)) :
    h.hops N x = ∑ k, h.amp k • hopSector N (h.p k) (h.q k) x := by
  simp [hops]

/-- The sum of the hops is symmetric. -/
theorem isSymmetric_hops : (h.hops N).IsSymmetric :=
  h.isSymmetric_sum_smul fun k x y ↦ by
    rw [h.p_rev, h.q_rev]
    exact inner_compress_cr_mul_an _ _ _ x y

/-- The Hamiltonian is symmetric. -/
theorem isSymmetric_hamiltonian (l : ℝ) : (h.hamiltonian d N l).IsSymmetric :=
  (isSymmetric_penalty (isSymmetric_gaussSector Λ d N) l).add (h.isSymmetric_hops N)

/-- The second-order effective Hamiltonian is symmetric. -/
theorem isSymmetric_secondOrder (l : ℝ) : (h.secondOrder d N l).IsSymmetric :=
  Feshbach.isSymmetric_effectiveOn_smul_one (h.isSymmetric_hops N)
    (by rw [map_inv₀, Complex.conj_ofReal])

/-- **The hops on the sector of `N` atoms have norm at most `Σ_k |t_k| (N + 1) / 2`.** -/
theorem norm_hops_le (x : EuclideanSpace ℂ (sector E N)) :
    ‖h.hops N x‖ ≤ h.weight * (N + 1) / 2 * ‖x‖ := by
  rw [hops_apply]
  exact (h.norm_sum_smul_le fun k ↦ norm_hopSector_le N (h.ne k) x).trans_eq (by ring)

omit [Fintype E] [DecidableEq E] in
theorem bound_nonneg : 0 ≤ h.weight * (N + 1) / 2 := by
  have := h.weight_nonneg
  positivity

theorem norm_hops_le_of_le {v : ℝ} (hv : h.weight * (N + 1) / 2 ≤ v)
    (x : EuclideanSpace ℂ (sector E N)) : ‖h.hops N x‖ ≤ v * ‖x‖ :=
  (h.norm_hops_le N x).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg x))

omit [Fintype E] [DecidableEq E] in
/-- **Uniformity in the condensate occupation**: on the sector of `N + 1 ≤ C N₀` atoms, hops of
amplitudes `t_k / N₀` have norm at most `Σ_k |t_k| C / 2`. -/
theorem weight_scale_inv_le {C : ℝ} {N₀ : ℕ} (hN : (N + 1 : ℝ) ≤ C * N₀) :
    (h.scale (N₀ : ℝ)⁻¹).weight * (N + 1) / 2 ≤ h.weight * C / 2 := by
  have hN₀ : (0 : ℝ) < N₀ := by
    rcases Nat.eq_zero_or_pos N₀ with rfl | h0
    · have : (0 : ℝ) ≤ N := N.cast_nonneg
      simp only [Nat.cast_zero, mul_zero] at hN
      linarith
    · exact_mod_cast h0
  rw [h.weight_scale, abs_of_pos (inv_pos.mpr hN₀)]
  have h1 : (N₀ : ℝ)⁻¹ * (N + 1) ≤ C := by rwa [inv_mul_le_iff₀ hN₀, mul_comm]
  have := mul_le_mul_of_nonneg_left h1 h.weight_nonneg
  linarith

omit [Fintype κ] in
/-- Every hop shifts the Gauss law. -/
theorem shifts (k : κ) : Shifts (gaussSector Λ d N) (h.amp k • hopSector N (h.p k) (h.q k))
    fun v ↦ inc Λ v (h.p k) - inc Λ v (h.q k) :=
  (shifts_hopSector Λ d N (h.ne k)).smul _

omit [Fintype E] [DecidableEq E] [Fintype κ] in
theorem sum_sq_ofReal (k : κ) :
    ∑ v, (inc Λ v (h.p k) - inc Λ v (h.q k)) ^ 2 = ((2 : ℝ) : ℂ) := by
  rw [h.sum_sq k]
  norm_num

/-- **The scalar resolvent `(2λ)⁻¹`** inverts the penalty on the image of the gauge-invariant
subspace under the hops. -/
theorem resolvent_apply {l : ℝ} (hl : 0 < l) :
    ∀ x ∈ gaugeSector Λ d N,
      (((l * 2 : ℝ) : ℂ)⁻¹ • 1 : Module.End ℂ _) (h.hops N x) ∈ (gaugeSector Λ d N)ᗮ ∧
        penalty (gaussSector Λ d N) (l : ℂ) ((((l * 2 : ℝ) : ℂ)⁻¹ • 1 : Module.End ℂ _)
          (h.hops N x)) = h.hops N x :=
  resolvent_spec (isSymmetric_gaussSector Λ d N) (mul_ne_zero hl.ne' two_ne_zero) (h.shifts d N)
    h.sum_sq_ofReal

end HopFamily

variable {l v : ℝ} (hl : 0 < l) (hv : h.weight * (N + 1) / 2 ≤ v) (hv4 : 4 * v ≤ l)
include hl hv hv4

/-- **The second-order effective Hamiltonian of the bosonic proposal on the sector of `N`
atoms**: for `v ≥ Σ_k |t_k| (N + 1) / 2` with `4 v ≤ λ`, every eigenvalue `e` of
`H = λ Σ_n G_n² + Σ_k t_k a†_{p k} a_{q k}` (sum Gauss law with integer charges) with `2 |e| ≤ λ`
lies within `2 v³ / λ²` of an eigenvalue of `-(2λ)⁻¹ P V² P` on the gauge-invariant subspace.
Source: arXiv:1503.02312, `eq:HG` (lines 1749–1760), `fig:Generation-of-plaquette`
(lines 1815–1834) and `eq:modgauss`. -/
theorem exists_hasEigenvalue_secondOrder_sector {e : ℝ} (he : 2 * |e| ≤ l)
    (hψ : HasEigenvalue (h.hamiltonian d N l) e) :
    ∃ μ : ℝ, HasEigenvalue (h.secondOrder d N l) μ ∧ |e - μ| ≤ 2 * v ^ 3 / l ^ 2 := by
  have h1 := exists_hasEigenvalue_secondOrder (isSymmetric_gaussSector Λ d N) hl one_pos
    (gap_gaussSector Λ d N) two_ne_zero (h.shifts d N) h.sum_sq_ofReal
    ((h.bound_nonneg N).trans hv)
    (h.norm_hops_le_of_le N hv) (by rwa [mul_one]) (h.isSymmetric_hops N) (by rwa [mul_one]) hψ
  rwa [mul_one] at h1

/-- **The converse on the sector**: every eigenvalue `μ` of `-(2λ)⁻¹ P V² P` on the
gauge-invariant subspace lies within `2 v³ / λ²` of an eigenvalue `e` of `H` with `2 |e| ≤ λ`.
Source: arXiv:1503.02312, lines 1749–1760 and 1815–1834. -/
theorem exists_hasEigenvalue_of_hasEigenvalue_secondOrder_sector {μ : ℝ}
    (hμ : HasEigenvalue (h.secondOrder d N l) μ) :
    ∃ e : ℝ, HasEigenvalue (h.hamiltonian d N l) e ∧ 2 * |e| ≤ l ∧
      |e - μ| ≤ 2 * v ^ 3 / l ^ 2 := by
  have h1 := exists_hasEigenvalue_of_hasEigenvalue_secondOrder (isSymmetric_gaussSector Λ d N) hl
    one_pos (gap_gaussSector Λ d N) two_ne_zero (h.shifts d N) h.sum_sq_ofReal
    ((h.bound_nonneg N).trans hv)
    (h.norm_hops_le_of_le N hv) (by rwa [mul_one]) (h.isSymmetric_hops N) hμ
  rwa [mul_one] at h1

/-- **The low-energy spectrum on the sector has the dimension of the gauge-invariant subspace**:
the number of eigenvalues `e` of `H` with `2 |e| ≤ λ`, counted with multiplicity, is that
dimension. Source: arXiv:1503.02312, lines 1749–1760. -/
theorem card_two_mul_abs_eigenvalues_le_sector {n : ℕ}
    (hn : Module.finrank ℂ (EuclideanSpace ℂ (sector E N)) = n) :
    (Finset.univ.filter fun i ↦ 2 * |(h.isSymmetric_hamiltonian d N l).eigenvalues hn i| ≤ l).card
      = Module.finrank ℂ (gaugeSector Λ d N) := by
  have h1 := card_window (isSymmetric_gaussSector Λ d N) hl
    one_pos (gap_gaussSector Λ d N) two_ne_zero (h.shifts d N) h.sum_sq_ofReal
    (h.norm_hops_le_of_le N hv) (by rwa [mul_one]) (h.isSymmetric_hops N) hn
  simp only [mul_one] at h1
  exact h1

omit hv hv4

variable {C : ℝ} {N₀ : ℕ} (hN : (N + 1 : ℝ) ≤ C * N₀) (hl4 : 2 * h.weight * C ≤ l)
include hN hl4

/-- **A bound uniform in the atom number**: with amplitudes `t_k / N₀`, so that `a†_p a_q / N₀` is
of order one near the condensate occupation `N₀`, on the sector of `N + 1 ≤ C N₀` atoms and for
`2 Σ_k |t_k| C ≤ λ`, every eigenvalue `e` of `H` with `2 |e| ≤ λ` lies within `2 v³ / λ²` of an
eigenvalue of the second-order effective Hamiltonian, with `v = Σ_k |t_k| C / 2` independent of
`N₀`. Source: arXiv:1503.02312, lines 1773–1793 (condensates of `N₀` atoms on the links), `eq:HG`
(lines 1749–1760) and `fig:Generation-of-plaquette` (lines 1815–1834). -/
theorem exists_hasEigenvalue_secondOrder_sector_uniform {e : ℝ} (he : 2 * |e| ≤ l)
    (hψ : HasEigenvalue ((h.scale (N₀ : ℝ)⁻¹).hamiltonian d N l) e) :
    ∃ μ : ℝ, HasEigenvalue ((h.scale (N₀ : ℝ)⁻¹).secondOrder d N l) μ ∧
      |e - μ| ≤ 2 * (h.weight * C / 2) ^ 3 / l ^ 2 :=
  exists_hasEigenvalue_secondOrder_sector _ d N hl (h.weight_scale_inv_le N hN) (by linarith) he hψ

/-- **The converse, uniformly in the atom number.** Source: arXiv:1503.02312, lines 1773–1793,
1749–1760 and 1815–1834. -/
theorem exists_hasEigenvalue_of_hasEigenvalue_secondOrder_sector_uniform {μ : ℝ}
    (hμ : HasEigenvalue ((h.scale (N₀ : ℝ)⁻¹).secondOrder d N l) μ) :
    ∃ e : ℝ, HasEigenvalue ((h.scale (N₀ : ℝ)⁻¹).hamiltonian d N l) e ∧ 2 * |e| ≤ l ∧
      |e - μ| ≤ 2 * (h.weight * C / 2) ^ 3 / l ^ 2 :=
  exists_hasEigenvalue_of_hasEigenvalue_secondOrder_sector _ d N hl (h.weight_scale_inv_le N hN)
    (by linarith) hμ

end Effective

end PenaltyPlaquette

end LGT
