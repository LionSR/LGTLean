/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PenaltyPlaquette
import LGTLean.Reduction.FeshbachConverse
import LGTLean.Reduction.GaussPenaltyBound

/-!
# Plaquettes from a Gauss-law penalty: the sector of fixed atom number

The bosonic proposal of `LGT.PenaltyPlaquette` lives on the Fock space of the links, where the
hops `a†_p a_q` are unbounded. The hops conserve the total number of atoms, so the Hamiltonian
`H = λ Σ_n G_n² + Σ_k a†_{p k} a_{q k}` preserves the sector of `N` atoms, which is finite
dimensional. There the hops are bounded, `‖a†_p a_q‖ ≤ (N + 1) / 2` for `p ≠ q` (because
`(a†_p a_q)† (a†_p a_q) = n_q (n_p + 1)` and `n_p + n_q ≤ N`), and the sum Gauss law with integer
charges has the gap `Σ_n ‖G_n x‖² ≥ ‖x‖²` off the gauge-invariant subspace (commuting diagonal
generators with integer eigenvalues). The Feshbach–Schur bounds of `LGT.GaussPenaltyBound` and
`LGT.Feshbach` therefore apply with `g = 1`, `c = 2` and `v = |κ| (N + 1) / 2`: for
`2 |κ| (N + 1) ≤ λ`, the eigenvalues of `H` with `2 |e| ≤ λ` and the eigenvalues of the
second-order term `-(2λ)⁻¹ P V² P` on the gauge-invariant subspace match in both directions up
to `O(v³ / λ²)`, and their number is the dimension of that subspace.

The sector operators are the compressions of the Fock-space operators of `LGT.Boson` and
`LGT.PenaltyPlaquette`, not new definitions: `LGT.Compression.compress s Y` has the matrix
elements `⟨c'| Y |c⟩` for configurations `c, c'` in the finite set `s`, and intertwines the
embedding `ℓ²(s) → ((E → ℕ) →₀ ℂ)` with `Y` when `Y` preserves `s`. The section
`LGT.Compression` states no gauge theory, apart from the gap of integer-valued diagonal
generators, which is stated for `LGT.GaussPenaltyBound.gaugeInvariant`; it belongs next to
`LGT.FinsuppOperator` and moves there, or to QICLean, once the interface is settled against this
application.

**Scope restriction (sector of fixed atom number, uniform couplings):** the bound is proved on
the sector of `N` atoms, with hops of unit amplitude closed under reversal and integer charges
`Δ_n`; the error constant grows with `N`. Hop amplitudes `κ₀ / N₀`, the bound uniform in `N₀`
and the quantum-rotor approximation `a ≈ √N₀ e^{iθ}` near the condensate are in
`LGTLean.Examples.PenaltyPlaquetteRotor`. See `docs/paper-gaps/zcr16_penalty_second_order.tex`.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312, `eq:HG` (lines 1749–1760), the figure
`fig:Generation-of-plaquette` (lines 1815–1834) and `eq:modgauss` (lines 1842–1844); for the
second-order effective Hamiltonian, Bravyi, DiVincenzo and Loss, Ann. Phys. 326 (2011) 2793,
arXiv:1105.0675.

## Main definitions

* `LGT.Compression.embed`, `LGT.Compression.compress` — the embedding of `ℓ²(s)` and the
  compression of an operator on finitely supported functions.
* `LGT.PenaltyPlaquette.sector` — the configurations of `N` atoms.
* `LGT.PenaltyPlaquette.gaussSector`, `LGT.PenaltyPlaquette.hopSector` — the sum Gauss law and
  the hops on the sector.

## Main results

* `LGT.Compression.embed_compress`, `LGT.Compression.compress_mul`,
  `LGT.Compression.inner_compress`, `LGT.Compression.shifts_compress` — the compression is
  multiplicative, respects adjoints and the shift relation.
* `LGT.Compression.norm_sq_le_sum_norm_sq_compress_diagEnd` — the gap `1` of integer-valued
  diagonal generators.
* `LGT.PenaltyPlaquette.hop_mul_hop`, `LGT.PenaltyPlaquette.norm_compress_hop_le` —
  `(a†_q a_p)(a†_p a_q) = n_q (n_p + 1)` and `‖a†_p a_q‖ ≤ (N + 1) / 2` on the sector.
* `LGT.PenaltyPlaquette.exists_hasEigenvalue_secondOrder_sector`,
  `LGT.PenaltyPlaquette.exists_hasEigenvalue_of_hasEigenvalue_secondOrder_sector`,
  `LGT.PenaltyPlaquette.card_two_mul_abs_eigenvalues_le_sector` — the second-order effective
  Hamiltonian on the sector, in both directions and with multiplicities.
-/

namespace LGT

namespace Compression

open scoped InnerProductSpace

variable {X : Type*} [DecidableEq X] (s : Finset X)

/-- The isometric embedding of `ℓ²(s)` into the finitely supported functions on `X`. -/
noncomputable def embed : EuclideanSpace ℂ s →ₗ[ℂ] (X →₀ ℂ) :=
  ∑ c : s, (Finsupp.lsingle (c : X)) ∘ₗ (EuclideanSpace.projₗ c)

/-- The value of the embedding at a configuration. -/
theorem embed_apply (x : EuclideanSpace ℂ s) (m : X) :
    embed s x m = ∑ c : s, if (c : X) = m then x c else 0 := by
  simp [embed, Finsupp.single_apply]

omit [DecidableEq X] in
/-- On `s`, the embedding returns the coordinates. -/
theorem embed_apply_coe (x : EuclideanSpace ℂ s) (c : s) : embed s x c = x c := by
  classical
  rw [embed_apply]
  simp_rw [Subtype.coe_inj]
  simp

omit [DecidableEq X] in
/-- Off `s`, the embedding vanishes. -/
theorem embed_apply_of_notMem (x : EuclideanSpace ℂ s) {m : X} (hm : m ∉ s) : embed s x m = 0 := by
  classical
  rw [embed_apply]
  refine Finset.sum_eq_zero fun c _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ c.property) hm

omit [DecidableEq X] in
/-- The embedding is injective. -/
theorem embed_injective : Function.Injective (embed s) := by
  classical
  intro x y h
  ext c
  rw [← embed_apply_coe, ← embed_apply_coe, h]

/-- The embedding maps basis vectors to basis vectors. -/
theorem embed_single (c : s) (a : ℂ) :
    embed s (EuclideanSpace.single c a) = Finsupp.single (c : X) a := by
  simp [embed, PiLp.single_apply, apply_ite (Finsupp.single _)]

/-- `Y` maps the functions supported on `s` to functions supported on `s`. -/
def Preserves (Y : Module.End ℂ (X →₀ ℂ)) : Prop :=
  ∀ c ∈ s, ∀ m ∉ s, Y (Finsupp.single c 1) m = 0

/-- **The compression of an operator on `X →₀ ℂ` to `ℓ²(s)`**: the operator with the matrix
elements `⟨c'| Y |c⟩ = (Y |c⟩)(c')` for `c, c' ∈ s`. -/
noncomputable def compress (Y : Module.End ℂ (X →₀ ℂ)) : Module.End ℂ (EuclideanSpace ℂ s) :=
  Matrix.toEuclideanLin (Matrix.of fun c' c : s ↦ Y (Finsupp.single (c : X) 1) c')

variable {s}

/-- The coordinates of a compressed operator applied to a vector. -/
theorem compress_apply (Y : Module.End ℂ (X →₀ ℂ)) (x : EuclideanSpace ℂ s) (c' : s) :
    compress s Y x c' = ∑ c : s, Y (Finsupp.single (c : X) 1) c' * x c := by
  simp [compress, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

omit [DecidableEq X] in
/-- An operator applied to an embedded vector, expanded in the basis. -/
theorem apply_embed (Y : Module.End ℂ (X →₀ ℂ)) (x : EuclideanSpace ℂ s) :
    Y (embed s x) = ∑ c : s, x c • Y (Finsupp.single (c : X) 1) := by
  simp only [embed, LinearMap.sum_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← map_smul, Finsupp.smul_single_one]
  rfl

/-- **The compression intertwines the embedding** for an operator preserving `s`. -/
theorem embed_compress {Y : Module.End ℂ (X →₀ ℂ)} (hY : Preserves s Y)
    (x : EuclideanSpace ℂ s) : embed s (compress s Y x) = Y (embed s x) := by
  ext m
  rw [apply_embed, Finsupp.finsetSum_apply]
  by_cases hm : m ∈ s
  · rw [show m = ((⟨m, hm⟩ : s) : X) from rfl, embed_apply_coe, compress_apply]
    simp [mul_comm]
  · rw [embed_apply_of_notMem s _ hm]
    refine (Finset.sum_eq_zero fun c _ ↦ ?_).symm
    rw [Finsupp.smul_apply, hY c c.property m hm, smul_zero]

omit [DecidableEq X] in
/-- The product of two operators preserving `s` preserves `s`. -/
theorem Preserves.mul {Y Z : Module.End ℂ (X →₀ ℂ)} (hY : Preserves s Y) (hZ : Preserves s Z) :
    Preserves s (Y * Z) := by
  classical
  intro c hc m hm
  rw [Module.End.mul_apply, ← embed_single s ⟨c, hc⟩, ← embed_compress hZ,
    ← embed_compress hY, embed_apply_of_notMem s _ hm]

/-- The compression is multiplicative on operators preserving `s`. -/
theorem compress_mul {Y Z : Module.End ℂ (X →₀ ℂ)} (hY : Preserves s Y) (hZ : Preserves s Z) :
    compress s (Y * Z) = compress s Y * compress s Z := by
  ext1 x
  apply embed_injective s
  rw [embed_compress (hY.mul hZ), Module.End.mul_apply, Module.End.mul_apply,
    embed_compress hY, embed_compress hZ]

/-- **Adjoint compressions**: if `⟨c'| Z |c⟩ = conj ⟨c| Y |c'⟩` on `s`, then the compressions
of `Y` and `Z` are adjoint. -/
theorem inner_compress {Y Z : Module.End ℂ (X →₀ ℂ)}
    (h : ∀ c c' : s, Z (Finsupp.single (c : X) 1) c' =
      starRingEnd ℂ (Y (Finsupp.single (c' : X) 1) c))
    (x y : EuclideanSpace ℂ s) : ⟪compress s Y x, y⟫_ℂ = ⟪x, compress s Z y⟫_ℂ := by
  simp only [PiLp.inner_apply, compress_apply, h, RCLike.inner_apply, map_sum, map_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun c' _ ↦ ?_
  ring

/-- The compression of a diagonal operator is diagonal. -/
theorem compress_diagEnd_apply (f : X → ℂ) (x : EuclideanSpace ℂ s) (c : s) :
    compress s (diagEnd f) x c = f c * x c := by
  rw [compress_apply]
  simp only [diagEnd_single, mul_one, Finsupp.single_apply, Subtype.coe_inj, ite_mul, zero_mul]
  simp

/-- **A bound on a diagonal operator compressed to `s`**: if `‖f c‖ ≤ η` on `s`, the compression
of the diagonal operator of `f` has norm at most `η`. -/
theorem norm_compress_diagEnd_le {f : X → ℂ} {η : ℝ} (hη : 0 ≤ η) (hf : ∀ c ∈ s, ‖f c‖ ≤ η)
    (x : EuclideanSpace ℂ s) : ‖compress s (diagEnd f) x‖ ≤ η * ‖x‖ := by
  have h2 : ‖compress s (diagEnd f) x‖ ^ 2 ≤ (η * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    rw [compress_diagEnd_apply, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hf c c.2) 2) (sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2

omit [DecidableEq X] in
/-- A diagonal operator preserves every set of configurations. -/
theorem preserves_diagEnd (f : X → ℂ) : Preserves s (diagEnd f) := by
  classical
  intro c hc m hm
  rw [diagEnd_single, Finsupp.single_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hc) hm

/-- The compression of a diagonal operator with real entries on `s` is symmetric. -/
theorem isSymmetric_compress_diagEnd {f : X → ℂ} (hf : ∀ c ∈ s, starRingEnd ℂ (f c) = f c) :
    (compress s (diagEnd f)).IsSymmetric := by
  intro x y
  refine inner_compress (fun c c' ↦ ?_) x y
  simp only [diagEnd_single, mul_one, Finsupp.single_apply, Subtype.coe_inj]
  by_cases h : c = c'
  · subst h
    simp [hf c c.property]
  · simp [h, Ne.symm h]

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

/-- **Compression preserves the shift relation** of a term of the perturbation with the Gauss
generators, when both preserve `s`. -/
theorem shifts_compress {ι : Type*} {G : ι → Module.End ℂ (X →₀ ℂ)}
    {Y : Module.End ℂ (X →₀ ℂ)} {δ : ι → ℂ} (hG : ∀ n, Preserves s (G n)) (hY : Preserves s Y)
    (h : GaussPenalty.Shifts G Y δ) :
    GaussPenalty.Shifts (fun n ↦ compress s (G n)) (compress s Y) δ := by
  intro n
  ext1 x
  apply embed_injective s
  have := LinearMap.congr_fun (h n) (embed s x)
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    Module.End.one_apply] at this ⊢
  rw [embed_compress (hG n), embed_compress hY, this, embed_compress hY, map_add (embed s),
    map_smul (embed s), embed_compress (hG n)]

end Compression

namespace PenaltyPlaquette

open Boson GaussPenalty GaussPenaltyBound Compression Module.End

open scoped InnerProductSpace

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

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
  rw [Module.End.mul_apply, an_single, cr_single, Finsupp.single_apply]
  refine ite_eq_right_iff.mpr fun h ↦ ?_
  by_cases hq : c q = 0
  · rw [hq, Boson.sq_zero, zero_mul, mul_zero]
  · exact absurd (mem_sector.mpr (h ▸ (sum_sub_e_add_e hq p).trans (mem_sector.mp hc))) hm

/-- `√k` is real. -/
theorem conj_sq (k : ℕ) : starRingEnd ℂ (Boson.sq k) = Boson.sq k :=
  Complex.conj_ofReal _

omit [Fintype E] in
/-- **The adjoint of the hop `a†_p a_q` is `a†_q a_p`**, in matrix elements:
`⟨c'| a†_q a_p |c⟩ = conj ⟨c| a†_p a_q |c'⟩`. -/
theorem hop_apply_single_eq_conj (p q : E) (c c' : E → ℕ) :
    (cr q * an p) (Finsupp.single c 1) c' =
      starRingEnd ℂ ((cr p * an q) (Finsupp.single c' 1) c) := by
  classical
  simp only [Module.End.mul_apply, an_single, cr_single, Finsupp.single_apply, mul_one]
  by_cases hcp : c p = 0
  · rw [hcp, Boson.sq_zero, mul_zero, ite_self, eq_comm, map_eq_zero, ite_eq_right_iff]
    intro h
    exfalso
    have := congrFun h p
    rw [Pi.add_apply, e_self, hcp] at this
    omega
  by_cases hc'q : c' q = 0
  · rw [hc'q, Boson.sq_zero, mul_zero, ite_self, map_zero, ite_eq_right_iff]
    intro h
    exfalso
    have := congrFun h q
    rw [Pi.add_apply, e_self, hc'q] at this
    omega
  have hiff : c - Boson.e p + Boson.e q = c' ↔ c' - Boson.e q + Boson.e p = c := by
    constructor
    · rintro rfl
      rw [add_e_sub_e, sub_e_add_e hcp]
    · rintro rfl
      rw [add_e_sub_e, sub_e_add_e hc'q]
  by_cases h : c - Boson.e p + Boson.e q = c'
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h), map_mul, conj_sq, conj_sq]
    have h1 : (c - Boson.e p) p + 1 = c p := by
      rw [Pi.sub_apply, e_self]
      omega
    subst h
    rw [add_e_sub_e, h1, Pi.add_apply, e_self]
    ring
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h), map_zero]

omit [Fintype E] in
/-- `(a†_q a_p)(a†_p a_q) = n_q (n_p + 1)` for `p ≠ q`. -/
theorem hop_mul_hop {p q : E} (hpq : p ≠ q) :
    cr q * an p * (cr p * an q) = diagEnd fun n ↦ (n q : ℂ) * (n p + 1) :=
  Finsupp.lhom_ext fun n z ↦ by
    simp only [Module.End.mul_apply, an_single, cr_single, diagEnd_single]
    by_cases hn : n q = 0
    · simp [hn]
    rw [add_e_sub_e, sub_e_add_e hn, Pi.add_apply, e_self, sub_e_apply_of_ne hpq,
      Pi.sub_apply, e_self, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn),
      show Boson.sq (n q) * (Boson.sq (n p + 1) * (Boson.sq (n p + 1) * (Boson.sq (n q) * z))) =
        Boson.sq (n q) * Boson.sq (n q) * (Boson.sq (n p + 1) * Boson.sq (n p + 1)) * z by ring,
      sq_mul_sq, sq_mul_sq]
    congr 1
    push_cast
    ring

/-- `n_q (n_p + 1) ≤ ((N + 1) / 2)²` for `N` atoms and `p ≠ q`. -/
theorem mul_le_sq {N : ℕ} {n : E → ℕ} (hn : n ∈ sector E N) {p q : E} (hpq : p ≠ q) :
    (n q : ℝ) * (n p + 1) ≤ ((N + 1) / 2) ^ 2 := by
  have h : n p + n q ≤ N := by
    rw [← mem_sector.mp hn, ← Finset.sum_pair hpq]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have h' : (n p : ℝ) + n q ≤ N := by exact_mod_cast h
  nlinarith [sq_nonneg ((n q : ℝ) - n p - 1)]

/-- **A hop on the sector of `N` atoms has norm at most `(N + 1) / 2`.** -/
theorem norm_compress_hop_le (N : ℕ) {p q : E} (hpq : p ≠ q)
    (x : EuclideanSpace ℂ (sector E N)) :
    ‖compress (sector E N) (cr p * an q) x‖ ≤ (N + 1) / 2 * ‖x‖ := by
  have hadj := inner_compress (s := sector E N) (Y := cr p * an q) (Z := cr q * an p)
    (fun c c' ↦ hop_apply_single_eq_conj p q c c')
  have hsq : ‖compress (sector E N) (cr p * an q) x‖ ^ 2 =
      ∑ c : sector E N, ((c : E → ℕ) q * ((c : E → ℕ) p + 1) : ℝ) * ‖x c‖ ^ 2 := by
    rw [@norm_sq_eq_re_inner ℂ, hadj, ← Module.End.mul_apply,
      ← compress_mul (preserves_hop N q p) (preserves_hop N p q), hop_mul_hop hpq,
      PiLp.inner_apply, map_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [compress_diagEnd_apply, RCLike.inner_apply, mul_assoc, RCLike.mul_conj, ← RCLike.ofReal_pow,
      mul_comm, RCLike.re_ofReal_mul]
    simp only [RCLike.re_to_complex, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im]
    ring
  have hle : ‖compress (sector E N) (cr p * an q) x‖ ^ 2 ≤ ((N + 1) / 2 * ‖x‖) ^ 2 := by
    rw [hsq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun c _ ↦
      mul_le_mul_of_nonneg_right (mul_le_sq c.property hpq) (sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hle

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

/-- The hop `a†_p a_q` on the sector of `N` atoms: the compression of the hop on the Fock
space. Source: arXiv:1503.02312, `fig:Generation-of-plaquette`. -/
noncomputable def hopSector (N : ℕ) (p q : E) : Module.End ℂ (EuclideanSpace ℂ (sector E N)) :=
  compress (sector E N) (cr p * an q)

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

omit [Fintype V] in
/-- **A hop on the sector shifts the Gauss law by `inc p - inc q`.** -/
theorem shifts_hopSector (d : V → ℤ) (N : ℕ) {p q : E} (hpq : p ≠ q) :
    Shifts (gaussSector Λ d N) (hopSector N p q) fun v ↦ inc Λ v p - inc Λ v q :=
  shifts_compress (fun _ ↦ preserves_diagEnd _) (preserves_hop N p q) (shifts_hop Λ _ hpq)

omit [Fintype V] [DecidableEq V] in
/-- `hopSector` unfolds to the compression of the hop. -/
theorem hopSector_apply (N : ℕ) (p q : E) (x : EuclideanSpace ℂ (sector E N)) :
    hopSector N p q x = compress (sector E N) (cr p * an q) x :=
  rfl

omit [Fintype V] [DecidableEq V] in
/-- **The sum of the hops is symmetric** when the family of hops is closed under reversal. -/
theorem isSymmetric_sum_hopSector {κ : Type*} [Fintype κ] (N : ℕ) {p q : κ → E} (σ : κ ≃ κ)
    (hσ : ∀ k, p (σ k) = q k ∧ q (σ k) = p k) :
    (∑ k, hopSector N (p k) (q k)).IsSymmetric := by
  intro x y
  simp only [LinearMap.sum_apply, sum_inner, inner_sum]
  rw [← Equiv.sum_comp σ (fun k ↦ ⟪x, hopSector N (p k) (q k) y⟫_ℂ)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hopSector_apply, hopSector_apply, (hσ k).1, (hσ k).2]
  exact inner_compress (fun c c' ↦ hop_apply_single_eq_conj (p k) (q k) c c') x y

omit [Fintype V] [DecidableEq V] in
/-- **The sum of the hops on the sector of `N` atoms has norm at most `|κ| (N + 1) / 2`.** -/
theorem norm_sum_hopSector_le {κ : Type*} [Fintype κ] (N : ℕ) {p q : κ → E}
    (hpq : ∀ k, p k ≠ q k) (x : EuclideanSpace ℂ (sector E N)) :
    ‖(∑ k, hopSector N (p k) (q k)) x‖ ≤ Fintype.card κ * (N + 1) / 2 * ‖x‖ := by
  rw [LinearMap.sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦
    (hopSector_apply N _ _ x).symm ▸ norm_compress_hop_le N (hpq k) x).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring_nf
  rfl

variable {Λ}

/-- The hypotheses of `LGT.GaussPenaltyBound.exists_hasEigenvalue_secondOrder` on the sector. -/
private theorem sector_spec {κ : Type*} (d : V → ℤ) (N : ℕ) {p q : κ → E}
    {a b c : κ → V} (hpq : ∀ k, p k ≠ q k) (hac : ∀ k, a k ≠ c k)
    (hp : ∀ k v, inc Λ v (p k) = (if v = a k then 1 else 0) + (if v = b k then 1 else 0))
    (hq : ∀ k v, inc Λ v (q k) = (if v = b k then 1 else 0) + (if v = c k then 1 else 0)) :
    (∀ k, Shifts (gaussSector Λ d N) (hopSector N (p k) (q k))
      fun v ↦ inc Λ v (p k) - inc Λ v (q k)) ∧
    ∀ k, ∑ v, (inc Λ v (p k) - inc Λ v (q k)) ^ 2 = ((2 : ℝ) : ℂ) :=
  ⟨fun k ↦ shifts_hopSector Λ d N (hpq k), fun k ↦ by
    rw [sum_sq_shift Λ (hac k) (hp k) (hq k)]
    norm_num⟩

/-- **The second-order effective Hamiltonian of the bosonic proposal on the sector of `N`
atoms.** For hops `a†_{p k} a_{q k}` between links meeting `a k, b k` and `b k, c k`
(`a k ≠ c k`), closed under reversal, the penalty `λ Σ_n G_n²` of the sum Gauss law with
integer charges, and `2 |κ| (N + 1) ≤ λ`, every eigenvalue `e` of `H = H_G + V` with
`2 |e| ≤ λ` lies within `8 v³ / λ²` of an eigenvalue of `-(2λ)⁻¹ P V² P` on the
gauge-invariant subspace, with `v = |κ| (N + 1) / 2`. Source: arXiv:1503.02312, `eq:HG`
(lines 1749–1760), `fig:Generation-of-plaquette` (lines 1815–1834) and `eq:modgauss`;
Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
theorem exists_hasEigenvalue_secondOrder_sector {κ : Type*} [Fintype κ] (d : V → ℤ) (N : ℕ)
    {p q : κ → E} {a b c : κ → V} (hpq : ∀ k, p k ≠ q k) (hac : ∀ k, a k ≠ c k)
    (hp : ∀ k v, inc Λ v (p k) = (if v = a k then 1 else 0) + (if v = b k then 1 else 0))
    (hq : ∀ k v, inc Λ v (q k) = (if v = b k then 1 else 0) + (if v = c k then 1 else 0))
    (σ : κ ≃ κ) (hσ : ∀ k, p (σ k) = q k ∧ q (σ k) = p k) {l : ℝ} (hl : 0 < l)
    (hl4 : 2 * Fintype.card κ * (N + 1) ≤ l) {e : ℝ} (he : 2 * |e| ≤ l)
    {ψ : EuclideanSpace ℂ (sector E N)} (hψ0 : ψ ≠ 0)
    (hψ : (penalty (gaussSector Λ d N) (l : ℂ) + ∑ k, hopSector N (p k) (q k)) ψ =
      (e : ℂ) • ψ) :
    ∃ μ : ℝ, HasEigenvalue (Feshbach.effectiveOn (gaugeInvariant (gaussSector Λ d N))
        (∑ k, hopSector N (p k) (q k)) (((l * 2 : ℝ) : ℂ)⁻¹ • 1)) μ ∧
      |e - μ| ≤ 8 * (Fintype.card κ * (N + 1) / 2) ^ 3 / l ^ 2 := by
  obtain ⟨hV, hc⟩ := sector_spec d N hpq hac hp hq
  have h := exists_hasEigenvalue_secondOrder (isSymmetric_gaussSector Λ d N) hl one_pos
    (gap_gaussSector Λ d N) two_ne_zero hV hc (isSymmetric_sum_hopSector N σ hσ)
    (by positivity) (norm_sum_hopSector_le N hpq) (by rw [mul_one]; linarith)
    (by rwa [mul_one]) hψ0 hψ
  rwa [mul_one] at h

/-- **The converse on the sector**: under the hypotheses of
`LGT.PenaltyPlaquette.exists_hasEigenvalue_secondOrder_sector`, every eigenvalue `μ` of
`-(2λ)⁻¹ P V² P` on the gauge-invariant subspace lies within `2 v³ / λ²` of an eigenvalue `e`
of `H_G + V` with `2 |e| ≤ λ`, with `v = |κ| (N + 1) / 2`. Source: arXiv:1503.02312,
lines 1749–1760 and 1815–1834; Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
theorem exists_hasEigenvalue_of_hasEigenvalue_secondOrder_sector {κ : Type*} [Fintype κ]
    (d : V → ℤ) (N : ℕ) {p q : κ → E} {a b c : κ → V} (hpq : ∀ k, p k ≠ q k)
    (hac : ∀ k, a k ≠ c k)
    (hp : ∀ k v, inc Λ v (p k) = (if v = a k then 1 else 0) + (if v = b k then 1 else 0))
    (hq : ∀ k v, inc Λ v (q k) = (if v = b k then 1 else 0) + (if v = c k then 1 else 0))
    (σ : κ ≃ κ) (hσ : ∀ k, p (σ k) = q k ∧ q (σ k) = p k) {l : ℝ} (hl : 0 < l)
    (hl4 : 2 * Fintype.card κ * (N + 1) ≤ l) {μ : ℝ}
    (hμ : HasEigenvalue (Feshbach.effectiveOn (gaugeInvariant (gaussSector Λ d N))
        (∑ k, hopSector N (p k) (q k)) (((l * 2 : ℝ) : ℂ)⁻¹ • 1)) μ) :
    ∃ e : ℝ, HasEigenvalue (penalty (gaussSector Λ d N) (l : ℂ) + ∑ k, hopSector N (p k) (q k))
        e ∧ 2 * |e| ≤ l ∧ |e - μ| ≤ 2 * (Fintype.card κ * (N + 1) / 2) ^ 3 / l ^ 2 := by
  obtain ⟨hV, hc⟩ := sector_spec d N hpq hac hp hq
  have hG := isSymmetric_gaussSector Λ d N
  have hK : ∀ x ∈ gaugeInvariant (gaussSector Λ d N), penalty (gaussSector Λ d N) (l : ℂ) x = 0 :=
    fun x hx ↦ penalty_apply_of_isGaugeInvariant _ (mem_gaugeInvariant.mp hx)
  have h := Feshbach.exists_hasEigenvalue_of_hasEigenvalue_effectiveOn
    (isSymmetric_penalty hG l) hK (mul_pos hl one_pos)
    (gap_penalty hG hl.le (gap_gaussSector Λ d N)) (isSymmetric_sum_hopSector N σ hσ)
    (by positivity) (norm_sum_hopSector_le N hpq) (by rw [mul_one]; linarith)
    (resolvent_spec hG (mul_ne_zero hl.ne' two_ne_zero) hV hc) hμ
  simp only [mul_one] at h
  exact h

/-- **The low-energy spectrum on the sector has the dimension of the gauge-invariant subspace**:
under the hypotheses of `LGT.PenaltyPlaquette.exists_hasEigenvalue_secondOrder_sector`, the
number of eigenvalues `e` of `H_G + V` with `2 |e| ≤ λ`, counted with multiplicity, is the
dimension of the gauge-invariant subspace of the sector. Source: arXiv:1503.02312, lines
1749–1760; Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
theorem card_two_mul_abs_eigenvalues_le_sector {κ : Type*} [Fintype κ] (d : V → ℤ) (N : ℕ)
    {p q : κ → E} {a b c : κ → V} (hpq : ∀ k, p k ≠ q k) (hac : ∀ k, a k ≠ c k)
    (hp : ∀ k v, inc Λ v (p k) = (if v = a k then 1 else 0) + (if v = b k then 1 else 0))
    (hq : ∀ k v, inc Λ v (q k) = (if v = b k then 1 else 0) + (if v = c k then 1 else 0))
    (σ : κ ≃ κ) (hσ : ∀ k, p (σ k) = q k ∧ q (σ k) = p k) {l : ℝ} (hl : 0 < l)
    (hl4 : 2 * Fintype.card κ * (N + 1) ≤ l) {n : ℕ}
    (hn : Module.finrank ℂ (EuclideanSpace ℂ (sector E N)) = n) :
    (Finset.univ.filter fun i ↦ 2 * |((isSymmetric_penalty (isSymmetric_gaussSector Λ d N) l).add
        (isSymmetric_sum_hopSector N σ hσ)).eigenvalues hn i| ≤ l).card =
      Module.finrank ℂ (gaugeInvariant (gaussSector Λ d N)) := by
  obtain ⟨hV, hc⟩ := sector_spec d N hpq hac hp hq
  have hG := isSymmetric_gaussSector Λ d N
  have hK : ∀ x ∈ gaugeInvariant (gaussSector Λ d N), penalty (gaussSector Λ d N) (l : ℂ) x = 0 :=
    fun x hx ↦ penalty_apply_of_isGaugeInvariant _ (mem_gaugeInvariant.mp hx)
  have h := Feshbach.card_two_mul_abs_eigenvalues_le (isSymmetric_penalty hG l) hK
    (mul_pos hl one_pos) (gap_penalty hG hl.le (gap_gaussSector Λ d N))
    (isSymmetric_sum_hopSector N σ hσ) (by positivity) (norm_sum_hopSector_le N hpq)
    (by rw [mul_one]; linarith) (resolvent_spec hG (mul_ne_zero hl.ne' two_ne_zero) hV hc) hn
  simp only [mul_one] at h
  exact h

end PenaltyPlaquette

end LGT
