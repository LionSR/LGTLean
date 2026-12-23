/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PenaltyPlaquetteRotorWindow
import LGTLean.Reduction.GaussPenaltyPlaquettes

/-!
# Links that carry spins, and matter, with the sum Gauss law

Every link `e` of a finite lattice carries a spin `l_e = N_e/2`, integer or half-integer and
possibly different from link to link. In the basis `|n_e⟩`, `0 ≤ n_e ≤ N_e`, of the values
`n_e - N_e/2` of `L_z`, the ladder operators are
`L₊ |n⟩ = √((N - n)(n + 1)) |n + 1⟩` and `L₋ |n⟩ = √(n (N + 1 - n)) |n - 1⟩`. The matter is any
system with a finite basis `K`, whose states have definite charges `Q_k : V → ℤ`: fermions in the
occupation basis, spins, or nothing (`K = Unit`). The operators act on `ℓ²` of the configurations
`(n, k)`, as compressions of weighted shifts (`LGT.Compression`).

This file proves the relations that the second-order theory of `LGT.PenaltyLinks` uses: the ladder
operators of different links commute with each other and with the matter, `L₊e` raises the sum
Gauss law at both ends of `e` by one, `L₊` and `L₋` are adjoint, `[L₊, L₋] = 2 L_z`,
`{L₊, L₋} = 2 (l(l+1) - L_z²)`, `‖L_±‖ ≤ l + ½`, and the Gauss law, whose values are integers, has
gap one. The exchange interaction is `L_x L_x' + L_y L_y' = ½ (L₊ L₋' + L₋ L₊')`.

Source: Zohar, Cirac and Reznik, arXiv:1204.6574, lines 55–75 and 160–180, and arXiv:1208.4299,
lines 85–125, where the spins of the links are integers and the matter is fermions with two
components at each vertex.

## Main definitions

* `LGT.PenaltySpin.Space` — the states of the links and of the matter.
* `LGT.PenaltySpin.Lp`, `LGT.PenaltySpin.Lm`, `LGT.PenaltySpin.Lz`, `LGT.PenaltySpin.Lx`,
  `LGT.PenaltySpin.Ly` — the spins on the links; `LGT.PenaltySpin.matter` — operators of the
  matter.
* `LGT.PenaltySpin.gaussSpin` — the sum Gauss law `G_v = Σ_{e ∋ v} L_z,e - q_v`.

## Main results

* `LGT.PenaltySpin.commutator_Lp_Lm`, `LGT.PenaltySpin.anticommutator_Lp_Lm`.
* `LGT.PenaltySpin.isLadder`, `LGT.PenaltySpin.shifts_Lp`, `LGT.PenaltySpin.shifts_Lm`,
  `LGT.PenaltySpin.shifts_matter`, `LGT.PenaltySpin.inner_Lp`, `LGT.PenaltySpin.inner_matter`,
  `LGT.PenaltySpin.norm_Lp_le`, `LGT.PenaltySpin.norm_Lm_le`, `LGT.PenaltySpin.norm_matter_le`,
  `LGT.PenaltySpin.gap_gaussSpin`.
* `LGT.PenaltySpin.Lx_mul_Lx_add_Ly_mul_Ly` — the exchange interaction.
-/

namespace LGT

namespace PenaltySpin

open GaussPenalty GaussPenaltyBound Compression PenaltyLinks

open scoped InnerProductSpace

variable {V E : Type*} [Fintype E] [DecidableEq E] (N : E → ℕ) {K : Type*}

/-! ### Ladder operators on configurations -/

/-- The raising operator `|n, k⟩ ↦ √((N_e - n_e)(n_e + 1)) |n + 1_e, k⟩`. -/
noncomputable def up (e : E) : Module.End ℂ ((E → ℕ) × K →₀ ℂ) :=
  shiftEnd ℂ (fun c ↦ (Function.update c.1 e (c.1 e + 1), c.2)) *
    diagEnd fun c ↦ Boson.sq ((N e - c.1 e) * (c.1 e + 1))

/-- The lowering operator `|n, k⟩ ↦ √(n_e (N_e + 1 - n_e)) |n - 1_e, k⟩`. -/
noncomputable def down (e : E) : Module.End ℂ ((E → ℕ) × K →₀ ℂ) :=
  shiftEnd ℂ (fun c ↦ (Function.update c.1 e (c.1 e - 1), c.2)) *
    diagEnd fun c ↦ Boson.sq (c.1 e * (N e + 1 - c.1 e))

/-- An operator of the matter, `|n, k⟩ ↦ Σ_k' T_{k'k} |n, k'⟩`. -/
noncomputable def onMatter [Fintype K] (T : Matrix K K ℂ) : Module.End ℂ ((E → ℕ) × K →₀ ℂ) :=
  Finsupp.lsum ℂ fun c ↦ ∑ k, T k c.2 • Finsupp.lsingle (c.1, k)

omit [Fintype E] in
theorem up_single (e : E) (c : (E → ℕ) × K) (z : ℂ) :
    up N e (Finsupp.single c z) =
      Finsupp.single (Function.update c.1 e (c.1 e + 1), c.2)
        (Boson.sq ((N e - c.1 e) * (c.1 e + 1)) * z) := by
  rw [up, Module.End.mul_apply, diagEnd_single, shiftEnd_single]

omit [Fintype E] in
theorem down_single (e : E) (c : (E → ℕ) × K) (z : ℂ) :
    down N e (Finsupp.single c z) =
      Finsupp.single (Function.update c.1 e (c.1 e - 1), c.2)
        (Boson.sq (c.1 e * (N e + 1 - c.1 e)) * z) := by
  rw [down, Module.End.mul_apply, diagEnd_single, shiftEnd_single]

omit [Fintype E] [DecidableEq E] in
theorem onMatter_single [Fintype K] (T : Matrix K K ℂ) (c : (E → ℕ) × K) (z : ℂ) :
    onMatter T (Finsupp.single c z) = ∑ k, Finsupp.single (c.1, k) (T k c.2 * z) := by
  simp [onMatter, Finsupp.smul_single]

omit [Fintype E] in
theorem isLadder_up_down : IsLadder (up (K := K) N) (down N) where
  up_up {e f} h := Finsupp.lhom_ext fun n z ↦ by
    simp only [Module.End.mul_apply, up_single, Function.update_of_ne h,
      Function.update_of_ne h.symm]
    rw [Function.update_comm h]
    ring_nf
  up_down {e f} h := Finsupp.lhom_ext fun n z ↦ by
    simp only [Module.End.mul_apply, up_single, down_single, Function.update_of_ne h,
      Function.update_of_ne h.symm]
    rw [Function.update_comm h]
    ring_nf
  down_down {e f} h := Finsupp.lhom_ext fun n z ↦ by
    simp only [Module.End.mul_apply, down_single, Function.update_of_ne h,
      Function.update_of_ne h.symm]
    rw [Function.update_comm h]
    ring_nf

/-! ### The states of the links and of the matter -/

/-- The configurations of the links: `n_e ∈ {0, …, N_e}`. -/
def box : Finset (E → ℕ) :=
  Fintype.piFinset fun e ↦ Finset.range (N e + 1)

theorem mem_box {n : E → ℕ} : n ∈ box N ↔ ∀ e, n e ≤ N e := by
  simp [box]

variable (K) [Fintype K] [DecidableEq K]

/-- The configurations of the links and of the matter. -/
abbrev configs : Finset ((E → ℕ) × K) :=
  box N ×ˢ Finset.univ

/-- The states of the links and of the matter. -/
abbrev Space : Type _ :=
  EuclideanSpace ℂ (configs N K)

variable {K}

omit [DecidableEq K] in
theorem mem_configs {c : (E → ℕ) × K} : c ∈ configs N K ↔ ∀ e, c.1 e ≤ N e := by
  rw [Finset.mem_product, mem_box]
  exact and_iff_left (Finset.mem_univ _)

omit [DecidableEq K] in
theorem preserves_up (e : E) : Preserves (configs N K) (up N e) := by
  classical
  intro c hc m hm
  rw [up_single, Finsupp.single_apply]
  split_ifs with h
  · subst h
    have he : c.1 e = N e := by
      by_contra hne
      refine hm ((mem_configs N).mpr fun f ↦ ?_)
      dsimp only
      by_cases hf : f = e
      · subst hf
        rw [Function.update_self]
        have := (mem_configs N).mp hc f
        omega
      · rw [Function.update_of_ne hf]
        exact (mem_configs N).mp hc f
    rw [he, Nat.sub_self, Nat.zero_mul, Boson.sq_zero, zero_mul]
  · rfl

omit [DecidableEq K] in
theorem preserves_down (e : E) : Preserves (configs N K) (down N e) := by
  classical
  intro c hc m hm
  rw [down_single, Finsupp.single_apply]
  refine ite_eq_right fun h ↦ hm ?_
  subst h
  refine (mem_configs N).mpr fun f ↦ ?_
  dsimp only
  by_cases hf : f = e
  · subst hf
    rw [Function.update_self]
    exact (Nat.sub_le _ _).trans ((mem_configs N).mp hc f)
  · rw [Function.update_of_ne hf]
    exact (mem_configs N).mp hc f

omit [DecidableEq K] in
theorem preserves_onMatter (T : Matrix K K ℂ) : Preserves (configs N K) (onMatter T) := by
  classical
  intro c hc m hm
  rw [onMatter_single, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [Finsupp.single_apply]
  refine ite_eq_right fun h ↦ hm ?_
  subst h
  exact (mem_configs N).mpr fun e ↦ (mem_configs N).mp hc e

/-- **The raising operator `L₊` of the link `e`**, `L₊ |n⟩ = √((N - n)(n + 1)) |n + 1⟩`, which is
`√(l(l+1) - m(m+1)) |m + 1⟩` for `l = N/2` and `m = n - N/2`. -/
noncomputable def Lp (e : E) : Module.End ℂ (Space N K) :=
  compress (configs N K) (up N e)

/-- The lowering operator `L₋` of the link `e`. -/
noncomputable def Lm (e : E) : Module.End ℂ (Space N K) :=
  compress (configs N K) (down N e)

/-- The operator `L_z` of the link `e`, with the values `n_e - N_e/2`. -/
noncomputable def Lz (e : E) : Module.End ℂ (Space N K) :=
  compress (configs N K) (diagEnd fun c ↦ (c.1 e : ℂ) - N e / 2)

/-- The operator `L_x = ½ (L₊ + L₋)`. -/
noncomputable def Lx (e : E) : Module.End ℂ (Space N K) :=
  (1 / 2 : ℂ) • (Lp N e + Lm N e)

/-- The operator `L_y = -(i/2) (L₊ - L₋)`. -/
noncomputable def Ly (e : E) : Module.End ℂ (Space N K) :=
  (-(Complex.I / 2)) • (Lp N e - Lm N e)

/-- An operator of the matter, with the matrix `T` in the basis of the matter. -/
noncomputable def matter (T : Matrix K K ℂ) : Module.End ℂ (Space N K) :=
  compress (configs N K) (onMatter T)

omit [Fintype E] [DecidableEq E] [Fintype K] [DecidableEq K] in
/-- Compressions of commuting operators that preserve the set commute. -/
theorem commute_compress {X : Type*} [DecidableEq X] {s : Finset X}
    {Y Z : Module.End ℂ (X →₀ ℂ)} (hY : Preserves s Y) (hZ : Preserves s Z) (h : Commute Y Z) :
    Commute (compress s Y) (compress s Z) := by
  rw [Commute, SemiconjBy, ← compress_mul hY hZ, h.eq, compress_mul hZ hY]

/-- The ladder operators of different links commute. -/
theorem isLadder : IsLadder (Lp (K := K) N) (Lm N) where
  up_up h := commute_compress (preserves_up N _) (preserves_up N _) ((isLadder_up_down N).up_up h)
  up_down h :=
    commute_compress (preserves_up N _) (preserves_down N _) ((isLadder_up_down N).up_down h)
  down_down h :=
    commute_compress (preserves_down N _) (preserves_down N _) ((isLadder_up_down N).down_down h)

/-- The ladder operators commute with the matter. -/
theorem commute_Lp_matter (e : E) (T : Matrix K K ℂ) : Commute (Lp N e) (matter N T) := by
  refine commute_compress (preserves_up N e) (preserves_onMatter N T) ?_
  refine Finsupp.lhom_ext fun c z ↦ ?_
  simp only [Module.End.mul_apply, onMatter_single, up_single, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring_nf

theorem commute_Lm_matter (e : E) (T : Matrix K K ℂ) : Commute (Lm N e) (matter N T) := by
  refine commute_compress (preserves_down N e) (preserves_onMatter N T) ?_
  refine Finsupp.lhom_ext fun c z ↦ ?_
  simp only [Module.End.mul_apply, onMatter_single, down_single, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring_nf

/-- `L₊ L₋ |n⟩ = n (N + 1 - n) |n⟩`. -/
theorem Lp_mul_Lm (e : E) :
    Lp N e * Lm N e =
      compress (configs N K) (diagEnd fun c ↦ ((c.1 e * (N e + 1 - c.1 e) : ℕ) : ℂ)) := by
  rw [Lp, Lm, ← compress_mul (preserves_up N e) (preserves_down N e)]
  refine congrArg _ (Finsupp.lhom_ext fun c z ↦ ?_)
  rw [Module.End.mul_apply, down_single, up_single, diagEnd_single]
  dsimp only
  rw [Function.update_self,
    Function.update_idem]
  rcases Nat.eq_zero_or_pos (c.1 e) with h | h
  · simp [h, Boson.sq_zero]
  · have h1 : (N e - (c.1 e - 1)) * (c.1 e - 1 + 1) = c.1 e * (N e + 1 - c.1 e) := by
      rw [Nat.sub_add_cancel h, mul_comm]
      congr 1
      omega
    rw [h1, Nat.sub_add_cancel h, Function.update_eq_self, ← mul_assoc, Boson.sq_mul_sq]

/-- `L₋ L₊ |n⟩ = (N - n) (n + 1) |n⟩`. -/
theorem Lm_mul_Lp (e : E) :
    Lm N e * Lp N e =
      compress (configs N K) (diagEnd fun c ↦ (((N e - c.1 e) * (c.1 e + 1) : ℕ) : ℂ)) := by
  rw [Lp, Lm, ← compress_mul (preserves_down N e) (preserves_up N e)]
  refine congrArg _ (Finsupp.lhom_ext fun c z ↦ ?_)
  rw [Module.End.mul_apply, up_single, down_single, diagEnd_single]
  dsimp only
  rw [Function.update_self,
    Function.update_idem, Nat.add_sub_cancel, Function.update_eq_self]
  have h1 : (c.1 e + 1) * (N e + 1 - (c.1 e + 1)) = (N e - c.1 e) * (c.1 e + 1) := by
    rw [Nat.add_sub_add_right, mul_comm]
  rw [h1, ← mul_assoc, Boson.sq_mul_sq]

/-- **The angular momentum relation `[L₊, L₋] = 2 L_z`.** -/
theorem commutator_Lp_Lm (e : E) :
    Lp (K := K) N e * Lm N e - Lm N e * Lp N e = (2 : ℂ) • Lz N e := by
  rw [Lp_mul_Lm, Lm_mul_Lp, Lz]
  ext1 x
  ext c
  have hc := (mem_configs N).mp c.2 e
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, PiLp.sub_apply, PiLp.smul_apply,
    compress_diagEnd_apply, smul_eq_mul]
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hc, Nat.cast_sub (by omega)]
  push_cast
  ring

/-- **The Casimir relation `{L₊, L₋} = 2 (l(l+1) - L_z²)`** with `l = N/2`. Source:
arXiv:1208.4299, line 394. -/
theorem anticommutator_Lp_Lm (e : E) :
    Lp (K := K) N e * Lm N e + Lm N e * Lp N e =
      (2 : ℂ) • (((N e / 2 * (N e / 2 + 1) : ℂ)) • 1 - Lz N e ^ 2) := by
  rw [Lp_mul_Lm, Lm_mul_Lp, Lz, pow_two]
  ext1 x
  ext c
  have hc := (mem_configs N).mp c.2 e
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, Module.End.mul_apply, Module.End.one_apply,
    compress_diagEnd_apply, smul_eq_mul]
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hc, Nat.cast_sub (by omega)]
  push_cast
  ring

/-- **The exchange interaction**: `L_x L_x' + L_y L_y' = ½ (L₊ L₋' + L₋ L₊')`, for any spins.
With `c = L₋/√2` and `d = L₋'/√2` this is `c† d + h.c.` Source: arXiv:1204.6574, lines 168
and 176. -/
theorem Lx_mul_Lx_add_Ly_mul_Ly (e f : E) :
    Lx (K := K) N e * Lx N f + Ly N e * Ly N f =
      (1 / 2 : ℂ) • (Lp N e * Lm N f + Lm N e * Lp N f) := by
  simp only [Lx, Ly, smul_mul_smul_comm, neg_mul_neg, div_mul_div_comm, Complex.I_mul_I, add_mul,
    mul_add, sub_mul, mul_sub]
  module

/-! ### The Gauss law -/

variable [DecidableEq V] (Λ : Lattice V E)

omit [Fintype E] [DecidableEq E] in
/-- The incidence numbers of the sum Gauss law are the changes of its generators. -/
theorem inc_eq_ends (v : V) (e : E) : PenaltyPlaquette.inc Λ v e = ends Λ e v := by
  simp only [PenaltyPlaquette.inc, ends, Pi.add_apply, Pi.single_apply, eq_comm (a := v)]

/-- **The sum Gauss law** `G_v = Σ_{e ∋ v} L_z,e - q_v`, where the charge `q_v` of the matter, or
of a static charge, is a function of the state `k` of the matter for which the generators have
integer values: `q_v = Q_{k,v} - Σ_{e ∋ v} N_e/2` with integers `Q_{k,v}`, so that
`G_v = Σ_{e ∋ v} n_e - Q_{k,v}`. For integer spins the charges `q_v` are the integers. Source:
arXiv:1204.6574, line 176; arXiv:1208.4299, line 121. -/
noncomputable def gaussSpin (Q : K → V → ℤ) (v : V) : Module.End ℂ (Space N K) :=
  compress (configs N K) (diagEnd fun c ↦ ∑ e, ends Λ e v * (c.1 e : ℂ) - Q c.2 v)

/-- **The Gauss law in terms of `L_z`**: on the state `|n, k⟩`, `G_v` is
`Σ_{e ∋ v} L_z,e - (Q_{k,v} - Σ_{e ∋ v} N_e/2)`. -/
theorem gaussSpin_eq (Q : K → V → ℤ) (v : V) :
    gaussSpin N Λ Q v = ∑ e, ends Λ e v • Lz N e -
      compress (configs N K) (diagEnd fun c ↦ (Q c.2 v : ℂ) - ∑ e, ends Λ e v * (N e / 2)) := by
  ext1 x
  ext c
  have h : (∑ e, ends Λ e v • Lz N e x) c =
      ∑ e, ends Λ e v * (((c : (E → ℕ) × K).1 e : ℂ) - N e / 2) * x c := by
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [PiLp.smul_apply, Lz, compress_diagEnd_apply, smul_eq_mul, mul_assoc]
  simp only [gaussSpin, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    PiLp.sub_apply, compress_diagEnd_apply]
  rw [h, ← Finset.sum_mul]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

omit [DecidableEq E] [Fintype K] [DecidableEq K] in
/-- The values of the generators are integers. -/
theorem gaussSpin_int (Q : K → V → ℤ) (v : V) (c : (E → ℕ) × K) :
    ∃ z : ℤ, ∑ e, ends Λ e v * (c.1 e : ℂ) - Q c.2 v = z := by
  simpa only [inc_eq_ends] using PenaltyPlaquette.gauss_int Λ (Q c.2) v c.1

theorem isSymmetric_gaussSpin (Q : K → V → ℤ) (v : V) : (gaussSpin N Λ Q v).IsSymmetric :=
  isSymmetric_compress_diagEnd fun c _ ↦ by
    obtain ⟨z, hz⟩ := gaussSpin_int Λ Q v c
    rw [hz, map_intCast]

/-- **The Gauss law has gap one**: `Σ_v ‖G_v x‖² ≥ ‖x‖²` off the gauge-invariant subspace. -/
theorem gap_gaussSpin [Fintype V] (Q : K → V → ℤ) :
    ∀ x ∈ (gaugeInvariant (gaussSpin N Λ Q))ᗮ,
      1 * ‖x‖ ^ 2 ≤ ∑ v, ‖gaussSpin N Λ Q v x‖ ^ 2 := by
  intro x hx
  have hg : ∀ v, ∀ c ∈ configs N K, ∃ z : ℤ, ∑ e, ends Λ e v * (c.1 e : ℂ) - (Q c.2 v : ℂ) = z :=
    fun v c _ ↦ gaussSpin_int Λ Q v c
  exact norm_sq_le_sum_norm_sq_compress_diagEnd hg hx

omit [Fintype K] [DecidableEq K] in
theorem sum_ends_update (n : E → ℕ) (e : E) (k : ℕ) (v : V) :
    ∑ f, ends Λ f v * (Function.update n e k f : ℂ) =
      ∑ f, ends Λ f v * (n f : ℂ) + ends Λ e v * ((k : ℂ) - n e) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e),
    ← Finset.add_sum_erase _ (fun f ↦ ends Λ f v * (n f : ℂ)) (Finset.mem_univ e),
    Function.update_self,
    Finset.sum_congr rfl fun f hf ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hf)]]
  ring

/-- **`L₊` raises the Gauss law at both ends of the link by one.** -/
theorem shifts_Lp (Q : K → V → ℤ) (e : E) : Shifts (gaussSpin N Λ Q) (Lp N e) (ends Λ e) := by
  refine shifts_compress (fun _ ↦ preserves_diagEnd _) (preserves_up N e) fun v ↦ ?_
  refine Finsupp.lhom_ext fun c z ↦ ?_
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    Module.End.one_apply, up_single, diagEnd_single, Finsupp.smul_single, smul_eq_mul,
    ← Finsupp.single_add, sum_ends_update]
  push_cast
  ring_nf

/-- **`L₋` lowers the Gauss law at both ends of the link by one.** -/
theorem shifts_Lm (Q : K → V → ℤ) (e : E) : Shifts (gaussSpin N Λ Q) (Lm N e) (-ends Λ e) := by
  refine shifts_compress (fun _ ↦ preserves_diagEnd _) (preserves_down N e) fun v ↦ ?_
  refine Finsupp.lhom_ext fun c z ↦ ?_
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    Module.End.one_apply, down_single, diagEnd_single, Finsupp.smul_single, smul_eq_mul,
    ← Finsupp.single_add, sum_ends_update, Pi.neg_apply]
  rcases Nat.eq_zero_or_pos (c.1 e) with h | h
  · simp [h, Boson.sq_zero]
  · rw [Nat.cast_sub h]
    push_cast
    ring_nf

/-- **An operator of the matter that lowers the charges by `δ` raises the Gauss law by `δ`.** -/
theorem shifts_matter (Q : K → V → ℤ) {T : Matrix K K ℂ} {δ : V → ℂ}
    (hT : ∀ k k', T k' k ≠ 0 → ∀ v, (Q k v : ℂ) = Q k' v + δ v) :
    Shifts (gaussSpin N Λ Q) (matter N T) δ := by
  refine shifts_compress (fun _ ↦ preserves_diagEnd _) (preserves_onMatter N T) fun v ↦ ?_
  refine Finsupp.lhom_ext fun c z ↦ ?_
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    Module.End.one_apply, onMatter_single, diagEnd_single, Finsupp.smul_single, smul_eq_mul,
    ← Finsupp.single_add, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h : T k c.2 = 0
  · simp [h]
  · rw [hT _ _ h v]
    ring_nf

/-! ### Adjoints and norms -/

/-- **`L₊` and `L₋` are adjoint to each other.** -/
theorem inner_Lp (e : E) (x y : Space N K) : ⟪Lp N e x, y⟫_ℂ = ⟪x, Lm N e y⟫_ℂ := by
  refine inner_compress (fun c d ↦ ?_) x y
  have hsq : ∀ k : ℕ, starRingEnd ℂ (Boson.sq k) = Boson.sq k := fun k ↦ Complex.conj_ofReal _
  rw [down_single, up_single, Finsupp.single_apply, Finsupp.single_apply, mul_one, mul_one,
    apply_ite (starRingEnd ℂ), hsq, map_zero]
  obtain ⟨⟨n, k⟩, _⟩ := c
  obtain ⟨⟨m, k'⟩, _⟩ := d
  dsimp only
  by_cases h : n e = 0
  · have h2 : (Function.update m e (m e + 1), k') ≠ (n, k) := fun h2 ↦ by
      have := congrFun (Prod.ext_iff.mp h2).1 e
      dsimp only at this
      rw [Function.update_self] at this
      omega
    rw [ite_eq_right h2]
    simp only [h, Nat.zero_mul, Boson.sq_zero, ite_self]
  · have hiff : (Function.update n e (n e - 1), k) = (m, k') ↔
        (Function.update m e (m e + 1), k') = (n, k) := by
      constructor
      · intro h2
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h2
        dsimp only
        rw [Function.update_self, Function.update_idem, Nat.sub_add_cancel (Nat.pos_of_ne_zero h),
          Function.update_eq_self]
      · intro h2
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h2
        dsimp only
        rw [Function.update_self, Function.update_idem, Nat.add_sub_cancel,
          Function.update_eq_self]
    by_cases h2 : (Function.update m e (m e + 1), k') = (n, k)
    · rw [ite_eq_left h2, ite_eq_left (hiff.mpr h2)]
      congr 1
      have h3 := congrFun (Prod.ext_iff.mp h2).1 e
      dsimp only at h3
      rw [Function.update_self] at h3
      rw [← h3, Nat.add_sub_add_right, mul_comm]
    · rw [ite_eq_right h2, ite_eq_right (mt hiff.mp h2)]

omit [Fintype E] [DecidableEq E] [DecidableEq K] in
theorem onMatter_single_apply (T : Matrix K K ℂ) (c d : (E → ℕ) × K) :
    onMatter T (Finsupp.single c 1) d =
      T d.2 c.2 * (Finsupp.single c.1 1 : (E → ℕ) →₀ ℂ) d.1 := by
  classical
  rw [onMatter_single, Finsupp.finsetSum_apply, Finset.sum_eq_single d.2]
  · simp only [Finsupp.single_apply, mul_one, Prod.ext_iff, and_true, mul_ite, mul_zero]
  · intro k _ hk
    rw [Finsupp.single_apply, ite_eq_right fun h ↦ hk (Prod.ext_iff.mp h).2]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- **The adjoint of an operator of the matter** has the adjoint matrix. -/
theorem inner_matter (T : Matrix K K ℂ) (x y : Space N K) :
    ⟪matter N T x, y⟫_ℂ = ⟪x, matter N T.conjTranspose y⟫_ℂ := by
  refine inner_compress (fun c d ↦ ?_) x y
  classical
  rw [onMatter_single_apply, onMatter_single_apply, Matrix.conjTranspose_apply, map_mul,
    Finsupp.single_apply, Finsupp.single_apply, apply_ite (starRingEnd ℂ), map_one, map_zero]
  congr 1
  exact ite_congr (propext eq_comm) (fun _ ↦ rfl) fun _ ↦ rfl

omit [Fintype E] [DecidableEq E] [Fintype K] [DecidableEq K] in
/-- `√(a b) ≤ (N + 1)/2` when `a + b = N + 1`. -/
private theorem norm_sq_mul_le {a b L : ℕ} (h : a + b = L + 1) :
    ‖Boson.sq (a * b)‖ ≤ (L + 1 : ℝ) / 2 := by
  rw [Boson.sq, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h1 : (a : ℝ) + b = L + 1 := by exact_mod_cast h
  push_cast
  nlinarith [sq_nonneg ((a : ℝ) - b)]

/-- **`‖L₊‖ ≤ l + ½`.** -/
theorem norm_Lp_le (e : E) (x : Space N K) : ‖Lp N e x‖ ≤ (N e + 1 : ℝ) / 2 * ‖x‖ := by
  refine norm_compress_le_of_single (σ := fun c ↦ (Function.update c.1 e (c.1 e + 1), c.2))
    (w := fun c ↦ Boson.sq ((N e - c.1 e) * (c.1 e + 1))) (fun c _ ↦ by rw [up_single, mul_one])
    (fun c _ d _ _ _ h ↦ ?_) (by positivity) (fun c _ ↦ norm_sq_mul_le ?_)
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
    dsimp only at h1 h2
    have he := congrFun h1 e
    rw [Function.update_self, Function.update_self] at he
    have := congrArg (fun k ↦ Function.update k e (c.1 e)) h1
    refine Prod.ext ?_ h2
    rwa [Function.update_idem, Function.update_idem, Function.update_eq_self,
      Nat.succ_injective he, Function.update_eq_self] at this
  · have := (mem_configs N).mp c.2 e
    omega

/-- **`‖L₋‖ ≤ l + ½`.** -/
theorem norm_Lm_le (e : E) (x : Space N K) : ‖Lm N e x‖ ≤ (N e + 1 : ℝ) / 2 * ‖x‖ := by
  refine norm_compress_le_of_single (σ := fun c ↦ (Function.update c.1 e (c.1 e - 1), c.2))
    (w := fun c ↦ Boson.sq (c.1 e * (N e + 1 - c.1 e))) (fun c _ ↦ by rw [down_single, mul_one])
    (fun c _ d _ hc hd h ↦ ?_) (by positivity) (fun c _ ↦ norm_sq_mul_le ?_)
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
    dsimp only at h1 h2
    have hc0 : c.1 e ≠ 0 := fun h0 ↦ hc (by rw [h0, Nat.zero_mul, Boson.sq_zero])
    have hd0 : d.1 e ≠ 0 := fun h0 ↦ hd (by rw [h0, Nat.zero_mul, Boson.sq_zero])
    have he := congrFun h1 e
    rw [Function.update_self, Function.update_self] at he
    have he' : c.1 e = d.1 e := by omega
    have := congrArg (fun k ↦ Function.update k e (c.1 e)) h1
    refine Prod.ext ?_ h2
    rwa [Function.update_idem, Function.update_idem, Function.update_eq_self, he',
      Function.update_eq_self] at this
  · have := (mem_configs N).mp c.2 e
    omega

/-- **The norm of an operator of the matter** is at most that of its matrix. -/
theorem norm_matter_le {T : Matrix K K ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hT : ∀ y : EuclideanSpace ℂ K, ‖Matrix.toEuclideanLin T y‖ ≤ r * ‖y‖) (x : Space N K) :
    ‖matter N T x‖ ≤ r * ‖x‖ := by
  classical
  let σ : box N × K ≃ configs N K :=
    { toFun := fun a ↦ ⟨(a.1, a.2), Finset.mem_product.mpr ⟨a.1.2, Finset.mem_univ _⟩⟩
      invFun := fun c ↦ (⟨c.1.1, (Finset.mem_product.mp c.2).1⟩, c.1.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let y : box N → EuclideanSpace ℂ K := fun n ↦ WithLp.toLp 2 fun k ↦ x (σ (n, k))
  have hsum : ∀ z : Space N K, ‖z‖ ^ 2 = ∑ n : box N, ∑ k, ‖z (σ (n, k))‖ ^ 2 := fun z ↦ by
    rw [EuclideanSpace.norm_sq_eq, ← σ.sum_comp, Fintype.sum_prod_type]
  have happ : ∀ n k, matter N T x (σ (n, k)) = Matrix.toEuclideanLin T (y n) k := fun n k ↦ by
    rw [matter, compress_apply, ← σ.sum_comp, Fintype.sum_prod_type,
      Finset.sum_eq_single n _ fun h ↦ absurd (Finset.mem_univ _) h]
    · simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      rw [onMatter_single_apply]
      change T k k' * (Finsupp.single (n : E → ℕ) 1 : (E → ℕ) →₀ ℂ) n * _ = _
      rw [Finsupp.single_eq_same, mul_one]
    · intro m _ hm
      refine Finset.sum_eq_zero fun k' _ ↦ ?_
      rw [onMatter_single_apply]
      change T k k' * (Finsupp.single (m : E → ℕ) 1 : (E → ℕ) →₀ ℂ) n * _ = _
      rw [Finsupp.single_eq_of_ne fun h ↦ hm (Subtype.ext h.symm), mul_zero, zero_mul]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [hsum, mul_pow, hsum x, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (hT (y n)) 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h1
  simpa only [happ] using h1

end PenaltySpin

end LGT
