/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.GaugedGap

/-!
# Gauging on a torus can lower the gap

Williamson, Bultinck, Mariën, Şahinoğlu, Haegeman and Verstraete state that for a symmetric
Hamiltonian `H_m` with a unique ground state on any oriented surface the gap of the full gauged
Hamiltonian satisfies `Δ_full ≥ min(Δ_m, Δ_B, Δ_P)`. This file gives a counterexample on the torus
with the group `ℤ₂`, in which `H_m` is a sum of nonnegative terms, each of which annihilates the
unique ground state, a product state.

The torus is the cell structure with three vertices in a row, three links along the row, three links
from a vertex to itself around the other direction, and three faces. A vertex is empty or carries
one particle, which changes sign under the gauge group. The term on a link of the row gives the
energy `1` to one particle on the link, lets it hop with amplitude `4/5`, and gives the energy `2/5`
to two particles. Then

* the matter Hamiltonian has the unique ground state without particles, with energy `0`, and the
  gap `6/5` (`LGT.GaugedGapTorus.matter_eigenvalue_lt`, `LGT.GaugedGapTorus.matter_eigenvalues`);
* the full gauged Hamiltonian has the eigenvalue `4/5` whenever `Δ_B, Δ_P > 4/5`
  (`LGT.GaugedGapTorus.full_eigenvalue`), from two particles in the row with a twist.

The correct bound, with the gaps of all twisted Hamiltonians, is `LGT.GaugedGap.gap_full`.

The regions of the terms are the single links of the row, which are contractible. Including the
links from a vertex to itself in the regions changes nothing here, since they carry the label `1` in
the twisted state.

Source: arXiv:1412.5604v3, lines 377–385 (the Hamiltonians) and 1579–1585 (the claim).
-/

open scoped InnerProductSpace

namespace LGT

namespace GaugedGapTorus

open GaugedGap

/-- The torus with three vertices in a row: the links `(i, false)` from `i` to `i + 1` and the
links `(i, true)` from `i` to itself around the other direction. -/
def torus : Lattice (Fin 3) (Fin 3 × Bool) where
  src e := e.1
  dst e := if e.2 then e.1 else e.1 + 1

/-- The boundary of the `i`-th of the three faces of the torus. -/
def face (i : Fin 3) : torus.Path i i :=
  .forward (Λ := torus) (i, false) (.forward (Λ := torus) (i + 1, true)
    (.backward (Λ := torus) (i, false) (.backward (Λ := torus) (i, true) (.nil i))))

/-- The occupations of the three vertices. -/
abbrev Occ := Fin 3 → Bool

/-- The matter space: at every vertex a state `false` with charge `0` and a state `true` that
changes sign. -/
abbrev Matter3 := EuclideanSpace ℂ Occ

/-- The sign of a gauge transformation on an occupation. -/
def sgn (k : Fin 3 → ℤˣ) (n : Occ) : ℤˣ := ∏ v, if n v then k v else 1

theorem sgn_mul (k k' : Fin 3 → ℤˣ) (n : Occ) : sgn (k * k') n = sgn k n * sgn k' n := by
  rw [sgn, sgn, sgn, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  split_ifs <;> simp

theorem sgn_mul_self (k : Fin 3 → ℤˣ) (n : Occ) :
    ((sgn k n : ℤ) : ℂ) * ((sgn k n : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or (sgn k n) with h | h <;> simp [h]

/-- The gauge group `ℤ₂` acting on the matter by signs. -/
noncomputable def signs : (Fin 3 → ℤˣ) →* (Matter3 ≃ₗᵢ[ℂ] Matter3) where
  toFun k :=
    { toFun f := WithLp.toLp 2 fun n ↦ ((sgn k n : ℤ) : ℂ) * f n
      invFun f := WithLp.toLp 2 fun n ↦ ((sgn k n : ℤ) : ℂ) * f n
      map_add' _ _ := by ext; simp [mul_add]
      map_smul' _ _ := by ext; simp [mul_left_comm]
      left_inv f := by ext n; simp [← mul_assoc, sgn_mul_self]
      right_inv f := by ext n; simp [← mul_assoc, sgn_mul_self]
      norm_map' f := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rcases Int.units_eq_one_or (sgn k n) with h | h <;> simp [h] }
  map_one' := by ext f n; simp [sgn]
  map_mul' k k' := by ext f n; simp [sgn_mul, mul_assoc]

theorem signs_apply (k : Fin 3 → ℤˣ) (f : Matter3) (n : Occ) :
    signs k f n = ((sgn k n : ℤ) : ℂ) * f n := rfl

/-- The occupations with the vertices `i` and `i + 1` exchanged. -/
def swapEquiv (i : Fin 3) : Occ ≃ Occ where
  toFun n := n ∘ Equiv.swap i (i + 1)
  invFun n := n ∘ Equiv.swap i (i + 1)
  left_inv n := by funext v; simp
  right_inv n := by funext v; simp

/-- The energy of an occupation on the link from `i`: `1` for one particle, `2/5` for two. -/
noncomputable def diag (i : Fin 3) (n : Occ) : ℝ :=
  if n i = n (i + 1) then (if n i then 2 / 5 else 0) else 1

/-- The amplitude `4/5` for a single particle to hop on the link from `i`. -/
noncomputable def hop (i : Fin 3) (n : Occ) : ℝ := if n i = n (i + 1) then 0 else 4 / 5

theorem diag_swap (i : Fin 3) (n : Occ) : diag i (swapEquiv i n) = diag i n := by
  simp only [diag, swapEquiv, Equiv.coe_fn_mk, Function.comp_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right]
  by_cases h : n i = n (i + 1)
  · simp [h]
  · simp [h, Ne.symm h]

theorem hop_swap (i : Fin 3) (n : Occ) : hop i (swapEquiv i n) = hop i n := by
  simp only [hop, swapEquiv, Equiv.coe_fn_mk, Function.comp_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right, eq_comm]

/-- The matter term on the link from `i` to `i + 1`. -/
noncomputable def linkTerm (i : Fin 3) : Module.End ℂ Matter3 where
  toFun f := WithLp.toLp 2 fun n ↦ (diag i n : ℂ) * f n + (hop i n : ℂ) * f (swapEquiv i n)
  map_add' _ _ := by ext; simp; ring
  map_smul' _ _ := by ext; simp; ring

theorem linkTerm_apply (i : Fin 3) (f : Matter3) (n : Occ) :
    linkTerm i f n = (diag i n : ℂ) * f n + (hop i n : ℂ) * f (swapEquiv i n) := rfl

theorem sgn_swap {i : Fin 3} {k : Fin 3 → ℤˣ} (h : k i = k (i + 1)) (n : Occ) :
    sgn k (swapEquiv i n) = sgn k n := by
  refine Fintype.prod_equiv (Equiv.swap i (i + 1)) _ _ fun v ↦ ?_
  have : k (Equiv.swap i (i + 1) v) = k v := by
    by_cases h1 : v = i
    · rw [h1, Equiv.swap_apply_left, h]
    · by_cases h2 : v = i + 1
      · rw [h2, Equiv.swap_apply_right, h]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  change (if n (Equiv.swap i (i + 1) v) then k v else 1) = _
  rw [this]

theorem signs_linkTerm {i : Fin 3} {k : Fin 3 → ℤˣ} (h : k i = k (i + 1)) (f : Matter3) :
    signs k (linkTerm i f) = linkTerm i (signs k f) := by
  ext n
  simp only [signs_apply, linkTerm_apply, sgn_swap h]
  ring

theorem linkTerm_symm (i : Fin 3) (f g : Matter3) :
    ⟪linkTerm i f, g⟫_ℂ = ⟪f, linkTerm i g⟫_ℂ := by
  simp only [PiLp.inner_apply, linkTerm_apply, RCLike.inner_apply, map_add, map_mul,
    Complex.conj_ofReal, mul_add, add_mul, Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun n _ ↦ by ring
  · refine Fintype.sum_equiv (swapEquiv i) _ _ fun n ↦ ?_
    have : swapEquiv i (swapEquiv i n) = n := (swapEquiv i).left_inv n
    rw [this, hop_swap]
    ring

theorem linkTerm_nonneg (i : Fin 3) (f : Matter3) : 0 ≤ (⟪f, linkTerm i f⟫_ℂ).re := by
  set T : Occ → ℝ := fun n ↦ diag i n * Complex.normSq (f n) +
    hop i n * (f (swapEquiv i n) * (starRingEnd ℂ) (f n)).re with hT
  have h1 : (⟪f, linkTerm i f⟫_ℂ).re = ∑ n, T n := by
    simp only [PiLp.inner_apply, linkTerm_apply, RCLike.inner_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [hT, Complex.normSq_apply, Complex.mul_re, Complex.add_re, Complex.add_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  have h2 : ∑ n, T n = ∑ n, T (swapEquiv i n) := ((swapEquiv i).sum_comp T).symm
  have h3 : 0 ≤ ∑ n, (T n + T (swapEquiv i n)) := by
    refine Finset.sum_nonneg fun n _ ↦ ?_
    have : swapEquiv i (swapEquiv i n) = n := (swapEquiv i).left_inv n
    simp only [hT, this, diag_swap, hop_swap, Complex.normSq_apply, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    unfold diag hop
    split_ifs
    · nlinarith [sq_nonneg (f n).re, sq_nonneg (f n).im, sq_nonneg (f (swapEquiv i n)).re,
        sq_nonneg (f (swapEquiv i n)).im]
    · simp
    · nlinarith [sq_nonneg ((f n).re + (f (swapEquiv i n)).re),
        sq_nonneg ((f n).im + (f (swapEquiv i n)).im), sq_nonneg (f n).re, sq_nonneg (f n).im,
        sq_nonneg (f (swapEquiv i n)).re, sq_nonneg (f (swapEquiv i n)).im]
  rw [Finset.sum_add_distrib, ← h2] at h3
  linarith

/-- The three terms of the matter Hamiltonian, one on each link `i → i + 1`. -/
noncomputable def terms (i : Fin 3) : LocalTerm torus signs where
  S := {i, i + 1}
  L := {(i, false)}
  ends e he := by
    rw [Finset.mem_singleton] at he
    subst he
    simp [torus]
  conn s hs x hx y hy h := by
    have := hs (i, false) (Finset.mem_singleton_self _)
    simp only [torus, Bool.false_eq_true, ite_false] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> tauto
  nonempty := ⟨i, by simp⟩
  op := linkTerm i
  symm := linkTerm_symm i
  nonneg := linkTerm_nonneg i
  supp k hk := signs_linkTerm (by rw [hk i (by simp), hk (i + 1) (by simp)])
  inv g := signs_linkTerm rfl

/-- The energy `1` of one particle on a link and `2/5` of two. -/
noncomputable def d (a b : Bool) : ℝ := if a = b then (if a then 2 / 5 else 0) else 1

/-- The hopping amplitude `4/5` on a link with one particle. -/
noncomputable def h (a b : Bool) : ℝ := if a = b then 0 else 4 / 5

/-- A term twisted by a connection has its hopping amplitude multiplied by the link label. -/
theorem gauged_terms_apply (i : Fin 3) (φ : Fin 3 × Bool → ℤˣ) (f : Matter3) (n : Occ) :
    (terms i).gauged φ f n = (diag i n : ℂ) * f n +
      ((φ (i, false) : ℤ) : ℂ) * ((hop i n : ℂ) * f (swapEquiv i n)) := by
  have hi : i + 1 ≠ i := by decide +revert
  set k : Fin 3 → ℤˣ := Pi.mulSingle i (φ (i, false)) with hk
  have hs : ∀ n : Occ, sgn k n = if n i then φ (i, false) else 1 := by
    intro n
    rw [sgn, Finset.prod_eq_single i]
    · simp [hk]
    · intro v _ hv
      simp [hk, Pi.mulSingle_eq_of_ne hv]
    · simp
  have hinv : k⁻¹ = k := funext fun v ↦ Int.units_inv_eq_self _
  rw [(terms i).gauged_eq (k := k), LocalTerm.conj_apply, hinv]
  · change ((sgn k n : ℤ) : ℂ) * ((diag i n : ℂ) * (((sgn k n : ℤ) : ℂ) * f n) +
      (hop i n : ℂ) * (((sgn k (swapEquiv i n) : ℤ) : ℂ) * f (swapEquiv i n))) = _
    have h1 : (hop i n : ℂ) * (((sgn k n : ℤ) : ℂ) * ((sgn k (swapEquiv i n) : ℤ) : ℂ)) =
        (hop i n : ℂ) * ((φ (i, false) : ℤ) : ℂ) := by
      rw [hs, hs]
      simp only [swapEquiv, Equiv.coe_fn_mk, Function.comp_apply, Equiv.swap_apply_left, hop]
      cases n i <;> cases n (i + 1) <;> simp
    linear_combination (diag i n : ℂ) * f n * sgn_mul_self k n + f (swapEquiv i n) * h1
  · intro e he
    obtain rfl := Finset.mem_singleton.mp he
    simp [torus, hk]

/-- The Hamiltonian twisted by a connection, on an occupation. -/
theorem twisted_apply (φ : Fin 3 × Bool → ℤˣ) (f : Matter3) (a b c : Bool) :
    twisted terms φ f ![a, b, c] = ((d a b + d b c + d c a : ℝ) : ℂ) * f ![a, b, c] +
      ((φ (0, false) : ℤ) : ℂ) * ((h a b : ℂ) * f ![b, a, c]) +
      ((φ (1, false) : ℤ) : ℂ) * ((h b c : ℂ) * f ![a, c, b]) +
      ((φ (2, false) : ℤ) : ℂ) * ((h c a : ℂ) * f ![c, b, a]) := by
  have s0 : swapEquiv 0 ![a, b, c] = ![b, a, c] := by decide +revert
  have s1 : swapEquiv 1 ![a, b, c] = ![a, c, b] := by decide +revert
  have s2 : swapEquiv 2 ![a, b, c] = ![c, b, a] := by decide +revert
  have e : twisted terms φ f ![a, b, c] = ∑ i, (terms i).gauged φ f ![a, b, c] := by
    simp only [twisted, LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
  rw [e, Fin.sum_univ_three, gauged_terms_apply, gauged_terms_apply, gauged_terms_apply, s0, s1,
    s2]
  have d0 : diag 0 ![a, b, c] = d a b := rfl
  have d1 : diag 1 ![a, b, c] = d b c := rfl
  have d2 : diag 2 ![a, b, c] = d c a := rfl
  have h0 : hop 0 ![a, b, c] = h a b := rfl
  have h1 : hop 1 ![a, b, c] = h b c := rfl
  have h2 : hop 2 ![a, b, c] = h c a := rfl
  rw [d0, d1, d2, h0, h1, h2]
  push_cast
  ring

theorem occ_eq (n : Occ) : n = ![n 0, n 1, n 2] := by
  funext i; fin_cases i <;> rfl

/-- **The matter Hamiltonian** `H_m`, the sum of the three terms. -/
noncomputable def matterHamiltonian : Module.End ℂ Matter3 := ∑ i, (terms i).op

/-- The components of an eigenvector of `H_m` with eigenvalue below `6/5` vanish, except that of
the empty occupation. -/
theorem eq_zero_of_eigenvalue_lt {f : Matter3} {μ : ℝ}
    (hf : matterHamiltonian f = (μ : ℂ) • f) (hμ : μ < 6 / 5) (n : Occ)
    (hn : n ≠ ![false, false, false]) : f n = 0 := by
  have e : ∀ a b c, ((d a b + d b c + d c a : ℝ) : ℂ) * f ![a, b, c] +
      (h a b : ℂ) * f ![b, a, c] + (h b c : ℂ) * f ![a, c, b] + (h c a : ℂ) * f ![c, b, a] =
      (μ : ℂ) * f ![a, b, c] := by
    intro a b c
    have h1 := twisted_apply 1 f a b c
    rw [twisted_one, ← matterHamiltonian, hf] at h1
    simpa using h1.symm
  have hne : ∀ r : ℝ, 6 / 5 ≤ r → ((r : ℂ) - μ) ≠ 0 := fun r hr h0 ↦ by
    have : r - μ = 0 := by exact_mod_cast h0
    linarith
  -- Three numbers coupled in a cycle.
  have cyc : ∀ (r : ℝ), 2 ≤ r → ∀ x y z : ℂ, r * x + 4 / 5 * (y + z) = μ * x →
      r * y + 4 / 5 * (x + z) = μ * y → r * z + 4 / 5 * (x + y) = μ * z →
      x = 0 ∧ y = 0 ∧ z = 0 := by
    intro r hr x y z h1 h2 h3
    have a1 := hne (r - 4 / 5) (by linarith)
    have a2 := hne (r + 8 / 5) (by linarith)
    push_cast at a1 a2
    have hs : x + y + z = 0 :=
      (mul_eq_zero.mp (by linear_combination h1 + h2 + h3 :
        ((r : ℂ) + 8 / 5 - μ) * (x + y + z) = 0)).resolve_left a2
    have hx : x = 0 := (mul_eq_zero.mp (by linear_combination h1 - 4 / 5 * hs :
      ((r : ℂ) - 4 / 5 - μ) * x = 0)).resolve_left a1
    have hy : y = 0 := (mul_eq_zero.mp (by linear_combination h2 - 4 / 5 * hs :
      ((r : ℂ) - 4 / 5 - μ) * y = 0)).resolve_left a1
    exact ⟨hx, hy, by rw [hx, hy] at hs; simpa using hs⟩
  obtain ⟨o1, o2, o3⟩ := cyc 2 le_rfl (f ![true, false, false]) (f ![false, true, false])
    (f ![false, false, true])
    (by have := e true false false; norm_num [d, h] at this ⊢; linear_combination this)
    (by have := e false true false; norm_num [d, h] at this ⊢; linear_combination this)
    (by have := e false false true; norm_num [d, h] at this ⊢; linear_combination this)
  obtain ⟨t1, t2, t3⟩ := cyc (12 / 5) (by norm_num) (f ![false, true, true])
    (f ![true, false, true]) (f ![true, true, false])
    (by have := e false true true; norm_num [d, h] at this ⊢; linear_combination this)
    (by have := e true false true; norm_num [d, h] at this ⊢; linear_combination this)
    (by have := e true true false; norm_num [d, h] at this ⊢; linear_combination this)
  have full : f ![true, true, true] = 0 := by
    have h1 := e true true true
    norm_num [d, h] at h1
    have a := hne (6 / 5) le_rfl
    push_cast at a
    exact h1.resolve_left fun h2 ↦ a (sub_eq_zero.mpr h2)
  rw [occ_eq n] at hn ⊢
  revert hn
  cases n 0 <;> cases n 1 <;> cases n 2 <;> simp [o1, o2, o3, t1, t2, t3, full]

/-- The state without particles. -/
noncomputable def vacuum : Matter3 := EuclideanSpace.single ![false, false, false] 1

/-- **The gap of the matter Hamiltonian is `6/5`**, first part: below `6/5` the only eigenvalue
is `0`, with the state without particles as the only eigenvector up to a factor. -/
theorem matter_eigenvalue_lt {f : Matter3} (h0 : f ≠ 0) {μ : ℝ}
    (hf : matterHamiltonian f = (μ : ℂ) • f) (hμ : μ < 6 / 5) :
    μ = 0 ∧ f = f ![false, false, false] • vacuum := by
  have hz := eq_zero_of_eigenvalue_lt hf hμ
  have hv : f = f ![false, false, false] • vacuum := by
    ext n
    by_cases hn : n = ![false, false, false]
    · simp [vacuum, hn]
    · simp [vacuum, hz n hn, hn]
  refine ⟨?_, hv⟩
  have h1 := twisted_apply 1 f false false false
  rw [twisted_one, ← matterHamiltonian, hf] at h1
  have hne : f ![false, false, false] ≠ 0 := fun h2 ↦ h0 (by rw [hv, h2, zero_smul])
  simp only [PiLp.smul_apply, smul_eq_mul, d, h, ite_true, Bool.false_eq_true, ite_false] at h1
  norm_num at h1
  exact h1.resolve_right hne

/-- The gap of the matter Hamiltonian, second part: `0` and `6/5` are eigenvalues. -/
theorem matter_eigenvalues : matterHamiltonian vacuum = 0 ∧
    matterHamiltonian (EuclideanSpace.single ![true, true, true] 1) =
      ((6 / 5 : ℝ) : ℂ) • EuclideanSpace.single ![true, true, true] (1 : ℂ) := by
  constructor <;> ext n <;> rw [occ_eq n, matterHamiltonian, ← twisted_one, twisted_apply] <;>
    cases n 0 <;> cases n 1 <;> cases n 2 <;> norm_num [d, h, vacuum]

/-- The connection with holonomy `-1` around the row of three vertices. -/
def twist (e : Fin 3 × Bool) : ℤˣ := if e = (2, false) then -1 else 1

theorem isFlat_twist : IsFlat (Λ := torus) id face twist := by
  intro i
  fin_cases i <;> decide

/-- Two particles in the twisted row. -/
noncomputable def pair : Matter3 := WithLp.toLp 2 fun n ↦
  if n = ![false, true, true] then 1 else if n = ![true, false, true] then -1 else
    if n = ![true, true, false] then 1 else 0

theorem twisted_pair : twisted terms twist pair = ((4 / 5 : ℝ) : ℂ) • pair := by
  ext n
  rw [occ_eq n, twisted_apply]
  cases n 0 <;> cases n 1 <;> cases n 2 <;> norm_num [d, h, pair, twist]

theorem signs_pair {k : Fin 3 → ℤˣ}
    (hk : GroupElement.gaugeAct (Λ := torus) k twist = twist) : signs k pair = pair := by
  have key : ∀ k : Fin 3 → ℤˣ, GroupElement.gaugeAct (Λ := torus) k twist = twist →
      sgn k ![false, true, true] = 1 ∧ sgn k ![true, false, true] = 1 ∧
        sgn k ![true, true, false] = 1 := by decide
  obtain ⟨h1, h2, h3⟩ := key k hk
  ext n
  rw [occ_eq n, signs_apply]
  cases n 0 <;> cases n 1 <;> cases n 2 <;> simp [pair, h1, h2, h3]

/-- **Gauging lowers the gap on a torus.** The matter Hamiltonian on the torus has nonnegative
terms, the unique ground state `vacuum` of energy `0` and the gap `6/5`. For all `Δ_B, Δ_P > 4/5`
the full gauged Hamiltonian has the eigenvalue `4/5`. -/
theorem full_eigenvalue {ΔB ΔP : ℝ} (hB : 4 / 5 < ΔB) (hP : 4 / 5 < ΔP) :
    ∃ Ψ : States (Fin 3 × Bool) ℤˣ Matter3, Ψ ≠ 0 ∧
      fullHamiltonian terms id face ΔB ΔP Ψ = ((4 / 5 : ℝ) : ℂ) • Ψ := by
  refine (hasEigenvalue_full_iff terms id face ΔB ΔP (by linarith) (by linarith) hB hP).mpr
    ⟨twist, isFlat_twist, pair, ?_, twisted_pair, fun k hk ↦ signs_pair hk⟩
  intro h0
  have := congrArg (fun f : Matter3 ↦ f ![false, true, true]) h0
  simp [pair] at this

/-- **The printed bound fails**: for `Δ_B, Δ_P > 4/5` the full gauged Hamiltonian on the torus has
an eigenvalue strictly between its lowest eigenvalue `0` and `min(Δ_m, Δ_B, Δ_P)`, with
`Δ_m = 6/5` (`LGT.GaugedGapTorus.matter_eigenvalue_lt`,
`LGT.GaugedGapTorus.matter_eigenvalues`). This contradicts arXiv:1412.5604v3, line 1585. -/
theorem exists_eigenvalue_lt_bound {ΔB ΔP : ℝ} (hB : 4 / 5 < ΔB) (hP : 4 / 5 < ΔP) :
    ∃ μ : ℝ, 0 < μ ∧ μ < min (6 / 5) (min ΔB ΔP) ∧
      ∃ Ψ : States (Fin 3 × Bool) ℤˣ Matter3, Ψ ≠ 0 ∧
        fullHamiltonian terms id face ΔB ΔP Ψ = (μ : ℂ) • Ψ :=
  ⟨4 / 5, by norm_num, lt_min (by norm_num) (lt_min hB hP), full_eigenvalue hB hP⟩

end GaugedGapTorus

end LGT
