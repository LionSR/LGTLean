/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Z2Ring.Spectrum
import LGTLean.Realization.FermionFockSign

/-!
# The `ℤ₂` gauge theory with staggered matter on a ring, in qubits

The model of arXiv:2606.05719v1 on `N` sites with periodic boundary conditions has a qubit on
every site `n` and a qubit on the link from `n` to `n + 1`. With the Pauli operators `X, Y, Z` its
hopping and mass terms are

* `H_hop = ½ Σ_n (X_n Z_{n,n+1} X_{n+1} + Y_n Z_{n,n+1} Y_{n+1})` (`LGT.Z2Ring.hop`, line 196),
* `H_m = Σ_n (-1)^n Z_n` (`LGT.Z2Ring.mass`, line 200),

and the initial state is `2^{-1/2} |01⋯01⟩ ⊗ (|+⋯+⟩ + |-⋯-⟩)` (`LGT.Z2Ring.initial`, line 315).

For a set `S` of sites, `|S⟩` is the state with `|1⟩` on `S` and, on the links, the sum of the two
products of eigenvectors of `X` that solve Gauss's law `X_{n-1,n} Z_n X_{n,n+1} = (-1)^n`. The map
`LGT.Z2Ring.embed` sends the basis state of the fermionic Fock space with occupied sites `S` to
`|S⟩`. On the states with `N/2` fermions it carries the one-body operator of
`LGT.Z2Ring.hopMatrix` to `H_hop`, and `-2` times that of the staggering sign to `H_m`
(`LGT.Z2Ring.hop_embed`, `LGT.Z2Ring.mass_embed` in `LGTLean.Models.Z2Ring.LieAlgebra`).
-/

open Matrix ManyBody LGT.FermionFock

noncomputable section

namespace LGT.Z2Ring

/-! ### The model -/

/-- The qubits: the sites `Sum.inl n` and the links `Sum.inr n` from `n` to `n + 1`. -/
abbrev Qubit (N : ℕ) : Type := Fin N ⊕ Fin N

/-- The states of the qubits, functions of the bit strings in the eigenbasis of `Z`; `false` is
`|0⟩` and `true` is `|1⟩`. -/
abbrev State (N : ℕ) : Type := (Qubit N → Bool) → ℂ

variable {N : ℕ}

/-- The bit string with the bit `q` flipped. -/
def flip (q : Qubit N) (s : Qubit N → Bool) : Qubit N → Bool :=
  Function.update s q (!s q)

/-- The Pauli operator `X_q`. -/
def pauliX (q : Qubit N) : Module.End ℂ (State N) where
  toFun f s := f (flip q s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The Pauli operator `Z_q`. -/
def pauliZ (q : Qubit N) : Module.End ℂ (State N) where
  toFun f s := (if s q then -1 else 1) * f s
  map_add' _ _ := funext fun _ ↦ mul_add _ _ _
  map_smul' _ _ := funext fun _ ↦ mul_left_comm _ _ _

/-- The Pauli operator `Y_q`, with `Y |0⟩ = i |1⟩` and `Y |1⟩ = -i |0⟩`. -/
def pauliY (q : Qubit N) : Module.End ℂ (State N) where
  toFun f s := (if s q then Complex.I else -Complex.I) * f (flip q s)
  map_add' _ _ := funext fun _ ↦ mul_add _ _ _
  map_smul' _ _ := funext fun _ ↦ mul_left_comm _ _ _

variable (N) [NeZero N]

/-- The hopping terms `½ (X_n Z_{n,n+1} X_{n+1} + Y_n Z_{n,n+1} Y_{n+1})` of the bonds `n ∈ A`.
Source: arXiv:2606.05719v1, line 196; the sums over even or odd `n` are used in its Table I. -/
def hopOn (A : Finset (Fin N)) : Module.End ℂ (State N) :=
  (1 / 2 : ℂ) • ∑ n ∈ A,
    (pauliX (Sum.inl n) * pauliZ (Sum.inr n) * pauliX (Sum.inl (n + 1)) +
      pauliY (Sum.inl n) * pauliZ (Sum.inr n) * pauliY (Sum.inl (n + 1)))

/-- **The hopping term** `½ Σ_n (X_n Z_{n,n+1} X_{n+1} + Y_n Z_{n,n+1} Y_{n+1})`. Source:
arXiv:2606.05719v1, line 196. -/
def hop : Module.End ℂ (State N) :=
  hopOn N Finset.univ

omit [NeZero N] in
/-- **The mass term** `Σ_n (-1)^n Z_n`. Source: arXiv:2606.05719v1, line 200. -/
def mass : Module.End ℂ (State N) :=
  ∑ n : Fin N, (-1 : ℂ) ^ n.val • pauliZ (Sum.inl n)

omit [NeZero N] in
/-- **The initial state** `2^{-1/2} |01⋯01⟩ ⊗ (|+⋯+⟩ + |-⋯-⟩)` with `|±⟩ = 2^{-1/2} (|0⟩ ± |1⟩)`.
Source: arXiv:2606.05719v1, line 315. -/
def initial : State N := fun s ↦
  (√2 : ℂ)⁻¹ * ((∏ n : Fin N, if s (Sum.inl n) = decide (Odd n.val) then 1 else 0) *
    (∏ _n : Fin N, (√2 : ℂ)⁻¹ +
      ∏ n : Fin N, (√2 : ℂ)⁻¹ * if s (Sum.inr n) then -1 else 1))

variable {N}

/-! ### The states with solved Gauss law -/

omit [NeZero N] in
/-- The occupied sites of a bit string. -/
def occ (s : Qubit N → Bool) : Finset (Fin N) :=
  Finset.univ.filter fun n ↦ s (Sum.inl n) = true

omit [NeZero N] in
theorem mem_occ {s : Qubit N → Bool} {n : Fin N} : n ∈ occ s ↔ s (Sum.inl n) = true := by
  simp [occ]

omit [NeZero N] in
/-- The sign `(-1)^m z_m` of the Gauss law at the site `m`, with `z_m = -1` for `m ∈ S`. -/
def gauss (S : Finset (Fin N)) (m : Fin N) : ℂ :=
  (-1) ^ m.val * if m ∈ S then -1 else 1

omit [NeZero N] in
/-- The eigenvalue of `X` on the link `n`: a solution of Gauss's law. -/
def linkSign (S : Finset (Fin N)) (n : Fin N) : ℂ :=
  ∏ m ∈ Finset.Iic n, gauss S m

omit [NeZero N] in
/-- The amplitude of the product of the eigenvectors of `X` with eigenvalues `x`, without the
normalization. -/
def linkWave (x : Fin N → ℂ) (s : Qubit N → Bool) : ℂ :=
  ∏ n : Fin N, if s (Sum.inr n) then x n else 1

omit [NeZero N] in
/-- The amplitude of the links in the state `|S⟩`. -/
def linkAmp (S : Finset (Fin N)) (s : Qubit N → Bool) : ℂ :=
  (√2 : ℂ)⁻¹ * (√2 : ℂ)⁻¹ ^ N *
    (linkWave (linkSign S) s + linkWave (fun n ↦ -linkSign S n) s)

/-- The sites after a move of the particle on the bond from `n` to `n + 1`. -/
def move (n : Fin N) (S : Finset (Fin N)) : Finset (Fin N) :=
  symmDiff S {n, n + 1}

theorem gauss_move (n : Fin N) (hn : n ≠ n + 1) (S : Finset (Fin N)) (m : Fin N) :
    gauss (move n S) m = (if m = n then -1 else 1) * (if m = n + 1 then -1 else 1) * gauss S m := by
  rw [gauss, gauss]
  by_cases h1 : m = n
  · subst h1
    by_cases hS : m ∈ S <;> simp [move, Finset.mem_symmDiff, hS, hn]
  · by_cases h2 : m = n + 1
    · subst h2
      by_cases hS : n + 1 ∈ S <;> simp [move, Finset.mem_symmDiff, hS, h1]
    · simp [move, Finset.mem_symmDiff, h1, h2]

theorem linkSign_move (n : Fin N) (hn : n ≠ n + 1) (S : Finset (Fin N)) (k : Fin N) :
    linkSign (move n S) k =
      (if n ≤ k then -1 else 1) * (if n + 1 ≤ k then -1 else 1) * linkSign S k := by
  rw [linkSign, linkSign]
  simp only [gauss_move n hn, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_Iic]

omit [NeZero N] in
theorem linkWave_flip (x : Fin N → ℂ) (n : Fin N) (s : Qubit N → Bool) :
    linkWave (fun k ↦ (if k = n then -1 else 1) * x k) s =
      (if s (Sum.inr n) then -1 else 1) * linkWave x s := by
  have h : (if s (Sum.inr n) then (-1 : ℂ) else 1) =
      ∏ k, if k = n then (if s (Sum.inr k) then (-1 : ℂ) else 1) else 1 := by
    rw [Finset.prod_ite_eq' Finset.univ n fun k ↦ if s (Sum.inr k) then (-1 : ℂ) else 1]
    simp
  rw [linkWave, linkWave, h, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  split_ifs <;> simp

/-- The links of `|S⟩` after a move: the link of the bond is flipped. On the bond between the last
site and the first the two solutions of Gauss's law are exchanged. -/
theorem linkAmp_move (h2 : 2 ≤ N) (n : Fin N) (S : Finset (Fin N)) (s : Qubit N → Bool) :
    linkAmp (move n S) s = (if s (Sum.inr n) then -1 else 1) * linkAmp S s := by
  have hn := val_ne_add_one h2 n
  have hv := val_add_one n
  suffices h : linkWave (linkSign (move n S)) s + linkWave (fun k ↦ -linkSign (move n S) k) s =
      (if s (Sum.inr n) then -1 else 1) * linkWave (linkSign S) s +
        (if s (Sum.inr n) then -1 else 1) * linkWave (fun k ↦ -linkSign S k) s by
    rw [linkAmp, linkAmp, h]
    ring
  by_cases hN : n.val + 1 = N
  · rw [ite_eq_left hN] at hv
    have h : ∀ k, linkSign (move n S) k = -((if k = n then -1 else 1) * linkSign S k) := by
      intro k
      have h3 : n + 1 ≤ k := by rw [Fin.le_def, hv]; exact Nat.zero_le _
      have h4 : n ≤ k ↔ k = n := by
        rw [Fin.le_def, Fin.ext_iff]
        have := k.isLt
        lia
      rw [linkSign_move n hn, ite_eq_left h3]
      simp only [h4]
      ring
    have e1 : linkSign (move n S) = fun k ↦ (if k = n then -1 else 1) * -linkSign S k :=
      funext fun k ↦ by rw [h, mul_neg]
    have e2 : (fun k ↦ -linkSign (move n S) k) = fun k ↦ (if k = n then -1 else 1) * linkSign S k :=
      funext fun k ↦ by rw [h, neg_neg]
    rw [e2, e1, linkWave_flip, linkWave_flip, add_comm]
  · rw [ite_eq_right hN] at hv
    have h : ∀ k, linkSign (move n S) k = (if k = n then -1 else 1) * linkSign S k := by
      intro k
      rw [linkSign_move n hn]
      congr 1
      by_cases h3 : k = n
      · subst h3
        have h4 : ¬k + 1 ≤ k := by rw [Fin.le_def, hv]; lia
        simp [h4]
      · have h4 : n ≤ k ↔ n + 1 ≤ k := by
          rw [Fin.le_def, Fin.le_def, hv]
          have : k.val ≠ n.val := fun h ↦ h3 (Fin.ext h)
          lia
        by_cases h5 : n + 1 ≤ k <;> simp [h3, h4, h5]
    have e1 : linkSign (move n S) = fun k ↦ (if k = n then -1 else 1) * linkSign S k := funext h
    have e2 : (fun k ↦ -linkSign (move n S) k) =
        fun k ↦ (if k = n then -1 else 1) * -linkSign S k :=
      funext fun k ↦ by rw [h, mul_neg]
    rw [e2, e1, linkWave_flip, linkWave_flip]

/-! ### The embedding of the fermionic Fock space -/

/-- **The map from the fermionic Fock space to the qubits** that sends the basis state with the
occupied sites `S` to `|S⟩`. -/
def embed : Fock (Fin N) →ₗ[ℂ] State N where
  toFun v s := (basis (Fin N)).repr v (occ s) * linkAmp (occ s) s
  map_add' v w := funext fun s ↦ by simp [add_mul]
  map_smul' r v := funext fun s ↦ by simp [mul_assoc]

omit [NeZero N] in
theorem embed_apply (v : Fock (Fin N)) (s : Qubit N → Bool) :
    embed v s = (basis (Fin N)).repr v (occ s) * linkAmp (occ s) s :=
  rfl

omit [NeZero N] in
theorem embed_basis (S : Finset (Fin N)) (s : Qubit N → Bool) :
    embed (basis (Fin N) S) s = if occ s = S then linkAmp S s else 0 := by
  rw [embed_apply, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases h : occ s = S
  · simp [h]
  · simp [h, Ne.symm h]

omit [NeZero N] in
/-- The map to the qubits is injective. -/
theorem eq_zero_of_embed {v : Fock (Fin N)} (hv : embed v = 0) : v = 0 := by
  refine (basis (Fin N)).ext_elem fun S ↦ ?_
  have h := congrFun hv (Sum.elim (fun n ↦ decide (n ∈ S)) fun _ ↦ false)
  have h1 : occ (Sum.elim (fun n ↦ decide (n ∈ S)) fun _ : Fin N ↦ false) = S := by
    ext n
    simp [mem_occ]
  rw [embed_apply, h1] at h
  have h2 : linkAmp S (Sum.elim (fun n ↦ decide (n ∈ S)) fun _ : Fin N ↦ false) ≠ 0 := by
    have h3 : (√2 : ℂ) ≠ 0 := by simp
    simp [linkAmp, linkWave]
  simpa using (mul_eq_zero.1 h).resolve_right h2

/-- The amplitudes of the hopping terms. -/
theorem hopOn_apply (h2 : 2 ≤ N) (A : Finset (Fin N)) (f : State N) (s : Qubit N → Bool) :
    hopOn N A f s = ∑ n ∈ A, if (s (Sum.inl n) = s (Sum.inl (n + 1))) then 0 else
      (if s (Sum.inr n) then -1 else 1) * f (flip (Sum.inl (n + 1)) (flip (Sum.inl n) s)) := by
  rw [hopOn, LinearMap.smul_apply, LinearMap.sum_apply, Pi.smul_apply, Finset.sum_apply,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hn : (Sum.inl (n + 1) : Qubit N) ≠ Sum.inl n := fun h ↦
    val_ne_add_one h2 n (Sum.inl_injective h).symm
  simp only [LinearMap.add_apply, mul_apply_eq_comp, Pi.add_apply, pauliX, pauliY, pauliZ,
    LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
  have h3 : flip (Sum.inl n) s (Sum.inl (n + 1)) = s (Sum.inl (n + 1)) :=
    Function.update_of_ne hn _ _
  have h4 : flip (Sum.inl n) s (Sum.inr n) = s (Sum.inr n) :=
    Function.update_of_ne (by simp) _ _
  rw [h3, h4]
  generalize f _ = z
  cases s (Sum.inl n) <;> cases s (Sum.inl (n + 1)) <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;> split_ifs <;> ring_nf <;>
    simp only [Complex.I_sq] <;> ring

theorem occ_flip_flip (h2 : 2 ≤ N) (n : Fin N) (s : Qubit N → Bool) :
    occ (flip (Sum.inl (n + 1)) (flip (Sum.inl n) s)) = move n (occ s) := by
  have hn := val_ne_add_one h2 n
  ext k
  rw [mem_occ, move, Finset.mem_symmDiff, mem_occ, Finset.mem_insert, Finset.mem_singleton]
  by_cases h3 : k = n + 1
  · subst h3
    simp [flip, hn.symm]
  · by_cases h4 : k = n
    · subst h4
      simp [flip, Function.update_apply, hn]
    · simp [flip, Function.update_apply, h3, h4]

omit [NeZero N] in
theorem linkAmp_flip_flip (S : Finset (Fin N)) (n m : Fin N) (s : Qubit N → Bool) :
    linkAmp S (flip (Sum.inl m) (flip (Sum.inl n) s)) = linkAmp S s := by
  simp [linkAmp, linkWave, flip, Function.update_apply]

theorem move_move (n : Fin N) (S : Finset (Fin N)) : move n (move n S) = S := by
  rw [move, move, symmDiff_assoc, symmDiff_self, Finset.bot_eq_empty, ← Finset.bot_eq_empty,
    symmDiff_bot]

/-- **The hopping term on the states `|S⟩`**: a particle moves across every bond with one occupied
end, without signs. -/
theorem hop_embed_basis (h2 : 2 ≤ N) (S : Finset (Fin N)) :
    hop N (embed (basis (Fin N) S)) =
      embed (∑ n : Fin N, if (n ∈ S ↔ n + 1 ∈ S) then 0 else basis (Fin N) (move n S)) := by
  funext s
  rw [hop, hopOn_apply h2, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hn := val_ne_add_one h2 n
  rw [embed_basis, occ_flip_flip h2, linkAmp_flip_flip]
  by_cases h : occ s = move n S
  · have h3 : move n (occ s) = S := by rw [h, move_move]
    have h4 : (s (Sum.inl n) = s (Sum.inl (n + 1))) ↔ (n ∈ S ↔ n + 1 ∈ S) := by
      rw [← Bool.coe_iff_coe, ← mem_occ, ← mem_occ, h]
      simp [move, Finset.mem_symmDiff, hn, hn.symm]
      tauto
    rw [ite_eq_left h3]
    simp only [h4]
    split_ifs with h5
    · simp
    · rw [embed_basis, ite_eq_left h, linkAmp_move h2]
      simp_all
    · rw [embed_basis, ite_eq_left h, linkAmp_move h2]
      simp_all
  · have h3 : move n (occ s) ≠ S := fun h3 ↦ h (by rw [← h3, move_move])
    rw [ite_eq_right h3, mul_zero, ite_self]
    split_ifs
    · simp
    · rw [embed_basis, ite_eq_right h]

end LGT.Z2Ring
