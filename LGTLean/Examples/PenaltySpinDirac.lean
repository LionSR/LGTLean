/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PenaltySpinFermion
import LGTLean.Reduction.GaussPenaltyCorners

/-!
# Two-component fermions with Dirac hopping on the torus, from a Gauss-law penalty

On the square torus with even sides `L ≥ 4` every vertex `n` carries two fermionic modes
`ψ_n = (c_n, d_n)` and every link a spin `l = N/2`. The hopping is
`i η Σ_{n,k} (ψ†_n σ_k ψ_{n+k} - h.c.)`, and the Gauss law is
`G_n = Σ_{e ∋ n} L_z,e - (-1)^{n₁+n₂} Q_n` with `Q_n = ψ†_n ψ_n - 1`. The general theorems
`LGT.PenaltySpin.coe_effective_apply` and `LGT.PenaltySpin.abs_eigenvalues_sub_le` apply, and give
the minimal coupling

`H_D = -(i β η/λ) Σ_{n,k} (ψ†_n σ_k ψ_{n+k} L_{s,n}^k - h.c.)`, `s = (-1)^{n₁+n₂}`,

with the printed coefficient. The alternative primitive theory of the supplement, in terms of
`χ_n = σ_x^{n₁+n₂} ψ_n`, has the same effective Hamiltonian of second order.

Source: Zohar, Cirac and Reznik, arXiv:1208.4299, lines 85–146 and 348–380. The modes are ordered
arbitrarily, by an equivalence of `ZMod L × ZMod L × Fin 2` with a linearly ordered type.

## Main definitions

* `LGT.PenaltySpin.vertexSign` — `(-1)^{n₁+n₂}`.
* `LGT.PenaltySpin.bilinear` — `ψ†_v M ψ_w`; `LGT.PenaltySpin.diracHop` — `i η ψ†_n σ_k ψ_{n+k}`.

## Main results

* `LGT.PenaltySpin.isHop_diracRaise`, `LGT.PenaltySpin.sum_diracRaise`.
* `LGT.PenaltySpin.coe_diracEffective_apply`, `LGT.PenaltySpin.abs_eigenvalues_dirac_sub_le`.
-/

namespace LGT

namespace PenaltySpin

open PenaltyLinks

/-! ### The sign of a vertex -/

section Sign

variable {L : ℕ}

/-- The sign `(-1)^{n₁+n₂}` of a vertex. -/
def vertexSign (v : ZMod L × ZMod L) : ℤˣ :=
  (-1) ^ (v.1.val + v.2.val)

theorem neg_one_pow_val_add_one [NeZero L] (hL : Even L) (x : ZMod L) :
    (-1 : ℤˣ) ^ (x + 1).val = -(-1) ^ x.val := by
  have h1 : ∀ m : ℕ, (-1 : ℤˣ) ^ (m % L) = (-1) ^ m := fun m ↦ by
    conv_rhs => rw [← Nat.div_add_mod m L, pow_add, pow_mul, hL.neg_one_pow, one_pow, one_mul]
  have h2 : 1 < L := by
    obtain ⟨m, hm⟩ := hL
    have := NeZero.ne L
    omega
  rw [ZMod.val_add, h1, pow_add, ZMod.val_one'' (by omega), pow_one, mul_neg_one]

/-- **The signs alternate** on the torus with even sides. -/
theorem vertexSign_dst [NeZero L] (hL : Even L) (e : (ZMod L × ZMod L) × Bool) :
    vertexSign ((squareTorus L).dst e) = -vertexSign ((squareTorus L).src e) := by
  obtain ⟨v, _ | _⟩ := e
  · change (-1 : ℤˣ) ^ ((v.1 + 1).val + v.2.val) = _
    rw [pow_add, neg_one_pow_val_add_one hL, neg_mul, ← pow_add]
    rfl
  · change (-1 : ℤˣ) ^ (v.1.val + (v.2 + 1).val) = _
    rw [pow_add, neg_one_pow_val_add_one hL, mul_neg, ← pow_add]
    rfl

end Sign

/-! ### Bilinears of the spinors -/

variable {n V : Type*} [Fintype n] [LinearOrder n] [DecidableEq V]

/-- **`ψ†_v M ψ_w`** for the modes `ψ_{v,α}`, in the occupation basis. -/
noncomputable def bilinear (ι : n ≃ V × Fin 2) (v w : V) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Finset n) (Finset n) ℂ :=
  fermionHop fun a b ↦ if (ι a).1 = v ∧ (ι b).1 = w then M (ι a).2 (ι b).2 else 0

omit [DecidableEq V] in
/-- A sum over the modes that vanishes off the vertex `u`. -/
theorem sum_modes {M : Type*} [AddCommMonoid M] (ι : n ≃ V × Fin 2) (u : V) {F : n → M}
    (hF : ∀ a, (ι a).1 ≠ u → F a = 0) : ∑ a, F a = ∑ α, F (ι.symm (u, α)) := by
  rw [← Finset.sum_image (f := F) (g := fun α ↦ ι.symm (u, α))
    (s := Finset.univ) (fun α _ β _ h ↦ (Prod.ext_iff.mp (ι.symm.injective h)).2)]
  refine (Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ hF a fun h ↦ ha ?_).symm
  exact Finset.mem_image.mpr ⟨(ι a).2, Finset.mem_univ _, by rw [← h, Prod.mk.eta,
    Equiv.symm_apply_apply]⟩

/-- `ψ†_v M ψ_w = Σ_{αβ} M_{αβ} ψ†_{v,α} ψ_{w,β}`. -/
theorem bilinear_eq (ι : n ≃ V × Fin 2) (v w : V) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    bilinear ι v w M = ∑ α, ∑ β, M α β •
      ((annihilation (ι.symm (v, α))).conjTranspose * annihilation (ι.symm (w, β))) := by
  rw [bilinear, fermionHop, sum_modes ι v]
  · refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [sum_modes ι w]
    · simp
    · exact fun b hb ↦ by simp [hb]
  · exact fun a ha ↦ by simp [ha]

/-- `(ψ†_v M ψ_w)† = ψ†_w M† ψ_v`. -/
theorem conjTranspose_bilinear (ι : n ≃ V × Fin 2) (v w : V) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (bilinear ι v w M).conjTranspose = bilinear ι w v M.conjTranspose := by
  rw [bilinear_eq, bilinear_eq, Finset.sum_comm]
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_apply]

theorem bilinear_smul (ι : n ≃ V × Fin 2) (v w : V) (z : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    bilinear ι v w (z • M) = z • bilinear ι v w M := by
  simp only [bilinear_eq, Matrix.smul_apply, smul_assoc, Finset.smul_sum]

/-- The Pauli matrices `σ₁` and `σ₂`, for the two directions of the links. -/
def sigma : Bool → Matrix (Fin 2) (Fin 2) ℂ
  | false => !![0, 1; 1, 0]
  | true => !![0, -Complex.I; Complex.I, 0]

theorem conjTranspose_sigma (k : Bool) : (sigma k).conjTranspose = sigma k := by
  ext i j
  cases k <;> fin_cases i <;> fin_cases j <;> simp [sigma]

variable {L : ℕ}

/-- **The Dirac hopping** `i η ψ†_n σ_k ψ_{n+k}`. Source: arXiv:1208.4299, equation `Hpf1`. -/
noncomputable def diracHop (ι : n ≃ (ZMod L × ZMod L) × Fin 2) (η : ℝ)
    (e : (ZMod L × ZMod L) × Bool) : Matrix (Finset n) (Finset n) ℂ :=
  (Complex.I * η) • bilinear ι ((squareTorus L).src e) ((squareTorus L).dst e) (sigma e.2)

/-- The part of the hopping that raises the Gauss law with `L₊`: the hop from the end with sign
`1` to the end with sign `-1`. -/
noncomputable def diracRaise (ι : n ≃ (ZMod L × ZMod L) × Fin 2) (η : ℝ)
    (e : (ZMod L × ZMod L) × Bool) : Matrix (Finset n) (Finset n) ℂ :=
  if vertexSign ((squareTorus L).src e) = 1 then (diracHop ι η e).conjTranspose
    else diracHop ι η e

/-- `Y + Y† = i η (ψ†_n σ_k ψ_{n+k} - h.c.)`. -/
theorem diracRaise_add (ι : n ≃ (ZMod L × ZMod L) × Fin 2) (η : ℝ)
    (e : (ZMod L × ZMod L) × Bool) :
    diracRaise ι η e + (diracRaise ι η e).conjTranspose =
      (Complex.I * η) • (bilinear ι ((squareTorus L).src e) ((squareTorus L).dst e) (sigma e.2) -
        (bilinear ι ((squareTorus L).src e) ((squareTorus L).dst e)
          (sigma e.2)).conjTranspose) := by
  have h1 : diracHop ι η e + (diracHop ι η e).conjTranspose =
      (Complex.I * η) • (bilinear ι ((squareTorus L).src e) ((squareTorus L).dst e) (sigma e.2) -
        (bilinear ι ((squareTorus L).src e) ((squareTorus L).dst e)
          (sigma e.2)).conjTranspose) := by
    rw [diracHop, Matrix.conjTranspose_smul]
    simp only [star_mul', RCLike.star_def, Complex.conj_I, Complex.conj_ofReal, smul_sub]
    module
  rw [diracRaise]
  split_ifs
  · rw [Matrix.conjTranspose_conjTranspose, add_comm, h1]
  · exact h1

/-- The integers of the charge: `(-1)^{n₁+n₂} Q_n` plus the shift `2N = Σ_{e ∋ n} N/2`. -/
def diracShift (N : ℕ) (v : ZMod L × ZMod L) : ℤ :=
  2 * N - vertexSign v

/-- The coefficients of the adjoint of `LGT.PenaltySpin.diracRaise`. -/
noncomputable def lowerCoeff (ι : n ≃ (ZMod L × ZMod L) × Fin 2) (η : ℝ)
    (e : (ZMod L × ZMod L) × Bool) (a b : n) : ℂ :=
  if vertexSign ((squareTorus L).src e) = 1 then
    if (ι a).1 = (squareTorus L).src e ∧ (ι b).1 = (squareTorus L).dst e then
      Complex.I * η * sigma e.2 (ι a).2 (ι b).2 else 0
  else
    if (ι a).1 = (squareTorus L).dst e ∧ (ι b).1 = (squareTorus L).src e then
      -(Complex.I * η) * sigma e.2 (ι a).2 (ι b).2 else 0

theorem fermionHop_lowerCoeff (ι : n ≃ (ZMod L × ZMod L) × Fin 2) (η : ℝ)
    (e : (ZMod L × ZMod L) × Bool) :
    fermionHop (lowerCoeff ι η e) = if vertexSign ((squareTorus L).src e) = 1 then diracHop ι η e
      else (-(Complex.I * η)) •
        bilinear ι ((squareTorus L).dst e) ((squareTorus L).src e) (sigma e.2) := by
  have h1 : ∀ v w z (M : Matrix (Fin 2) (Fin 2) ℂ), z • bilinear ι v w M =
      fermionHop fun a b ↦ if (ι a).1 = v ∧ (ι b).1 = w then z * M (ι a).2 (ι b).2 else 0 := by
    intro v w z M
    rw [← bilinear_smul]
    rfl
  unfold lowerCoeff
  split_ifs
  · rw [diracHop, h1]
  · rw [h1]

/-- `Y_e` is the adjoint of a sum of hops. -/
theorem diracRaise_eq (ι : n ≃ (ZMod L × ZMod L) × Fin 2) (η : ℝ) :
    diracRaise ι η = fun e ↦ (fermionHop (lowerCoeff ι η e)).conjTranspose := by
  funext e
  rw [fermionHop_lowerCoeff, diracRaise]
  split_ifs with h
  · rfl
  · rw [diracHop, Matrix.conjTranspose_smul, conjTranspose_bilinear, conjTranspose_sigma,
      star_neg, star_mul', Complex.star_def, Complex.conj_I,
      Complex.conj_ofReal, neg_mul, neg_neg]

/-- **The Dirac hopping satisfies the hypothesis on the hops of the matter.** -/
theorem isHop_diracRaise [NeZero L] (hL : Even L) (ι : n ≃ (ZMod L × ZMod L) × Fin 2) (η : ℝ)
    (q : ZMod L × ZMod L → ℤ) :
    IsHop (squareTorus L) (fermionCharge (fun a ↦ (ι a).1) (fun v ↦ vertexSign v) q)
      (diracRaise ι η) := by
  rw [diracRaise_eq]
  refine isHop_fermionHop fun e a b hab ↦ ?_
  have hs := vertexSign_dst hL e
  unfold lowerCoeff at hab
  rcases Int.units_eq_one_or (vertexSign ((squareTorus L).src e)) with h | h
  · rw [ite_eq_left h] at hab
    obtain ⟨h2, h3⟩ := (ite_ne_right_iff.mp hab).1
    rw [h] at hs
    exact ⟨by rw [h2, h]; rfl, by rw [h3, hs]; rfl, by rw [h2, h3]⟩
  · have h0 : ¬(vertexSign ((squareTorus L).src e)) = 1 := by rw [h]; decide
    rw [ite_eq_right h0] at hab
    obtain ⟨h2, h3⟩ := (ite_ne_right_iff.mp hab).1
    rw [h, neg_neg] at hs
    exact ⟨by rw [h2, hs]; rfl, by rw [h3, h]; rfl, by rw [h2, h3, Sym2.eq_swap]⟩

/-- `‖Y_e‖ ≤ 2 |η|`. -/
theorem norm_diracRaise_le (ι : n ≃ (ZMod L × ZMod L) × Fin 2) (η : ℝ)
    (e : (ZMod L × ZMod L) × Bool) (z : EuclideanSpace ℂ (Finset n)) :
    ‖Matrix.toEuclideanLin (diracRaise ι η e) z‖ ≤ 2 * |η| * ‖z‖ := by
  have h1 : ∀ v w (y : ℂ), ‖y‖ = |η| → ∑ a, ∑ b, ‖(if (ι a).1 = v ∧ (ι b).1 = w then
      y * sigma e.2 (ι a).2 (ι b).2 else 0 : ℂ)‖ = 2 * |η| := by
    intro v w y hy
    have h3 : ∀ a, ∑ b, ‖(if (ι a).1 = v ∧ (ι b).1 = w then
        y * sigma e.2 (ι a).2 (ι b).2 else 0 : ℂ)‖ =
          if (ι a).1 = v then ∑ β, ‖y * sigma e.2 (ι a).2 β‖ else 0 := fun a ↦ by
      rw [sum_modes ι w fun b hb ↦ by simp [hb]]
      by_cases ha : (ι a).1 = v <;> simp [ha]
    simp only [h3]
    rw [sum_modes ι v fun a ha ↦ by simp [ha]]
    cases e.2 <;> simp [Fin.sum_univ_two, sigma, hy] <;> ring
  have h2 : ∑ a, ∑ b, ‖lowerCoeff ι η e a b‖ = 2 * |η| := by
    unfold lowerCoeff
    split_ifs
    · exact h1 _ _ _ (by simp)
    · exact h1 _ _ _ (by simp)
  rw [diracRaise_eq, ← h2]
  exact norm_conjTranspose_fermionHop_le _ z

/-! ### The effective Hamiltonian -/

section Matter

variable {E K : Type*} [Fintype E] [DecidableEq E] [Fintype K] [DecidableEq K] (N : E → ℕ)

theorem matter_smul (z : ℂ) (T : Matrix K K ℂ) : matter N (z • T) = z • matter N T := by
  ext x c
  rw [LinearMap.smul_apply, PiLp.smul_apply, matter, matter, Compression.compress_apply,
    Compression.compress_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [onMatter_single_apply, onMatter_single_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem matter_add (T T' : Matrix K K ℂ) : matter N (T + T') = matter N T + matter N T' := by
  ext x c
  rw [LinearMap.add_apply, PiLp.add_apply, matter, matter, matter, Compression.compress_apply,
    Compression.compress_apply, Compression.compress_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [onMatter_single_apply, onMatter_single_apply, onMatter_single_apply, Matrix.add_apply]
  ring

end Matter

variable [NeZero L] (N : ℕ) (ι : n ≃ (ZMod L × ZMod L) × Fin 2)

/-- The states of the spins `l = N/2` on the links of the torus and of the fermions. -/
abbrev DiracSpace (L : ℕ) [NeZero L] (n : Type*) [Fintype n] [LinearOrder n] (N : ℕ) : Type _ :=
  Space (fun _ : (ZMod L × ZMod L) × Bool ↦ N) (Finset n)

/-- The operator `ψ†_n σ_k ψ_{n+k}` of the link `(n, k)`. -/
noncomputable def current (e : (ZMod L × ZMod L) × Bool) : Module.End ℂ (DiracSpace L n N) :=
  matter _ (bilinear ι ((squareTorus L).src e) ((squareTorus L).dst e) (sigma e.2))

/-- The adjoint `ψ†_{n+k} σ_k ψ_n`. -/
noncomputable def currentAdj (e : (ZMod L × ZMod L) × Bool) : Module.End ℂ (DiracSpace L n N) :=
  matter _ (bilinear ι ((squareTorus L).src e) ((squareTorus L).dst e) (sigma e.2)).conjTranspose

/-- The operator `L_s` of a link, `s = ±1`. -/
noncomputable def Ls (s : ℤˣ) (e : (ZMod L × ZMod L) × Bool) : Module.End ℂ (DiracSpace L n N) :=
  if s = 1 then Lp _ e else Lm _ e

/-- **The primitive Hamiltonian without the diagonal terms** is the perturbation: the exchange,
the field `2 β L_x` and the Dirac hopping. Source: arXiv:1208.4299, equations `Hpb1` and `Hpf1`. -/
theorem perturbation_dirac (Ω β η : ℝ) :
    perturbation (fun _ : (ZMod L × ZMod L) × Bool ↦ N) squareLink Ω β (diracRaise ι η) =
      (Ω : ℂ) • ∑ p, ∑ i, (Lx _ (squareLink p i) * Lx _ (squareLink p (i + 1)) +
        Ly _ (squareLink p i) * Ly _ (squareLink p (i + 1))) +
      ∑ e, (2 * β : ℂ) • Lx _ e +
        (Complex.I * η) • ∑ e, (current N ι e - currentAdj N ι e) := by
  have h1 : ∀ e, matter (fun _ : (ZMod L × ZMod L) × Bool ↦ N) (diracRaise ι η e) +
      matter _ (diracRaise ι η e).conjTranspose =
        (Complex.I * η) • (current N ι e - currentAdj N ι e) := fun e ↦ by
    rw [← matter_add, diracRaise_add, matter_smul, sub_eq_add_neg, ← neg_one_smul ℂ, matter_add,
      matter_smul, neg_one_smul, ← sub_eq_add_neg]
    rfl
  rw [perturbation, add_assoc]
  refine congrArg _ ?_
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ ↦ congrArg _ (h1 e)

/-- The charges of the fermions: `(-1)^{n₁+n₂} Q_n + 2N`. -/
def diracCharge (k : Finset n) : ZMod L × ZMod L → ℤ :=
  fermionCharge (fun a ↦ (ι a).1) (fun v ↦ vertexSign v) (diracShift N) k

omit [NeZero L] [Fintype n] in
/-- `Q_n = ψ†_n ψ_n - 1` with `ψ†_n ψ_n = N_C + N_D`. -/
theorem diracCharge_eq [Finite n] (k : Finset n) (v : ZMod L × ZMod L) :
    diracCharge N ι k v = vertexSign v *
      (∑ α, (if ι.symm (v, α) ∈ k then 1 else 0) - 1) + 2 * N := by
  have := Fintype.ofFinite n
  have h1 : ∑ a ∈ k, (if (ι a).1 = v then (1 : ℤ) else 0) =
      ∑ α, (if ι.symm (v, α) ∈ k then 1 else 0) := by
    have h2 : ∑ a ∈ k, (if (ι a).1 = v then (1 : ℤ) else 0) =
        ∑ a, if a ∈ k then (if (ι a).1 = v then (1 : ℤ) else 0) else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [h2, sum_modes ι v fun a ha ↦ by simp [ha]]
    simp
  rw [diracCharge, fermionCharge, h1, diracShift]
  ring

/-- `c†_a c_a` is the number of the mode `a`. -/
theorem conjTranspose_mul_annihilation (a : n) :
    (annihilation a).conjTranspose * annihilation a =
      Matrix.diagonal fun k : Finset n ↦ if a ∈ k then 1 else 0 := by
  rw [conjTranspose_annihilation, annihilation, ← LinearMap.toMatrix_mul]
  ext k k'
  rw [LinearMap.toMatrix_apply, mul_apply_eq_comp, Matrix.diagonal_apply]
  by_cases h : a ∈ k'
  · rw [FermionFock.c_basis_of_mem h, map_smul,
      FermionFock.cdag_basis_of_notMem (Finset.notMem_erase a k'), smul_smul,
      FermionFock.insertSign_mul_self (Finset.notMem_erase a k'), one_smul,
      Finset.insert_erase h, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hk : k = k'
    · subst hk
      simp [h]
    · simp [hk, Ne.symm hk]
  · rw [FermionFock.c_basis_of_notMem h, map_zero, map_zero, Finsupp.zero_apply]
    by_cases hk : k = k'
    · subst hk
      simp [h]
    · simp [hk]

/-- The number of the mode `a` on the states of the links and the fermions. -/
theorem matter_number_apply (a : n) (x : DiracSpace L n N)
    (c : configs (fun _ : (ZMod L × ZMod L) × Bool ↦ N) (Finset n)) :
    matter _ ((annihilation a).conjTranspose * annihilation a) x c =
      (if a ∈ c.val.2 then 1 else 0) * x c := by
  rw [conjTranspose_mul_annihilation, matter, Compression.compress_apply,
    Finset.sum_eq_single c]
  · rw [onMatter_single_apply, Matrix.diagonal_apply_eq, Finsupp.single_eq_same, mul_one]
  · intro d _ hd
    rw [onMatter_single_apply, Matrix.diagonal_apply, Finsupp.single_apply]
    by_cases h2 : c.val.2 = d.val.2 <;> by_cases h3 : d.val.1 = c.val.1
    · exact absurd (Subtype.ext (Prod.ext h3 h2.symm)) hd
    · simp [Ne.symm h3]
    · simp [h2]
    · simp [h2]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- **The Gauss law of the source**, `G_n = Σ_{e ∋ n} L_z,e - (-1)^{n₁+n₂} Q_n`.
Source: arXiv:1208.4299, lines 119–121. -/
theorem gaussSpin_dirac (v : ZMod L × ZMod L) :
    gaussSpin (fun _ ↦ N) (squareTorus L) (diracCharge N ι) v =
      ∑ e, ends (squareTorus L) e v • Lz _ e -
        ((vertexSign v : ℤ) : ℂ) • (∑ α, matter _ ((annihilation (ι.symm (v, α))).conjTranspose *
          annihilation (ι.symm (v, α))) - 1) := by
  rw [gaussSpin_eq]
  congr 1
  ext x c
  rw [Compression.compress_diagEnd_apply, LinearMap.smul_apply, PiLp.smul_apply,
    LinearMap.sub_apply, PiLp.sub_apply, LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
    one_apply_eq_self, smul_eq_mul]
  simp only [matter_number_apply, ← Finset.sum_mul]
  have h4 := (isSquareLattice_squareTorus (L := L)).sum_ends v
  rw [diracCharge_eq, h4]
  push_cast
  ring

/-- **The minimal coupling of Dirac fermions from a Gauss-law penalty.** On the torus with even
sides `L ≥ 4` and spins `l = N/2` on the links, the effective Hamiltonian of second order is,
on the gauge-invariant states,

`D - Ω²/(2λ) Σ_p (L₊L₋L₊L₋ + h.c.)_p - Ω²/(8λ) Σ_p Σ_i (L₊L₋ ⊗ L₋L₊ + L₋L₊ ⊗ L₊L₋)_{p,i}
  - (i β η/λ) Σ_{n,k} (ψ†_n σ_k ψ_{n+k} L_s - ψ†_{n+k} σ_k ψ_n L_{-s})
  - Σ_e (β²/(2λ) {L₊, L₋} + (2λ)⁻¹ {Y, Y†})_e`, with `s = (-1)^{n₁+n₂}`.

The third term is the printed `H_D`. Source: arXiv:1208.4299, lines 137–146 and 380–395. -/
theorem coe_diracEffective_apply (hL : Even L) (h3 : 3 ≤ L)
    (f : ((ZMod L × ZMod L) × Bool → ℕ) × Finset n → ℝ) (Ω β η l : ℝ)
    (φ : GaussPenaltyBound.gaugeInvariant (gaussSpin (fun _ ↦ N) (squareTorus L)
      (diracCharge N ι))) :
    (effective (fun _ ↦ N) (squareTorus L) squareLink (diracCharge N ι) f Ω β (diracRaise ι η) l φ :
        DiracSpace L n N) =
      energy _ f φ - (Ω ^ 2 / (2 * l) : ℂ) • ∑ p, plaquette (Lp _) (Lm _) squareLink p φ -
        (Ω ^ 2 / (8 * l) : ℂ) • ∑ p, ∑ i, cornerDiagonal (Lp _) (Lm _) squareLink p i φ -
        (Complex.I * β * η / l : ℂ) • ∑ e,
          (current N ι e * Ls N (vertexSign ((squareTorus L).src e)) e -
            currentAdj N ι e * Ls N (-vertexSign ((squareTorus L).src e)) e :
              Module.End ℂ (DiracSpace L n N)) φ -
        ∑ e, ((β ^ 2 / (2 * l) : ℂ) • (Lp _ e * Lm _ e + Lm _ e * Lp _ e) +
          (1 / (2 * l) : ℂ) • (matter _ (diracRaise ι η e) *
              matter _ (diracRaise ι η e).conjTranspose +
            matter _ (diracRaise ι η e).conjTranspose * matter _ (diracRaise ι η e)) :
              Module.End ℂ (DiracSpace L n N)) φ := by
  refine (coe_effective_apply (fun _ ↦ N) (isPlaquettes_squareTorus h3)
    (ends_squareTorus_injective h3) (isHop_diracRaise hL ι η (diracShift N)) f Ω β l φ).trans ?_
  have key : (∑ e, ((β ^ 2 / (2 * l) : ℂ) • (Lp _ e * Lm _ e + Lm _ e * Lp _ e) +
          (β / l : ℂ) • (Lp _ e * matter _ (diracRaise ι η e).conjTranspose +
            Lm _ e * matter _ (diracRaise ι η e)) +
          (1 / (2 * l) : ℂ) • (matter _ (diracRaise ι η e) *
              matter _ (diracRaise ι η e).conjTranspose +
            matter _ (diracRaise ι η e).conjTranspose * matter _ (diracRaise ι η e))) :
              Module.End ℂ (DiracSpace L n N)) =
      (Complex.I * β * η / l : ℂ) • ∑ e,
          (current N ι e * Ls N (vertexSign ((squareTorus L).src e)) e -
            currentAdj N ι e * Ls N (-vertexSign ((squareTorus L).src e)) e) +
        ∑ e, ((β ^ 2 / (2 * l) : ℂ) • (Lp _ e * Lm _ e + Lm _ e * Lp _ e) +
          (1 / (2 * l) : ℂ) • (matter _ (diracRaise ι η e) *
              matter _ (diracRaise ι η e).conjTranspose +
            matter _ (diracRaise ι η e).conjTranspose * matter _ (diracRaise ι η e))) := ?_
  · rw [key, LinearMap.add_apply, LinearMap.smul_apply, ← sub_sub, LinearMap.sum_apply,
      LinearMap.sum_apply]
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have h1 : (β / l : ℂ) • (Lp _ e * matter _ (diracRaise ι η e).conjTranspose +
      Lm _ e * matter _ (diracRaise ι η e)) =
      (Complex.I * β * η / l : ℂ) • (current N ι e * Ls N (vertexSign ((squareTorus L).src e)) e -
        currentAdj N ι e * Ls N (-vertexSign ((squareTorus L).src e)) e) := by
    have h2 : (diracHop ι η e).conjTranspose = (-(Complex.I * η)) • (bilinear ι
        ((squareTorus L).src e) ((squareTorus L).dst e) (sigma e.2)).conjTranspose := by
      rw [diracHop, Matrix.conjTranspose_smul, star_mul', Complex.star_def, Complex.conj_I,
        Complex.conj_ofReal, neg_mul]
    rcases Int.units_eq_one_or (vertexSign ((squareTorus L).src e)) with h | h
    · rw [diracRaise, ite_eq_left h, Matrix.conjTranspose_conjTranspose, h2, diracHop, matter_smul,
        matter_smul, h, Ls, ite_eq_left rfl, Ls, ite_eq_right (by decide), current, currentAdj,
        ← (commute_Lp_matter _ e _).eq, ← (commute_Lm_matter _ e _).eq]
      simp only [mul_smul_comm]
      module
    · rw [diracRaise, ite_eq_right (by rw [h]; decide), h2, diracHop, matter_smul,
        matter_smul, h, Ls, ite_eq_right (by decide), Ls, ite_eq_left (by decide), current,
        currentAdj, ← (commute_Lp_matter _ e _).eq, ← (commute_Lm_matter _ e _).eq]
      simp only [mul_smul_comm]
      module
  rw [h1]
  abel

/-! ### The low-energy spectrum -/

/-- The value of `Σ_n ψ†_n σ_z ψ_n = Σ_n (N_C - N_D)`. -/
def massValue (k : Finset n) : ℝ :=
  ∑ v, ((if ι.symm (v, 0) ∈ k then 1 else 0) - if ι.symm (v, 1) ∈ k then 1 else 0)

omit [Fintype n] in
theorem abs_massValue_le (k : Finset n) : |massValue ι k| ≤ L ^ 2 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _ : ZMod L × ZMod L, (1 : ℝ) :=
        Finset.sum_le_sum fun v _ ↦ by split_ifs <;> norm_num
    _ = L ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul, mul_one]
      push_cast
      ring

/-- The electric energy and the mass, with a constant that makes them nonnegative. -/
noncomputable def diracEnergy (μ M : ℝ) (c : ((ZMod L × ZMod L) × Bool → ℕ) × Finset n) : ℝ :=
  ∑ e, μ * ((c.1 e : ℝ) - N / 2) ^ 2 + (M * massValue ι c.2 + |M| * L ^ 2)

/-- `D = μ Σ L_z² + M Σ_n ψ†_n σ_z ψ_n + |M| L²`. Source: arXiv:1208.4299, equations `Hpb1` and
`Hpf1`. -/
theorem energy_dirac (μ M : ℝ) :
    energy (fun _ : (ZMod L × ZMod L) × Bool ↦ N) (diracEnergy N ι μ M) =
      (μ : ℂ) • ∑ e, Lz _ e ^ 2 +
        (M : ℂ) • ∑ v, matter _ (bilinear ι v v !![1, 0; 0, -1]) + (|M| * L ^ 2 : ℂ) • 1 := by
  have h1 : energy (fun _ : (ZMod L × ZMod L) × Bool ↦ N) (diracEnergy N ι μ M) =
      energy _ (fun c ↦ ∑ e, μ * ((c.1 e : ℝ) - N / 2) ^ 2) +
        energy _ fun c ↦ M * massValue ι c.2 + |M| * L ^ 2 := by
    ext x c
    simp only [energy, LinearMap.add_apply, PiLp.add_apply, Compression.compress_diagEnd_apply,
      diracEnergy]
    push_cast
    ring
  rw [h1, energy_electric _ fun _ ↦ μ, ← Finset.smul_sum, add_assoc]
  congr 1
  ext x c
  have h2 : ∀ v, bilinear ι v v !![1, 0; 0, -1] =
      (annihilation (ι.symm (v, 0))).conjTranspose * annihilation (ι.symm (v, 0)) +
        (-1 : ℂ) • ((annihilation (ι.symm (v, 1))).conjTranspose *
          annihilation (ι.symm (v, 1))) := fun v ↦ by
    rw [bilinear_eq]
    simp [Fin.sum_univ_two]
  simp only [energy, LinearMap.add_apply, PiLp.add_apply, Compression.compress_diagEnd_apply,
    LinearMap.smul_apply, PiLp.smul_apply, LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
    h2, matter_add, matter_smul, matter_number_apply, one_apply_eq_self, smul_eq_mul, massValue]
  push_cast
  rw [add_mul, mul_assoc, Finset.sum_mul]
  congr 2
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs <;> push_cast <;> ring

/-- The bound on the perturbation, `v = L² (|Ω| (N + 1)² + 2 |β| (N + 1) + 8 |η|)`. -/
theorem strength_dirac (Ω β η : ℝ) :
    strength (fun _ : (ZMod L × ZMod L) × Bool ↦ N) squareLink Ω β (fun _ ↦ 2 * |η|) =
      L ^ 2 * (|Ω| * (N + 1) ^ 2 + 2 * |β| * (N + 1) + 8 * |η|) := by
  simp only [strength, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- **The low-energy spectrum**, with multiplicity: the Hamiltonian
`λ Σ G_n² + μ Σ L_z² + 2 β Σ L_x + Ω Σ (L_x L_x' + L_y L_y') + i η Σ (ψ†_n σ_k ψ_{n+k} - h.c.) +
M Σ ψ†_n σ_z ψ_n + |M| L²` against the effective Hamiltonian of
`LGT.PenaltySpin.coe_diracEffective_apply`, with
`v = L² (|Ω| (N + 1)² + 2 |β| (N + 1) + 8 |η|)` and `4 v ≤ λ`. The error is that of
`LGT.PenaltySpin.abs_eigenvalues_sub_le`. Source: arXiv:1208.4299, lines 100–146. -/
theorem abs_eigenvalues_dirac_sub_le (hL : Even L) (h3 : 3 ≤ L) {μ : ℝ} (hμ0 : 0 ≤ μ)
    (M Ω β η : ℝ) {l v d : ℝ} (hl : 0 < l)
    (hv : v = L ^ 2 * (|Ω| * (N + 1) ^ 2 + 2 * |β| * (N + 1) + 8 * |η|)) (hvl : 4 * v ≤ l)
    (hd : d = 2 * L ^ 2 * (μ * (N / 2) ^ 2) + 2 * |M| * L ^ 2) {m m' : ℕ}
    (hm : Module.finrank ℂ (DiracSpace L n N) = m)
    (hm' : Module.finrank ℂ (GaussPenaltyBound.gaugeInvariant (gaussSpin (fun _ ↦ N)
      (squareTorus L) (diracCharge N ι))) = m') {i : Fin m} {j : Fin m'}
    (hij : (i : ℕ) = m - m' + j)
    (hμ : 2 * ((isSymmetric_effective (fun _ ↦ N) (Λ := squareTorus L) (Q := diracCharge N ι)
      (isPlaquettes_squareTorus h3).link_injective (diracEnergy N ι μ M) Ω β (diracRaise ι η)
      l).eigenvalues hm' j + v) ≤ l) :
    |(((GaussPenaltyBound.isSymmetric_penalty (isSymmetric_gaussSpin (fun _ ↦ N) (squareTorus L)
          (diracCharge N ι)) l).add (isSymmetric_energy (fun _ ↦ N) (diracEnergy N ι μ M))).add
          (isSymmetric_perturbation (fun _ ↦ N) (isPlaquettes_squareTorus h3).link_injective Ω β
            (diracRaise ι η))).eigenvalues hm i -
        (isSymmetric_effective (fun _ ↦ N) (isPlaquettes_squareTorus h3).link_injective
          (diracEnergy N ι μ M) Ω β (diracRaise ι η) l).eigenvalues hm' j| ≤
      2 * v ^ 3 / l ^ 2 + 2 * v ^ 2 / l ^ 2 *
        ((isSymmetric_effective (fun _ ↦ N) (Λ := squareTorus L) (Q := diracCharge N ι)
          (isPlaquettes_squareTorus h3).link_injective (diracEnergy N ι μ M) Ω β (diracRaise ι η)
          l).eigenvalues hm' j + v ^ 2 / l) + d * v ^ 2 / (4 * l ^ 2) := by
  rw [← strength_dirac] at hv
  subst hv
  refine abs_eigenvalues_sub_le (fun _ ↦ N) (isPlaquettes_squareTorus h3)
    (src_ne_dst_squareTorus h3) (isHop_diracRaise hL ι η (diracShift N)) hl
    (fun _ ↦ by positivity) (norm_diracRaise_le ι η) hvl
    (hd ▸ by positivity)
    (fun c hc ↦ ?_) hm hm' hij hμ
  have h4 := abs_le.mp (abs_massValue_le ι c.2)
  have h5 : |M * massValue ι c.2| ≤ |M| * L ^ 2 := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_massValue_le ι c.2) (abs_nonneg M)
  have h6 := abs_le.mp h5
  have h7 := electric_le (fun _ : (ZMod L × ZMod L) × Bool ↦ N) (μ := fun _ ↦ μ) (fun _ ↦ hμ0)
    ((mem_configs _).mp hc)
  have h8 : ∑ _e : (ZMod L × ZMod L) × Bool, μ * (N / 2 : ℝ) ^ 2 =
      2 * L ^ 2 * (μ * (N / 2) ^ 2) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, ZMod.card,
      Fintype.card_bool, nsmul_eq_mul]
    push_cast
    ring
  rw [h8] at h7
  have h9 : 0 ≤ ∑ e, μ * ((c.1 e : ℝ) - N / 2) ^ 2 :=
    Finset.sum_nonneg fun e _ ↦ by positivity
  rw [diracEnergy, hd]
  constructor <;> linarith

end PenaltySpin

end LGT
