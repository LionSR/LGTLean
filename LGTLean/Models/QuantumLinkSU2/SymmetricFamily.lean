/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.WilsonWeights
import LGTLean.Models.SU2Lattice.CutoffSpectrum
import LGTLean.Net.MultiplierFormBound

/-!
# The symmetric family of `SU(2)` quantum links

In the symmetric traceless representations of the link algebra `SO(5)` of the `SU(2)` quantum link
model, with highest weight `(n, 0)`, the states of a link are `|j m m'⟩` with `2j ≤ n`, as in the
Kogut–Susskind theory with a cutoff, and the link operators divided by `√(n (n + 3))` are the link
variables of the Kogut–Susskind theory with every matrix element between the spins `l/2` and
`(l + 1)/2` multiplied by

`√(1 - l (l + 3) / (n (n + 3)))`   (`LGT.QuantumLinkSU2.linkWeight`).

This file takes these matrix elements as the definition of the model
(`LGT.QuantumLinkSU2.symmetricCoupling`) and compares its Hamiltonian with that of the
Kogut–Susskind theory: for closed paths that use no link twice and have at most `L` links, with at
most `d` of them through every link, the quadratic forms differ by at most
`64 · 2^L d |β| / (g² n (n + 3))` times the electric energy
(`LGT.QuantumLinkSU2.abs_re_basisInner_symmetricHamiltonian_sub_le`).

That these matrix elements, times `√(n (n + 3))`, satisfy all relations of the link algebra of the
source is proved in `LGTLean/Models/QuantumLinkSU2/SymmetricRepresentation.lean`
(`LGT.QuantumLinkSU2.hasLinkRelations_symmetric`). The states `|j m m'⟩` with `2j ≤ n` span a space
of dimension `∑_{l ≤ n} (l + 1)²`, that of the representation `(n, 0)`; the classification of the
representations of `SO(5)` is not used.
-/

open ManyBody LGT.SU2Lattice LGT.SU2Lattice.Untruncated LGT.SU2Irreps
open scoped TensorProduct Matrix

noncomputable section

namespace LGT.QuantumLinkSU2

/-! ### The weights -/

/-- The factor of the matrix elements between the spins `l/2` and `(l+1)/2`. -/
def linkWeight (n l : ℕ) : ℝ := √(1 - (l * (l + 3) : ℝ) / (n * (n + 3)))

theorem linkWeight_nonneg (n l : ℕ) : 0 ≤ linkWeight n l := Real.sqrt_nonneg _

theorem linkWeight_le_one (n l : ℕ) : linkWeight n l ≤ 1 :=
  Real.sqrt_le_one.2 (sub_le_self _ (by positivity))

theorem one_sub_linkWeight_le (n l : ℕ) :
    1 - linkWeight n l ≤ (l * (l + 3) : ℝ) / (n * (n + 3)) := by
  have h : 1 - (l * (l + 3) : ℝ) / (n * (n + 3)) ≤ linkWeight n l := by
    rcases le_total 0 (1 - (l * (l + 3) : ℝ) / (n * (n + 3))) with h0 | h0
    · refine Real.le_sqrt_of_sq_le ?_
      have h1 : 1 - (l * (l + 3) : ℝ) / (n * (n + 3)) ≤ 1 := sub_le_self _ (by positivity)
      nlinarith
    · exact h0.trans (linkWeight_nonneg n l)
  linarith

/-- **The spins do not leave the range `2j ≤ n`.** -/
theorem linkWeight_eq_zero {n l : ℕ} (hn : 0 < n) (h : n ≤ l) : linkWeight n l = 0 := by
  refine Real.sqrt_eq_zero_of_nonpos (sub_nonpos.2 ?_)
  rw [le_div_iff₀ (by positivity), one_mul]
  gcongr

/-- `1 - ∏ w ≤ ∑ (1 - w)` for numbers between zero and one. -/
theorem one_sub_prod_le {α : Type*} (s : List α) (w : α → ℝ) (h0 : ∀ a, 0 ≤ w a)
    (h1 : ∀ a, w a ≤ 1) : 0 ≤ (s.map w).prod ∧ (s.map w).prod ≤ 1 ∧
      1 - (s.map w).prod ≤ (s.map fun a ↦ 1 - w a).sum := by
  induction s with
  | nil => simp
  | cons a s ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    refine ⟨mul_nonneg (h0 a) i1, (mul_le_mul (h1 a) i2 i1 zero_le_one).trans_eq (one_mul 1), ?_⟩
    nlinarith [h0 a, h1 a, mul_nonneg (sub_nonneg.2 (h1 a)) (sub_nonneg.2 i2)]

/-! ### The link -/

section Link

variable {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ} (hD : ∀ g, (D g).det = 1)

/-- **The link of the symmetric family**: the coupling of the Kogut–Susskind theory with the weights
`LGT.QuantumLinkSU2.linkWeight`. It is a gauge link for `SU(2) × SU(2)`. -/
def symmetricCoupling (n : ℕ) : RepBasis.Coupling (d := fun k : ℕ ↦ Fin (k + 1)) (irrep D) D :=
  (normCoupling D hD).restrict (fun _ _ ↦ True) fun J K ↦ (linkWeight n (min J K) : ℂ)

private theorem repr_weighted_blockOp (c : ℕ → ℕ → ℂ)
    (a : ∀ J K : ℕ, Matrix (Fin (K + 1)) (Fin (J + 1)) ℂ)
    (b : ∀ J K : ℕ, Matrix (Fin (J + 1)) (Fin (K + 1)) ℂ) (nbr : ℕ → Finset ℕ) (k j : LinkLabel) :
    linkBasis.repr (RepBasis.blockOp nbr (fun J K ↦ if True then c J K • a J K else 0)
      (fun J K ↦ if True then b J K else 0) (linkBasis k)) j =
      c k.1 j.1 * linkBasis.repr (RepBasis.blockOp nbr a b (linkBasis k)) j := by
  have h1 : RepBasis.blockOp nbr (fun J K ↦ if True then c J K • a J K else 0)
      (fun J K ↦ if True then b J K else 0) (linkBasis k) =
      RepBasis.electric (c k.1) (RepBasis.blockOp nbr a b (linkBasis k)) := by
    refine DFinsupp.ext fun K ↦ ?_
    rw [linkBasis_apply, RepBasis.electric_apply, RepBasis.blockOp_single_apply,
      RepBasis.blockOp_single_apply]
    split_ifs <;> simp [Matrix.smul_mul]
  have h2 : (RepBasis.electric (c k.1) : Module.End ℂ (RepBasis.Space fun k : ℕ ↦ Fin (k + 1))) =
      diagonalEnd linkBasis fun j ↦ c k.1 j.1 := linkBasis.ext fun j ↦ by
    rw [electric_linkBasis, diagonalEnd_basis]
  rw [h1, h2, repr_diagonalEnd]

theorem repr_symmetricCoupling_U (n : ℕ) (a a' : Fin 2) (k j : LinkLabel) :
    linkBasis.repr ((symmetricCoupling hD n).U a a' (linkBasis k)) j =
      (linkWeight n (min j.1 k.1) : ℂ) *
        linkBasis.repr ((normCoupling D hD).U a a' (linkBasis k)) j := by
  rw [min_comm]
  exact repr_weighted_blockOp (fun J K ↦ (linkWeight n (min J K) : ℂ)) _ _ _ k j

theorem repr_symmetricCoupling_Urev (n : ℕ) (a a' : Fin 2) (k j : LinkLabel) :
    linkBasis.repr ((symmetricCoupling hD n).Urev a a' (linkBasis k)) j =
      (linkWeight n (min j.1 k.1) : ℂ) *
        linkBasis.repr ((normCoupling D hD).Urev a a' (linkBasis k)) j := by
  rw [min_comm]
  exact repr_weighted_blockOp (fun J K ↦ (linkWeight n (min J K) : ℂ)) _ _ _ k j

/-- The reverse link operators are the adjoints of the link operators. -/
theorem isAdjoint_symmetricCoupling_U (n : ℕ) (a a' : Fin 2) :
    IsAdjoint linkBasis ((symmetricCoupling hD n).U a a')
      ((symmetricCoupling hD n).Urev a' a) := by
  have h := isAdjoint_U hD a a'
  rw [isAdjoint_iff] at h ⊢
  intro k l
  rw [repr_symmetricCoupling_U, repr_symmetricCoupling_Urev, star_mul', h, min_comm]
  simp

end Link

/-! ### The loops -/

section Loop

variable {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ} (hD : ∀ g, (D g).det = 1)
  {V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype P]
  {Λ : Lattice V E} (plaq : P → Σ x : V, Λ.Path x x) (g2 β : ℝ)
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  (matter : ∀ v, Matter D (Module.End ℂ (MM v)))
  {κM : V → Type*} (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))

/-- The labels that a loop through the links in `s` connects: on these links `2j` changes by
one. -/
private def Near (s : List E) (μ μ' : E → ℕ) : Prop :=
  (∀ e, e ∉ s → μ e = μ' e) ∧ ∀ e ∈ s, μ' e = μ e - 1 ∨ μ' e = μ e + 1

omit [DecidableEq E] [Fintype E] in
private theorem Near.symm {s : List E} {μ μ' : E → ℕ} (h : Near s μ μ') : Near s μ' μ :=
  ⟨fun e he ↦ (h.1 e he).symm, fun e he ↦ by have := h.2 e he; omega⟩

omit [DecidableEq E] [Fintype E] in
private theorem card_near_le (s : List E) (A : Finset (E → ℕ)) (μ : E → ℕ)
    [DecidablePred fun μ' ↦ Near s μ μ'] :
    (A.filter fun μ' ↦ Near s μ μ').card ≤ 2 ^ s.length := by
  classical
  have h : (A.filter fun μ' ↦ Near s μ μ').card ≤ (s.toFinset.powerset).card := by
    refine Finset.card_le_card_of_injOn (fun μ' ↦ s.toFinset.filter fun e ↦ μ' e = μ e + 1)
      (fun μ' _ ↦ Finset.mem_coe.2 (Finset.mem_powerset.2 (Finset.filter_subset _ _))) ?_
    intro μ₁ h₁ μ₂ h₂ h12
    have h₁ := (Finset.mem_filter.1 (Finset.mem_coe.1 h₁)).2
    have h₂ := (Finset.mem_filter.1 (Finset.mem_coe.1 h₂)).2
    funext e
    by_cases he : e ∈ s
    · have h3 := Finset.ext_iff.1 h12 e
      simp only [Finset.mem_filter, List.mem_toFinset, he, true_and] at h3
      have h4 := h₁.2 e he
      have h5 := h₂.2 e he
      omega
    · rw [← h₁.1 e he, ← h₂.1 e he]
  rw [Finset.card_powerset] at h
  exact h.trans (Nat.pow_le_pow_right two_pos (List.toFinset_card_le _))

/-- The bound for the weights of a loop through the links in `s`. -/
private def loss (n : ℕ) (s : List E) (μ : E → ℕ) : ℝ :=
  (s.map fun e ↦ (μ e * (μ e + 3) : ℝ) / (n * (n + 3))).sum

omit [DecidableEq E] [Fintype E] in
private theorem loss_nonneg (n : ℕ) (s : List E) (μ : E → ℕ) : 0 ≤ loss n s μ :=
  List.sum_nonneg fun x hx ↦ by
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
    positivity

omit [DecidableEq E] [Fintype E] in
private theorem abs_weight_sub_one_le (n : ℕ) (s : List E) (μ μ' : E → ℕ) :
    |(s.map fun e ↦ linkWeight n (min (μ e) (μ' e))).prod - 1| ≤ loss n s μ ∧
      |(s.map fun e ↦ linkWeight n (min (μ e) (μ' e))).prod - 1| ≤ loss n s μ' := by
  obtain ⟨-, h1, h2⟩ := one_sub_prod_le s (fun e ↦ linkWeight n (min (μ e) (μ' e)))
    (fun _ ↦ linkWeight_nonneg _ _) fun _ ↦ linkWeight_le_one _ _
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h1)]
  have key : ∀ ν : E → ℕ, (∀ e, min (μ e) (μ' e) ≤ ν e) →
      (s.map fun e ↦ 1 - linkWeight n (min (μ e) (μ' e))).sum ≤ loss n s ν := fun ν hν ↦
    List.sum_le_sum fun e _ ↦ (one_sub_linkWeight_le _ _).trans (by
      have : ((min (μ e) (μ' e) : ℕ) : ℝ) ≤ ν e := by exact_mod_cast hν e
      gcongr)
  exact ⟨h2.trans (key μ fun _ ↦ min_le_left _ _), h2.trans (key μ' fun _ ↦ min_le_right _ _)⟩

variable (Λ) in
/-- The system of the symmetric family. -/
abbrev symmetricSystem (n : ℕ) :=
  GaugeSystem.tensor Λ (fun _ : E ↦ (symmetricCoupling hD n).gaugeLink) matter

omit [Fintype V] [Fintype E] in
/-- **The form of a Wilson loop** of the symmetric family is close to that of the Kogut–Susskind
theory, for a loop that uses no link twice. -/
theorem abs_re_basisInner_wilsonLoop_sub_le [Finite V] [Finite E] (n : ℕ) {x : V} {p : Λ.Path x x}
    (hp : p.linkList.Nodup) (y : (⨂[ℂ] v, MM v) ⊗[ℂ]
      (⨂[ℂ] _ : E, RepBasis.Space fun k : ℕ ↦ Fin (k + 1))) :
    |(basisInner (productBasis bM fun _ : E ↦ linkBasis) y
        ((symmetricSystem hD Λ matter n).wilsonLoop p y)).re -
      (basisInner (productBasis bM fun _ : E ↦ linkBasis) y
        ((spinSystem hD Λ matter).wilsonLoop p y)).re| ≤
      2 * (2 ^ p.linkList.length : ℕ) *
        ((productBasis bM fun _ : E ↦ linkBasis).repr y).sum fun k z ↦
          (p.linkList.map fun e ↦
            ((k.2 e).1 * ((k.2 e).1 + 3) : ℝ) / (n * (n + 3))).sum * ‖z‖ ^ 2 := by
  classical
  have hU : ∀ (_ : E) (a a' : Fin 2) (k j : LinkLabel),
      linkBasis.repr ((normCoupling D hD).gaugeLink.U a a' (linkBasis k)) j ≠ 0 →
        j.1 = k.1 - 1 ∨ j.1 = k.1 + 1 := fun _ a a' k j h ↦ by
    simpa using fst_mem_of_repr_blockOp hD _ _ h
  have hU' : ∀ (_ : E) (a a' : Fin 2) (k j : LinkLabel),
      linkBasis.repr ((normCoupling D hD).gaugeLink.Urev a a' (linkBasis k)) j ≠ 0 →
        j.1 = k.1 - 1 ∨ j.1 = k.1 + 1 := fun _ a a' k j h ↦ by
    simpa using fst_mem_of_repr_blockOp hD _ _ h
  have h := abs_re_basisInner_multiplier_sub_le (b := productBasis bM fun _ : E ↦ linkBasis)
    (T := (spinSystem hD Λ matter).wilsonLoop p)
    (T' := (symmetricSystem hD Λ matter n).wilsonLoop p)
    (lab := fun k e ↦ (k.2 e).1) two_pos.le (isL2Bounded_wilsonLoop hD matter bM p)
    (s := fun μ μ' ↦ (p.linkList.map fun e ↦ linkWeight n (min (μ e) (μ' e))).prod)
    (fun k j ↦ ?_) (R := Near p.linkList) (fun _ _ ↦ Near.symm) (fun k j hj ↦ ?_)
    (r := 2 ^ p.linkList.length) (fun A μ ↦ card_near_le p.linkList A μ) (q := loss n p.linkList)
    (loss_nonneg n p.linkList)
    (fun μ μ' _ ↦ (abs_weight_sub_one_le n p.linkList μ μ').1)
    (fun μ μ' _ ↦ (abs_weight_sub_one_le n p.linkList μ μ').2) y
  · exact h
  · simp only [GaugeSystem.wilsonLoop, Matrix.trace, Matrix.diag, LinearMap.sum_apply, map_sum,
      Finsupp.finsetSum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have h1 := GaugeSystem.repr_wilsonLine_weighted (Λ := Λ) (bM := bM) (matter := matter)
      (bL := fun _ : E ↦ linkBasis) (link := fun _ ↦ (normCoupling D hD).gaugeLink)
      (link' := fun _ ↦ (symmetricCoupling hD n).gaugeLink) hU hU'
      (s := fun _ j k ↦ (linkWeight n (min j.1 k.1) : ℂ))
      (fun _ a a' k j ↦ repr_symmetricCoupling_U hD n a a' k j)
      (fun _ a a' k j ↦ repr_symmetricCoupling_Urev hD n a a' k j) p hp a a k j
    refine h1.trans ?_
    congr 1
    exact ((map_list_prod Complex.ofRealHom _).trans (by rw [List.map_map]; rfl)).symm
  · simp only [GaugeSystem.wilsonLoop, Matrix.trace, Matrix.diag, LinearMap.sum_apply, map_sum,
      Finsupp.finsetSum_apply] at hj
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
    obtain ⟨-, h2, h3⟩ := GaugeSystem.repr_wilsonLine_ne_zero (Λ := Λ) (bM := bM) (matter := matter)
      (bL := fun _ : E ↦ linkBasis) (link := fun _ ↦ (normCoupling D hD).gaugeLink) hU hU' p hp
      a a k j ha
    exact Near.symm ⟨fun e he ↦ congrArg Sigma.fst (h2 e he).symm, h3⟩

/-! ### The Hamiltonian -/

/-- **The Hamiltonian of the symmetric family of `SU(2)` quantum links**,
`(g²/2) ∑_e j_e (j_e + 1) + β ∑_p (Tr U_p + Tr U_p†)` with the link operators of the symmetric
family; for `β = 1/g²` and `g²/2` replaced by `2 g²` the Hamiltonian of arXiv:2602.23213v3,
`eq:KSH`, with the link operators divided by `√(n (n + 3))`. -/
def symmetricHamiltonian (n : ℕ) : Module.End ℂ
    ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, RepBasis.Space fun k : ℕ ↦ Fin (k + 1))) :=
  gaugeHamiltonian (symmetricCoupling hD n) Λ plaq g2 β matter

private theorem mul_add_three_le {g2 : ℝ} (hg : 0 < g2) (n : ℕ) (k : LinkLabel) :
    (k.1 * (k.1 + 3) : ℝ) / (n * (n + 3)) ≤ 16 / (g2 * (n * (n + 3))) * spinEnergy g2 k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h : 16 / (g2 * (n * (n + 3))) * spinEnergy g2 k =
      (2 * (k.1 * (k.1 + 2)) : ℝ) / (n * (n + 3)) := by
    unfold spinEnergy; field_simp; ring
  rw [h]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  nlinarith [sq_nonneg (k.1 : ℝ), (Nat.cast_nonneg k.1 : (0 : ℝ) ≤ k.1)]

omit [Fintype V] [DecidableEq V] in
private theorem sum_loss_le {g2 : ℝ} (hg : 0 < g2) (hplaq : ∀ p, (plaq p).2.linkList.Nodup) {d : ℕ}
    (hd : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.linkList).card ≤ d) (n : ℕ)
    (q : E → LinkLabel) :
    ∑ p, ((plaq p).2.linkList.map fun e ↦
      ((q e).1 * ((q e).1 + 3) : ℝ) / (n * (n + 3))).sum ≤
        d * (16 / (g2 * (n * (n + 3)))) * ∑ e, spinEnergy g2 (q e) := by
  set t : E → ℝ := fun e ↦ ((q e).1 * ((q e).1 + 3) : ℝ) / (n * (n + 3)) with ht
  have ht0 : ∀ e, 0 ≤ t e := fun e ↦ by rw [ht]; positivity
  have h1 : ∀ p, ((plaq p).2.linkList.map t).sum =
      ∑ e, if e ∈ (plaq p).2.linkList then t e else 0 := fun p ↦ by
      rw [← List.sum_toFinset _ (hplaq p), ← Finset.sum_filter]
      congr 1
      ext e; simp
  rw [Finset.sum_congr rfl fun p _ ↦ h1 p, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  exact mul_le_mul (by exact_mod_cast hd e) (mul_add_three_le hg n _) (ht0 e) (Nat.cast_nonneg d)

private theorem abs_form_smul_sub_le {κ M : Type*} [AddCommGroup M] [Module ℂ M]
    {b : Module.Basis κ ℂ M} {A A' B B' : Module.End ℂ M} {y : M} {c : ℝ} (β : ℝ)
    (h1 : |(basisInner b y (A' y)).re - (basisInner b y (A y)).re| ≤ c)
    (h2 : |(basisInner b y (B' y)).re - (basisInner b y (B y)).re| ≤ c) :
    |(basisInner b y (((β : ℂ) • (A' + B')) y)).re - (basisInner b y (((β : ℂ) • (A + B)) y)).re| ≤
      2 * |β| * c := by
  simp only [LinearMap.smul_apply, LinearMap.add_apply, map_smul, map_add, smul_eq_mul,
    Complex.re_ofReal_mul, Complex.add_re]
  rw [← mul_sub, abs_mul]
  have h4 := (abs_add_le _ _).trans (add_le_add h1 h2)
  calc _ ≤ |β| * (c + c) := by
        refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) h4) (abs_nonneg _)
        congr 1; ring
    _ = _ := by ring

private theorem form_add_sum_sub {κ M τ : Type*} [Fintype τ] [AddCommGroup M] [Module ℂ M]
    (b : Module.Basis κ ℂ M) {u u' x : M} {t t' : τ → M}
    (h : u = x + ∑ p, t p) (h' : u' = x + ∑ p, t' p) (y : M) :
    (basisInner b y u').re - (basisInner b y u).re =
      ∑ p, ((basisInner b y (t' p)).re - (basisInner b y (t p)).re) := by
  rw [h, h', map_add, map_add, Complex.add_re, Complex.add_re, map_sum, map_sum, Complex.re_sum,
    Complex.re_sum, Finset.sum_sub_distrib, add_sub_add_left_eq_sub]

omit [Fintype V] [Fintype E] in
private theorem abs_plaquette_sub_le [Finite V] [Finite E] {x : V} {p : Λ.Path x x}
    (hp : p.linkList.Nodup) {L : ℕ} (hL : p.linkList.length ≤ L) (n : ℕ) (y : (⨂[ℂ] v, MM v) ⊗[ℂ]
      (⨂[ℂ] _ : E, RepBasis.Space fun k : ℕ ↦ Fin (k + 1))) :
    |(basisInner (productBasis bM fun _ : E ↦ linkBasis) y
        (((β : ℂ) • ((symmetricSystem hD Λ matter n).wilsonLoop p +
          (symmetricSystem hD Λ matter n).wilsonLoop p.reverse)) y)).re -
      (basisInner (productBasis bM fun _ : E ↦ linkBasis) y
        (((β : ℂ) • ((spinSystem hD Λ matter).wilsonLoop p +
          (spinSystem hD Λ matter).wilsonLoop p.reverse)) y)).re| ≤
      2 * |β| * (2 * 2 ^ L *
        ((productBasis bM fun _ : E ↦ linkBasis).repr y).sum fun k z ↦
          (p.linkList.map fun e ↦
            ((k.2 e).1 * ((k.2 e).1 + 3) : ℝ) / (n * (n + 3))).sum * ‖z‖ ^ 2) := by
  have h1 := abs_re_basisInner_wilsonLoop_sub_le hD matter bM n hp y
  have h2 := abs_re_basisInner_wilsonLoop_sub_le hD matter bM n
    (p := p.reverse) (by rw [Lattice.Path.linkList_reverse]; exact List.nodup_reverse.2 hp) y
  simp only [Lattice.Path.linkList_reverse, List.map_reverse, List.sum_reverse,
    List.length_reverse] at h2
  have h3 : ∀ {F : ℝ}, 0 ≤ F → (2 : ℝ) * (2 ^ p.linkList.length : ℕ) * F ≤ 2 * 2 ^ L * F :=
    fun hF ↦ by
      refine mul_le_mul_of_nonneg_right ?_ hF
      push_cast
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hL) two_pos.le
  have hF0 : 0 ≤ ((productBasis bM fun _ : E ↦ linkBasis).repr y).sum fun k z ↦
      (p.linkList.map fun e ↦
        ((k.2 e).1 * ((k.2 e).1 + 3) : ℝ) / (n * (n + 3))).sum * ‖z‖ ^ 2 :=
    Finset.sum_nonneg fun k _ ↦
      mul_nonneg (loss_nonneg n p.linkList fun e ↦ (k.2 e).1) (sq_nonneg _)
  exact abs_form_smul_sub_le β (h1.trans (h3 hF0)) (h2.trans (h3 hF0))

omit [Fintype V] [DecidableEq V] in
private theorem sum_form_loss_le {g2 : ℝ} (hg : 0 < g2)
    (hplaq : ∀ p, (plaq p).2.linkList.Nodup) {d : ℕ}
    (hd : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.linkList).card ≤ d) (n : ℕ)
    (f : ((∀ v, κM v) × (E → LinkLabel)) →₀ ℂ) :
    ∑ p, (f.sum fun k z ↦ ((plaq p).2.linkList.map fun e ↦
      ((k.2 e).1 * ((k.2 e).1 + 3) : ℝ) / (n * (n + 3))).sum * ‖z‖ ^ 2) ≤
      d * (16 / (g2 * (n * (n + 3)))) *
        f.sum fun k z ↦ (∑ e, spinEnergy g2 (k.2 e)) * ‖z‖ ^ 2 := by
  simp only [Finsupp.sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [← Finset.sum_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (sum_loss_le plaq hg hplaq hd n k.2) (sq_nonneg _)

private theorem abs_sum_le_of_terms {τ : Type*} [Fintype τ] {t F : τ → ℝ} {β g2 m S : ℝ} {L d : ℕ}
    (h : ∀ p, |t p| ≤ 2 * |β| * (2 * 2 ^ L * F p)) (hF : ∑ p, F p ≤ d * (16 / (g2 * m)) * S) :
    |∑ p, t p| ≤ 64 * 2 ^ L * d * |β| / (g2 * m) * S := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun p _ ↦ h p).trans ?_)
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF
    (by positivity : (0 : ℝ) ≤ 2 * 2 ^ L)) (by positivity : 0 ≤ 2 * |β|)).trans (le_of_eq ?_)
  ring

omit [Fintype V] in
/-- The electric energy does not depend on the link operators. -/
private theorem electric_symmetric [Finite V] (n : ℕ)
    (A : E → Module.End ℂ (RepBasis.Space fun k : ℕ ↦ Fin (k + 1))) :
    (symmetricSystem hD Λ matter n).electric A = (spinSystem hD Λ matter).electric A := by
  simp only [GaugeSystem.electric]
  rfl

/-- The Hamiltonian applied to a state. -/
private theorem gaugeHamiltonian_apply
    (C : RepBasis.Coupling (d := fun k : ℕ ↦ Fin (k + 1)) (irrep D) D)
    (y : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, RepBasis.Space fun k : ℕ ↦ Fin (k + 1))) :
    gaugeHamiltonian C Λ plaq g2 β matter y =
      (GaugeSystem.tensor Λ (fun _ : E ↦ C.gaugeLink) matter).electric
          (fun _ ↦ RepBasis.electric (casimir (g2 : ℂ))) y +
        ∑ p, ((β : ℂ) • ((GaugeSystem.tensor Λ (fun _ : E ↦ C.gaugeLink) matter).wilsonLoop
          (plaq p).2 + (GaugeSystem.tensor Λ (fun _ : E ↦ C.gaugeLink) matter).wilsonLoop
            (plaq p).2.reverse)) y := by
  rw [gaugeHamiltonian_eq, LinearMap.add_apply, LinearMap.sum_apply]

/-- **The quadratic form of the symmetric family** differs from that of the Kogut–Susskind
Hamiltonian by at most `64 · 2^L d |β| / (g² n (n + 3))` times the electric energy. -/
theorem abs_re_basisInner_symmetricHamiltonian_sub_le {g2 : ℝ} (hg : 0 < g2)
    (hplaq : ∀ p, (plaq p).2.linkList.Nodup) {d L : ℕ}
    (hd : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.linkList).card ≤ d)
    (hL : ∀ p, (plaq p).2.linkList.length ≤ L) (n : ℕ) (y : (⨂[ℂ] v, MM v) ⊗[ℂ]
      (⨂[ℂ] _ : E, RepBasis.Space fun k : ℕ ↦ Fin (k + 1))) :
    |(basisInner (productBasis bM fun _ : E ↦ linkBasis) y
        (symmetricHamiltonian hD plaq g2 β matter n y)).re -
      (basisInner (productBasis bM fun _ : E ↦ linkBasis) y
        (gaugeHamiltonian (normCoupling D hD) Λ plaq g2 β matter y)).re| ≤
      64 * 2 ^ L * d * |β| / (g2 * (n * (n + 3))) *
        ((productBasis bM fun _ : E ↦ linkBasis).repr y).sum fun k z ↦
          (∑ e, spinEnergy g2 (k.2 e)) * ‖z‖ ^ 2 := by
  have h1 := gaugeHamiltonian_apply plaq g2 β matter (normCoupling D hD) y
  have h2 : symmetricHamiltonian hD plaq g2 β matter n y = _ :=
    gaugeHamiltonian_apply plaq g2 β matter (symmetricCoupling hD n) y
  rw [electric_symmetric] at h2
  rw [form_add_sum_sub (productBasis bM fun _ : E ↦ linkBasis) h1 h2 y]
  exact abs_sum_le_of_terms
    (fun p ↦ abs_plaquette_sub_le hD β matter bM (hplaq p) (hL p) n y)
    (sum_form_loss_le plaq hg hplaq hd n _)

end Loop

end LGT.QuantumLinkSU2
