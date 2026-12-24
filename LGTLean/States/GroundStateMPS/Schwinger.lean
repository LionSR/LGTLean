/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.GroundState
import LGTLean.Models.Schwinger.Fermions
import LGTLean.States.GroundStateMPS.BondDimension
import LGTLean.States.GroundStateMPS.Chain

/-!
# Gauge-invariant matrix product states for the ground state of the untruncated Schwinger model

The lattice Schwinger model with fermions on an open chain of `L + 1` sites and `L` links,

`H = (g²/2) Σ_l x_l² + Σ_v m_v n_v + Σ_l (t_l ψ†_l U_l ψ_{l+1} + h.c.)`,

acts on the square-summable functions of the occupations `n_v ∈ {0, 1}` and the integer fluxes
`x_l ∈ ℤ`, with no truncation (`LGT.Schwinger.hopData`; `LGT.FluxMatter.repr_hamiltonianU1`
identifies it with the Hamiltonian of the library). Let `Ω` be a normalized ground state with a gap
`Δ > 0`, `g ≠ 0`, `|t_l| ≤ κ`. For every `0 < ε ≤ 1` there is a matrix product state `Ψ`, `‖Ψ‖ = 1`,
`‖Ψ - Ω‖ ≤ ε`, that satisfies Gauss' law exactly, with the static charges of `Ω`
(`LGT.GroundStateMPS.exists_isOpenMPS_schwinger`). Its fluxes are bounded by `|x_l| < 2Λ₀` with the
explicit cutoff `Λ₀ = ⌈ℓ + √(8 √κ ℓ / |g|)⌉`, `ℓ = log(24 (L + 1) (1 + 4 L κ / Δ) / ε)`, and its
bond dimension is

`(4Λ₀ - 1) ⌊exp(C(q) (1 + 2κ/Δ) + 64 √((1 + 2κ/Δ) B(q)) log(8 (L + 1) c / ε))⌋`, `q = 2 (4Λ₀ - 1)`,

with the constants `C(q) = O(log³ q)`, `B(q) = 1 + 2 log²(e q²)` and `c = √(2 e^{e/2})` of the area
law. For fixed `g`, `κ`, `Δ` this is at most `x^{C log log x}` with `x = 24 (L + 1) / ε`
(`LGT.GroundStateMPS.exists_schwingerBondDim_le`): almost polynomial in the length and the inverse
accuracy, the double logarithm being the price of a local dimension that grows with the cutoff.

**The hypotheses.** `H Ω = E₀ Ω`, `‖Ω‖ = 1`, and `⟨y, H y⟩ ≥ (E₀ + Δ) ‖y‖²` for the finitely
supported `y` orthogonal to `Ω`, on the whole space, which contains the states with all static
charges. In terms of the subspace of Gauss' law with the static charges of `Ω`, this says that the
gauge-invariant gap is at least `Δ` and that other static charges cost at least the energy `Δ`
(`LGT.GroundStateMPS.exists_isOpenMPS_schwinger_of_sector`). That `Ω` satisfies Gauss' law is a
consequence.

**The proof.**

1. The fluxes of `Ω` have exponential tails (`LGT.GroundStateMPS.norm_cut_compl_fluxBox_le`).
2. Hence the Hamiltonian truncated to the fluxes `|x_l| < 2Λ₀` has a unique ground state with gap
   `Δ/2`, close to `Ω` (`LGT.FluxTail.exists_isGapped_boxMatrix`).
3. The truncated Hamiltonian is a chain of `L + 1` sites whose digits are an occupation and the flux
   of the link to the right (`LGT.GroundStateMPS.chainConfig`): the electric energy and the masses
   are on-site terms, and the hopping terms, of norm `|t_l|`, act on two neighbouring sites
   (`LGT.GroundStateMPS.boxMatrix_hopData`). In the order of the chain there are no Jordan–Wigner
   signs.
4. The area law gives a matrix product state near its ground state. The electric energy, of order
   `g² Λ₀²`, does not enter the bond dimension
   (`LGT.GroundStateMPS.exists_isOpenMPS_of_onsite_add_bond`).
5. The projection to Gauss' law is a matrix product operator with the flux of a link as its message,
   and multiplies the bond dimension by the number `4Λ₀ - 1` of fluxes
   (`LGT.GroundStateMPS.isOpenMPS_gaussSector`).

The theorem is the library's own statement. Matrix product states for the ground state of the
Schwinger model, with the fluxes eliminated: Bañuls, Cichy, Cirac and Jansen, arXiv:1305.3765.
Matrix product states represent ground states faithfully: Verstraete and Cirac, cond-mat/0505140.

## Main definitions

* `LGT.GroundStateMPS.chainConfig` — the occupations and fluxes encoded by a configuration of the
  chain.
* `LGT.GroundStateMPS.gaussSector` — the configurations that satisfy Gauss' law.
* `LGT.GroundStateMPS.fluxCutoff`, `LGT.GroundStateMPS.schwingerBondDim` — the cutoff and the bond
  dimension.

## Main results

* `LGT.GroundStateMPS.exists_isOpenMPS_schwinger` — **gauge-invariant matrix product states for the
  ground state of the untruncated Schwinger model**.
* `LGT.GroundStateMPS.exists_isOpenMPS_schwinger_of_cutoff` — the same for every cutoff that
  satisfies an explicit condition.
* `LGT.GroundStateMPS.exists_isOpenMPS_schwinger_of_sector` — the same with the gap stated for
  gauge-invariant states.
* `LGT.GroundStateMPS.exists_schwingerBondDim_le` — the growth of the bond dimension.
-/

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator lp ComplexConjugate

noncomputable section

namespace LGT

namespace GroundStateMPS

open FluxTail TNLean.MPS.AreaLaw FluxMatter

/-! ### Matrices with one entry in every row and column -/

/-- **The norm of a weighted partial permutation**: a matrix with at most one nonzero entry in every
row and in every column has norm at most the largest modulus of its entries. The statement moves to
QICLean. -/
theorem norm_le_of_partialPerm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M : Matrix m n ℂ} {J : ℝ} (hJ : 0 ≤ J) (hM : ∀ i j, ‖M i j‖ ≤ J)
    (hrow : ∀ i j j', M i j ≠ 0 → M i j' ≠ 0 → j = j')
    (hcol : ∀ i i' j, M i j ≠ 0 → M i' j ≠ 0 → i = i') : ‖M‖ ≤ J := by
  classical
  refine l2_opNorm_le_of_forall hJ fun v ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hr (i : m) : ‖(M *ᵥ v) i‖ ^ 2 = ∑ j, ‖M i j‖ ^ 2 * ‖v j‖ ^ 2 := by
    by_cases h : ∃ j, M i j ≠ 0
    · obtain ⟨j, hj⟩ := h
      have h0 (j' : n) (hj' : j' ≠ j) : M i j' = 0 := by
        by_contra h'
        exact hj' (hrow i j' j h' hj)
      rw [mulVec, dotProduct, Finset.sum_eq_single j (fun j' _ hj' ↦ by rw [h0 j' hj', zero_mul])
        (by simp), Finset.sum_eq_single j (fun j' _ hj' ↦ by rw [h0 j' hj']; simp) (by simp),
        norm_mul, mul_pow]
    · push Not at h
      simp [mulVec, dotProduct, h]
  have hc (j : n) : ∑ i, ‖M i j‖ ^ 2 ≤ J ^ 2 := by
    by_cases h : ∃ i, M i j ≠ 0
    · obtain ⟨i, hi⟩ := h
      rw [Finset.sum_eq_single i (fun i' _ hi' ↦ ?_) (by simp)]
      · exact pow_le_pow_left₀ (norm_nonneg _) (hM i j) 2
      · have : M i' j = 0 := by
          by_contra h'
          exact hi' (hcol i' i j h' hi)
        simp [this]
    · push Not at h
      simp only [h, norm_zero]
      simp [sq_nonneg]
  change ∑ i, ‖(M *ᵥ v) i‖ ^ 2 ≤ J ^ 2 * ∑ j, ‖v j‖ ^ 2
  simp only [hr]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hc j) (sq_nonneg _)

/-! ### The box of fluxes -/

variable {L Λ₀ : ℕ}

/-- The flux of the digit `i = 0, …, 4Λ₀ - 2`: the integers from `-(2Λ₀ - 1)` to `2Λ₀ - 1`. -/
def fluxValue (Λ₀ : ℕ) (i : Fin (4 * Λ₀ - 1)) : ℤ :=
  (i.val : ℤ) - (2 * Λ₀ - 1)

theorem fluxValue_injective (Λ₀ : ℕ) : Function.Injective (fluxValue Λ₀) := fun i j h ↦ by
  rw [fluxValue, fluxValue] at h
  exact Fin.ext (by omega)

theorem mem_range_fluxValue {x : ℤ} : x ∈ Set.range (fluxValue Λ₀) ↔ |x| < 2 * (Λ₀ : ℤ) := by
  rw [abs_lt]
  constructor
  · rintro ⟨i, rfl⟩
    have := i.isLt
    rw [fluxValue]
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨⟨(x + (2 * Λ₀ - 1)).toNat, by omega⟩, by rw [fluxValue]; simp only; omega⟩

/-- **The box of configurations** with fluxes `|x_l| < 2Λ₀`, as a finite set. -/
def fluxBox (L Λ₀ : ℕ) : ((Fin (L + 1) → Bool) × (Fin L → Fin (4 * Λ₀ - 1))) ↪
    (Fin (L + 1) → Bool) × (Fin L → ℤ) where
  toFun i := (i.1, fun l ↦ fluxValue Λ₀ (i.2 l))
  inj' _ _ h := Prod.ext (Prod.ext_iff.1 h).1
    (funext fun l ↦ fluxValue_injective Λ₀ (congrFun (Prod.ext_iff.1 h).2 l))

theorem fluxBox_apply (i : (Fin (L + 1) → Bool) × (Fin L → Fin (4 * Λ₀ - 1))) :
    fluxBox L Λ₀ i = (i.1, fun l ↦ fluxValue Λ₀ (i.2 l)) :=
  rfl

theorem range_fluxBox (L Λ₀ : ℕ) : Set.range (fluxBox L Λ₀) =
    box (fun (l : Fin L) (c : (Fin (L + 1) → Bool) × (Fin L → ℤ)) ↦ c.2 l) Λ₀ := by
  ext c
  constructor
  · rintro ⟨i, rfl⟩ l
    exact mem_range_fluxValue.1 ⟨i.2 l, rfl⟩
  · intro hc
    choose y hy using fun l ↦ mem_range_fluxValue.2 (hc l)
    exact ⟨(c.1, y), Prod.ext rfl (funext hy)⟩

/-- **The local basis** of the chain: the digit `p < 2 (4Λ₀ - 1)` is an occupation and a flux. -/
def siteBasis (Λ₀ : ℕ) : Fin (2 * (4 * Λ₀ - 1)) ≃ Bool × Fin (4 * Λ₀ - 1) :=
  finProdFinEquiv.symm.trans (finTwoEquiv.prodCongr (Equiv.refl _))

/-- **The configuration of occupations and fluxes** encoded by a configuration of the chain of
`L + 1` sites with `2 (4Λ₀ - 1)` levels: the digit of the site `v` is the occupation of `v` and the
flux of the link to its right. The last site has no link to its right and its flux digit is not
used. -/
def chainConfig (L Λ₀ : ℕ) (c : Fin (L + 1) → Fin (2 * (4 * Λ₀ - 1))) :
    (Fin (L + 1) → Bool) × (Fin L → ℤ) :=
  (fun v ↦ (siteBasis Λ₀ (c v)).1, fun l ↦ fluxValue Λ₀ (siteBasis Λ₀ (c l.castSucc)).2)

/-- The configurations of the chain are all the configurations with fluxes `|x_l| < 2Λ₀`. -/
theorem range_chainConfig (hΛ₀ : 0 < Λ₀) : Set.range (chainConfig L Λ₀) =
    box (fun (l : Fin L) (c : (Fin (L + 1) → Bool) × (Fin L → ℤ)) ↦ c.2 l) Λ₀ := by
  rw [← range_fluxBox]
  have h : chainConfig L Λ₀ = fluxBox L Λ₀ ∘ Prod.fst ∘ chainCode (siteBasis Λ₀) L := rfl
  have : Nonempty (Fin (4 * Λ₀ - 1)) := ⟨⟨0, by omega⟩⟩
  rw [h, Set.range_comp,
    (Prod.fst_surjective.comp (chainCode (siteBasis Λ₀) L).surjective).range_eq, Set.image_univ]

/-! ### The hopping terms -/

/-- The matrix of `a ψ†_l U_l ψ_{l+1}` on the occupations of the ends of a link and its flux: a
particle hops from the right end of the link to its left end, and the flux rises by one. The first
index is the configuration after the hop. -/
def hopLeft (Λ₀ : ℕ) (a : ℂ) :
    Matrix (Bool × Fin (4 * Λ₀ - 1) × Bool) (Bool × Fin (4 * Λ₀ - 1) × Bool) ℂ :=
  Matrix.of fun p p' ↦ if (p.1 = true ∧ p.2.2 = false) ∧ (p'.1 = false ∧ p'.2.2 = true) ∧
    fluxValue Λ₀ p'.2.1 = fluxValue Λ₀ p.2.1 - 1 then a else 0

/-- **The hopping term of a link**, `a ψ†_l U_l ψ_{l+1} + h.c.`, on the occupations of its ends and
its flux. -/
def hopMatrix (Λ₀ : ℕ) (a : ℂ) :
    Matrix (Bool × Fin (4 * Λ₀ - 1) × Bool) (Bool × Fin (4 * Λ₀ - 1) × Bool) ℂ :=
  hopLeft Λ₀ a + (hopLeft Λ₀ a)ᴴ

theorem isHermitian_hopMatrix (Λ₀ : ℕ) (a : ℂ) : (hopMatrix Λ₀ a).IsHermitian :=
  isHermitian_add_transpose_self _

theorem hopLeft_ne_zero {a : ℂ} {p p' : Bool × Fin (4 * Λ₀ - 1) × Bool}
    (h : hopLeft Λ₀ a p p' ≠ 0) : (p.1 = true ∧ p.2.2 = false) ∧ (p'.1 = false ∧ p'.2.2 = true) ∧
      fluxValue Λ₀ p'.2.1 = fluxValue Λ₀ p.2.1 - 1 := by
  by_contra h'
  exact h (by rw [hopLeft, of_apply, ite_eq_right h'])

/-- **The norm of the hopping term** is the modulus of the hopping amplitude. -/
theorem norm_hopMatrix_le (Λ₀ : ℕ) (a : ℂ) : ‖hopMatrix Λ₀ a‖ ≤ ‖a‖ := by
  have hent (p p') : ‖hopLeft Λ₀ a p p'‖ ≤ ‖a‖ := by
    rw [hopLeft, of_apply]
    split_ifs <;> simp
  -- the two hops of a configuration exclude each other
  have hcase (p p') : (hopMatrix Λ₀ a p p' = hopLeft Λ₀ a p p' ∧ (p.1 = true ∨
      hopLeft Λ₀ a p p' = 0)) ∨
        (hopMatrix Λ₀ a p p' = conj (hopLeft Λ₀ a p' p) ∧ p.1 = false) := by
    rw [hopMatrix, Matrix.add_apply, conjTranspose_apply]
    by_cases h : hopLeft Λ₀ a p' p = 0
    · refine Or.inl ⟨by simp [h], ?_⟩
      by_cases h' : hopLeft Λ₀ a p p' = 0
      · exact Or.inr h'
      · exact Or.inl (hopLeft_ne_zero h').1.1
    · have h1 := (hopLeft_ne_zero h).2.1.1
      have h2 : hopLeft Λ₀ a p p' = 0 := by
        by_contra h'
        rw [(hopLeft_ne_zero h').1.1] at h1
        exact Bool.noConfusion h1
      exact Or.inr ⟨by rw [h2, zero_add]; rfl, h1⟩
  have hrow (p p' p'') (h' : hopMatrix Λ₀ a p p' ≠ 0) (h'' : hopMatrix Λ₀ a p p'' ≠ 0) :
      p' = p'' := by
    rcases hcase p p' with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hcase p p'' with ⟨f1, f2⟩ | ⟨f1, f2⟩
    · rw [e1] at h'
      rw [f1] at h''
      obtain ⟨-, ⟨a1, a2⟩, a3⟩ := hopLeft_ne_zero h'
      obtain ⟨-, ⟨b1, b2⟩, b3⟩ := hopLeft_ne_zero h''
      exact Prod.ext (a1.trans b1.symm) (Prod.ext (fluxValue_injective Λ₀ (a3.trans b3.symm))
        (a2.trans b2.symm))
    · rw [e1] at h'
      rw [(hopLeft_ne_zero h').1.1] at f2
      exact Bool.noConfusion f2
    · rw [f1] at h''
      rw [(hopLeft_ne_zero h'').1.1] at e2
      exact Bool.noConfusion e2
    · rw [e1, Ne, map_eq_zero] at h'
      rw [f1, Ne, map_eq_zero] at h''
      obtain ⟨⟨a1, a2⟩, -, a3⟩ := hopLeft_ne_zero h'
      obtain ⟨⟨b1, b2⟩, -, b3⟩ := hopLeft_ne_zero h''
      exact Prod.ext (a1.trans b1.symm) (Prod.ext (fluxValue_injective Λ₀ (by linarith))
        (a2.trans b2.symm))
  refine norm_le_of_partialPerm (norm_nonneg a) (fun p p' ↦ ?_) hrow fun p p' p'' h h' ↦ ?_
  · rcases hcase p p' with ⟨e1, -⟩ | ⟨e1, -⟩ <;> rw [e1]
    · exact hent p p'
    · rw [RCLike.norm_conj]
      exact hent p' p
  · refine hrow p'' p p' ?_ ?_
    · rw [← (isHermitian_hopMatrix Λ₀ a).apply]
      exact star_ne_zero.2 h
    · rw [← (isHermitian_hopMatrix Λ₀ a).apply]
      exact star_ne_zero.2 h'

/-! ### The truncated Hamiltonian -/

section Hamiltonian

variable (g : ℝ) (m : Fin (L + 1) → ℝ) (t : Fin L → ℂ)

/-- **A hop of the untruncated model between two configurations of the box** is the hop of
`LGT.GroundStateMPS.hopLeft` on the variables at the link. -/
theorem ite_perm_eq_hopLeft (l : Fin L) (i j : (Fin (L + 1) → Bool) × (Fin L → Fin (4 * Λ₀ - 1))) :
    (if (Schwinger.hopData g m t).perm (.inr l) (fluxBox L Λ₀ i) = fluxBox L Λ₀ j then
        (Schwinger.hopData g m t).coeff (.inr l) (fluxBox L Λ₀ i) else 0) =
      if AgreeOff l i j then hopLeft Λ₀ (t l) (linkVars l i) (linkVars l j) else 0 := by
  have hne : l.castSucc ≠ l.succ := Fin.castSucc_lt_succ.ne
  rw [Schwinger.hopData_coeff]
  change (if hopPerm l.castSucc l.succ l (fluxBox L Λ₀ i) = _ then _ else _) = _
  rw [hopPerm_apply, hopLeft, of_apply]
  simp only [fluxBox_apply, linkVars]
  by_cases hi : i.1 l.castSucc = true ∧ i.1 l.succ = false
  · have hiff : ((swapOcc l.castSucc l.succ i.1, (fun l' ↦ fluxValue Λ₀ (i.2 l')) +
          Pi.single l (occNum i.1 l.succ - occNum i.1 l.castSucc)) =
        ((j.1, fun l' ↦ fluxValue Λ₀ (j.2 l')) : (Fin (L + 1) → Bool) × (Fin L → ℤ))) ↔
        AgreeOff l i j ∧ (j.1 l.castSucc = false ∧ j.1 l.succ = true) ∧
          fluxValue Λ₀ (j.2 l) = fluxValue Λ₀ (i.2 l) - 1 := by
      have hocc : occNum i.1 l.succ - occNum i.1 l.castSucc = -1 := by simp [occNum, hi]
      rw [hocc, Prod.ext_iff]
      simp only
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨⟨fun v hv hv' ↦ ?_, fun l' hl' ↦ fluxValue_injective Λ₀ ?_⟩, ⟨?_, ?_⟩, ?_⟩
        · rw [← h1]
          simp [swapOcc, Equiv.swap_apply_of_ne_of_ne hv hv']
        · have := congrFun h2 l'
          simpa [Pi.single_eq_of_ne hl'] using this
        · rw [← h1]
          simp [swapOcc, hi]
        · rw [← h1]
          simp [swapOcc, hi]
        · have := congrFun h2 l
          simp only [Pi.add_apply, Pi.single_eq_same] at this
          rw [← this]
          ring
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
        refine ⟨funext fun v ↦ ?_, funext fun l' ↦ ?_⟩
        · by_cases hv : v = l.castSucc
          · rw [hv, h3]
            simp [swapOcc, hi]
          · by_cases hv' : v = l.succ
            · rw [hv', h4]
              simp [swapOcc, hi]
            · rw [← h1 v hv hv']
              simp [swapOcc, Equiv.swap_apply_of_ne_of_ne hv hv']
        · by_cases hl : l' = l
          · rw [hl, h5]
            simp only [Pi.add_apply, Pi.single_eq_same]
            ring
          · simp [Pi.single_eq_of_ne hl, h2 l' hl]
    simp only [hiff, hi, true_and, ite_and]
    simp
  · simp [hi]

/-- **The truncated Schwinger model** is a sum of functions of single occupations and single fluxes
and of the hopping terms of the links. -/
theorem boxMatrix_hopData :
    boxMatrix (fluxBox L Λ₀) (Schwinger.hopData g m t).diag
        (hoppingPart (Schwinger.hopData g m t)) =
      diagonal (fun i ↦ ((∑ v, m v * (if i.1 v then 1 else 0) +
        ∑ l, g ^ 2 / 2 * (fluxValue Λ₀ (i.2 l) : ℝ) ^ 2 : ℝ) : ℂ)) +
          ∑ l, linkTerm l (hopMatrix Λ₀ (t l)) := by
  ext i j
  rw [boxMatrix_hoppingPart_apply, Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty,
    zero_add, Matrix.add_apply, diagonal_apply, Matrix.sum_apply]
  congr 1
  · refine if_congr Iff.rfl (congrArg _ ?_) rfl
    change g ^ 2 / 2 * ∑ l, (fluxValue Λ₀ (i.2 l) : ℝ) ^ 2 +
      ∑ v, m v * (if i.1 v then 1 else 0) = _
    rw [add_comm, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    have h1 := ite_perm_eq_hopLeft g m t l i j
    have h2 : (if (Schwinger.hopData g m t).perm (.inr l) (fluxBox L Λ₀ j) = fluxBox L Λ₀ i then
        conj ((Schwinger.hopData g m t).coeff (.inr l) (fluxBox L Λ₀ j)) else 0) =
        conj (if AgreeOff l j i then hopLeft Λ₀ (t l) (linkVars l j) (linkVars l i) else 0) := by
      rw [← ite_perm_eq_hopLeft g m t l j i]
      split_ifs <;> simp
    rw [h1, h2, linkTerm, of_apply, hopMatrix, Matrix.add_apply, conjTranspose_apply]
    by_cases h : AgreeOff l i j
    · simp [h, h.symm]
    · have h' : ¬AgreeOff l j i := fun h' ↦ h h'.symm
      simp [h, h']

end Hamiltonian

/-! ### Gauss' law -/

/-- Gauss' law with static charges `s`: the configurations with `n_v = div_v x + s_v` at every site.
On the open chain `div_v x = x_v - x_{v-1}`, where the flux of a missing link is zero
(`LGT.GroundStateMPS.divergence_chain`). -/
def gaussSector (s : Fin (L + 1) → ℤ) : Set ((Fin (L + 1) → Bool) × (Fin L → ℤ)) :=
  {c | ∀ v, occNum c.1 v = gaussCharge (Schwinger.chain L) s c.2 v}

instance (s : Fin (L + 1) → ℤ) : DecidablePred (· ∈ gaussSector s) := fun c ↦
  inferInstanceAs (Decidable (∀ v, occNum c.1 v = gaussCharge (Schwinger.chain L) s c.2 v))

/-- The divergence on the open chain: the flux on the right minus the flux on the left. -/
theorem divergence_chain (x : Fin L → ℤ) (v : Fin (L + 1)) :
    (Schwinger.chain L).divergence x v = (if h : v.val < L then x ⟨v.val, h⟩ else 0) -
      if h : 0 < v.val then x ⟨v.val - 1, by omega⟩ else 0 := by
  rw [Lattice.divergence]
  congr 1
  · split_ifs with h
    · rw [Finset.sum_eq_single ⟨v.val, h⟩ (fun l _ hl ↦ ite_eq_right fun hl' ↦ hl ?_) (by simp)]
      · exact ite_eq_left (Fin.ext rfl)
      · exact Fin.ext (show l.val = v.val from congrArg Fin.val hl')
    · exact Finset.sum_eq_zero fun l _ ↦ ite_eq_right fun hl ↦ h (by rw [← hl]; exact l.isLt)
  · split_ifs with h
    · rw [Finset.sum_eq_single ⟨v.val - 1, by omega⟩ (fun l _ hl ↦ ite_eq_right fun hl' ↦ hl ?_)
        (by simp)]
      · exact ite_eq_left (Fin.ext (by simp only [Fin.val_succ]; omega))
      · refine Fin.ext ?_
        have := congrArg Fin.val hl'
        simp only [Fin.val_succ] at this
        simp only
        omega
    · refine Finset.sum_eq_zero fun l _ ↦ ite_eq_right fun hl ↦ h ?_
      rw [← hl, Fin.val_succ]
      omega

/-- **The indicator of Gauss' law is a matrix product state** whose bond dimension is the number of
values of the flux: the message across a cut is the flux through it. -/
theorem isOpenMPS_gaussSector (s : Fin (L + 1) → ℤ) :
    IsOpenMPS (L + 1) (2 * (4 * Λ₀ - 1)) (4 * Λ₀ - 1)
      fun c ↦ if chainConfig L Λ₀ c ∈ gaussSector s then 1 else 0 := by
  refine isOpenMPS_of_prevLabel (fun _ p ↦ (siteBasis Λ₀ p).2) (fun v o p ↦
    if (if (siteBasis Λ₀ p).1 then 1 else 0 : ℤ) =
      (if v.val < L then fluxValue Λ₀ (siteBasis Λ₀ p).2 else 0) - o.elim 0 (fluxValue Λ₀) + s v
    then 1 else 0) fun c ↦ ?_
  rw [Finset.prod_ite_zero]
  simp only [Finset.mem_univ, true_implies, Finset.prod_const_one]
  refine if_congr (forall_congr' fun v ↦ ?_) rfl rfl
  rw [gaussCharge, divergence_chain, prevLabel]
  refine Eq.congr rfl (congrArg (· + s v) (congrArg₂ _ ?_ ?_))
  · split_ifs <;> rfl
  · split_ifs <;> rfl

/-! ### The theorem -/

section Main

variable {g : ℝ} {m : Fin (L + 1) → ℝ} {t : Fin L → ℂ} {κ : ℝ}
  {Ω : ℓ²((Fin (L + 1) → Bool) × (Fin L → ℤ), ℂ)} {E₀ Δ : ℝ}

/-- The norm of the hopping terms. -/
theorem norm_hoppingPart_hopData_le (hκ : ∀ l, ‖t l‖ ≤ κ) :
    ‖hoppingPart (Schwinger.hopData g m t)‖ ≤ 2 * (L * κ) := by
  refine (norm_hoppingPart_le _).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  rw [Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
  refine (Finset.sum_le_card_nsmul Finset.univ _ κ fun l _ ↦ ?_).trans_eq (by simp)
  change |‖t l‖| ≤ κ
  rw [abs_norm]
  exact hκ l

/-- **The weight of the ground state of the Schwinger model outside the box** of fluxes
`|x_l| < 2Λ₀` is at most `8 L exp(-4 Λ₀ arsinh(|g| Λ₀ / (8 √κ)))`. -/
theorem norm_cut_compl_fluxBox_le (hg : g ≠ 0) (hκ0 : 0 < κ) (hκ : ∀ l, ‖t l‖ ≤ κ) (hΔ : 0 ≤ Δ)
    (hΩ : (Schwinger.hopData g m t).IsGappedGroundState Ω E₀ Δ) (hΛ₀ : 0 < Λ₀) :
    ‖cut (Set.range (fluxBox L Λ₀))ᶜ Ω‖ ≤
      √(8 * L) * Real.exp (-(2 * Λ₀ * Real.arsinh (|g| * Λ₀ / (8 * √κ)))) := by
  have h := norm_cut_compl_box_sq_le_of_isGappedGroundState hg hΔ hΩ (fun p ↦ p.elim) (n := 0)
    (fun l ↦ by simp) hκ (by simpa using hκ0) hΛ₀
  have hs : √(2 * ((0 : ℕ) : ℝ) + 4 * κ * g ^ 2) = 2 * √κ * |g| := by
    rw [Nat.cast_zero, mul_zero, zero_add, show 4 * κ * g ^ 2 = (2 * √κ * |g|) ^ 2 by
      rw [mul_pow, mul_pow, Real.sq_sqrt hκ0.le, sq_abs]; ring, Real.sqrt_sq (by positivity)]
  have hr : g ^ 2 * Λ₀ / (4 * (2 * √κ * |g|)) = |g| * Λ₀ / (8 * √κ) := by
    have h1 : |g| ≠ 0 := abs_ne_zero.2 hg
    have h2 : √κ ≠ 0 := (Real.sqrt_pos.2 hκ0).ne'
    rw [← sq_abs g]
    field_simp
    ring
  rw [hs, hr, ← range_fluxBox, Fintype.card_fin] at h
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (h.trans_eq ?_)
  rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

/-- **A gapped ground state of the untruncated Schwinger model satisfies Gauss' law** for one choice
of static charges. -/
theorem exists_gaussSector (hΔ : 0 < Δ)
    (hΩ : (Schwinger.hopData g m t).IsGappedGroundState Ω E₀ Δ) :
    ∃ s : Fin (L + 1) → ℤ, ∀ c ∉ gaussSector s, Ω c = 0 := by
  obtain ⟨s, hs⟩ := exists_staticCharge_of_isGappedGroundState (Schwinger.chain L)
    (fun p : Empty ↦ p.elim) g m t hΔ hΩ
  exact ⟨s, fun c hc ↦ hs c fun h ↦ hc (staticCharge_eq_iff.1 h)⟩

/-- **The ground state of the untruncated Schwinger model is approximated by a gauge-invariant
matrix product state**, for every cutoff that satisfies an explicit condition. Let `Ω` be a
normalized ground state, with energy `E₀` and gap `Δ > 0`, of

`H = (g²/2) Σ_l x_l² + Σ_v m_v n_v + Σ_l (t_l ψ†_l U_l ψ_{l+1} + h.c.)`, `|t_l| ≤ κ`,

on all square-summable functions of the occupations of the `L + 1` sites of an open chain and of the
integer fluxes of its `L` links, and let `Ω` satisfy Gauss' law with static charges `s`. Let
`0 < ε ≤ 1` and let `Λ₀` be so large that

`8 √(8 L) (1 + 4 L κ / Δ) exp(-2 Λ₀ arsinh(|g| Λ₀ / (8 √κ))) ≤ ε`.

Then there is a function `Ψ` of the occupations and fluxes with `‖Ψ‖ = 1` and `‖Ψ - Ω‖ ≤ ε`, that
vanishes on the configurations that violate Gauss' law and on those with `|x_l| ≥ 2Λ₀` for some
link, and is a matrix product state of `L + 1` sites with local dimension `q = 2 (4Λ₀ - 1)` and bond
dimension

`(4Λ₀ - 1) ⌊exp(C(q) (1 + 2κ/Δ) + 64 √((1 + 2κ/Δ) B(q)) log(8 (L + 1) c / ε))⌋`

(`LGT.GroundStateMPS.areaLawBondDim`). The masses do not enter. The library's own statement; for the
model see arXiv:1305.3765. -/
theorem exists_isOpenMPS_schwinger_of_cutoff (hg : g ≠ 0) (hκ0 : 0 < κ) (hκ : ∀ l, ‖t l‖ ≤ κ)
    (hΔ : 0 < Δ) (hΩ : (Schwinger.hopData g m t).IsGappedGroundState Ω E₀ Δ)
    {s : Fin (L + 1) → ℤ} (hs : ∀ c ∉ gaussSector s, Ω c = 0) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hΛ₀ : 0 < Λ₀) (hsmall : 8 * √(8 * L) * (1 + 4 * L * κ / Δ) *
      Real.exp (-(2 * Λ₀ * Real.arsinh (|g| * Λ₀ / (8 * √κ)))) ≤ ε) :
    ∃ Ψ : ℓ²((Fin (L + 1) → Bool) × (Fin L → ℤ), ℂ), ‖Ψ‖ = 1 ∧ ‖Ψ - Ω‖ ≤ ε ∧
      (∀ c ∉ gaussSector s, Ψ c = 0) ∧ (∀ c l, 2 * (Λ₀ : ℤ) ≤ |c.2 l| → Ψ c = 0) ∧
      IsOpenMPS (L + 1) (2 * (4 * Λ₀ - 1))
        ((4 * Λ₀ - 1) * areaLawBondDim (L + 1) (2 * (4 * Λ₀ - 1)) (2 * κ / Δ) (ε / 4))
        (fun c ↦ Ψ (chainConfig L Λ₀ c)) := by
  have hT := isSelfAdjoint_hoppingPart (Schwinger.hopData g m t)
  have hτ : ‖hoppingPart (Schwinger.hopData g m t)‖ ≤ 2 * (L * κ) := norm_hoppingPart_hopData_le hκ
  have hη := norm_cut_compl_fluxBox_le hg hκ0 hκ hΔ.le hΩ hΛ₀
  have hηε : 8 * (√(8 * L) * Real.exp (-(2 * Λ₀ * Real.arsinh (|g| * Λ₀ / (8 * √κ))))) *
      (1 + 2 * (2 * (L * κ)) / Δ) ≤ ε := le_of_eq_of_le (by ring) hsmall
  have hS : IsOpenMPS (L + 1) (2 * (4 * Λ₀ - 1)) (4 * Λ₀ - 1) fun c ↦
      if fluxBox L Λ₀ (chainCode (siteBasis Λ₀) L c).1 ∈ gaussSector s then 1 else 0 :=
    isOpenMPS_gaussSector s
  have hq : 1 ≤ 2 * (4 * Λ₀ - 1) := by omega
  have hb := boxMatrix_hopData (Λ₀ := Λ₀) g m t
  obtain ⟨Ψ, h1, h2, h3, h4, h5⟩ := exists_isOpenMPS_of_linkTerm (siteBasis Λ₀)
    (e := fluxBox L Λ₀) (f := fun v n ↦ m v * if n then 1 else 0)
    (h := fun _ y ↦ g ^ 2 / 2 * (fluxValue Λ₀ y : ℝ) ^ 2) (K := fun l ↦ hopMatrix Λ₀ (t l))
    hT hτ hΔ hΩ.isGappedGroundState hη hε hε1 hηε hq ⟨0, by omega⟩
    (fun l ↦ isHermitian_hopMatrix Λ₀ (t l)) hκ0 (fun l ↦ (norm_hopMatrix_le Λ₀ (t l)).trans (hκ l))
    hb hs hS
  refine ⟨Ψ, h1, h5, h3, fun c l hc ↦ h2 c fun h ↦ ?_, h4⟩
  rw [range_fluxBox] at h
  exact absurd (h l) (not_lt.2 hc)

/-! ### An explicit cutoff -/

/-- `arsinh x ≥ min(x, 1) / 2` for `x ≥ 0`. -/
theorem min_one_div_two_le_arsinh {x : ℝ} (hx : 0 ≤ x) : min x 1 / 2 ≤ Real.arsinh x := by
  set y := min x 1 / 2 with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 / 2 := by
    have := min_le_right x 1
    linarith
  have h1 : Real.exp y ≤ 1 + 2 * y := by
    refine (Real.exp_bound_div_one_sub_of_interval hy0 (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have h2 : 1 - y ≤ Real.exp (-y) := by
    have := Real.add_one_le_exp (-y)
    linarith
  rw [← Real.arsinh_sinh y]
  refine Real.arsinh_le_arsinh.2 ?_
  have h3 : 2 * y ≤ x := by
    rw [hy]
    linarith [min_le_left x 1]
  rw [Real.sinh_eq]
  linarith

/-- The logarithm `log(24 (L + 1) (1 + 4 L κ / Δ) / ε)` of the inverse accuracy. -/
def cutoffLog (L : ℕ) (κ Δ ε : ℝ) : ℝ :=
  Real.log (24 * (L + 1) * (1 + 4 * L * κ / Δ) / ε)

/-- **The cutoff of the fluxes**: `Λ₀ = ⌈ℓ + √(8 √κ ℓ / |g|)⌉` with
`ℓ = log(24 (L + 1) (1 + 4 L κ / Δ) / ε)`. The fluxes kept are `|x_l| < 2Λ₀`. -/
def fluxCutoff (L : ℕ) (g κ Δ ε : ℝ) : ℕ :=
  ⌈cutoffLog L κ Δ ε + √(8 * √κ * cutoffLog L κ Δ ε / |g|)⌉₊

theorem log_le_cutoffLog (L : ℕ) (hκ0 : 0 < κ) (hΔ : 0 < Δ) {ε : ℝ} (hε : 0 < ε) :
    Real.log (24 * (L + 1) / ε) ≤ cutoffLog L κ Δ ε := by
  refine Real.log_le_log (by positivity) (div_le_div_of_nonneg_right ?_ hε.le)
  exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))

theorem three_le_log (L : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    3 ≤ Real.log (24 * (L + 1) / ε) := by
  have h1 : (24 : ℝ) ≤ 24 * (L + 1) / ε := by
    rw [le_div_iff₀ hε]
    nlinarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  refine (Real.le_log_iff_exp_le (by positivity)).2 (le_trans ?_ h1)
  have h2 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h2]
  refine (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 3).trans ?_
  norm_num

theorem fluxCutoff_pos (L : ℕ) (g : ℝ) (hκ0 : 0 < κ) (hΔ : 0 < Δ) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) : 0 < fluxCutoff L g κ Δ ε := by
  have h1 := (three_le_log L hε hε1).trans (log_le_cutoffLog L hκ0 hΔ hε)
  exact Nat.ceil_pos.2 (add_pos_of_pos_of_nonneg (by linarith) (Real.sqrt_nonneg _))

/-- **The cutoff satisfies the smallness condition** of
`LGT.GroundStateMPS.exists_isOpenMPS_schwinger_of_cutoff`. -/
theorem fluxCutoff_spec (L : ℕ) (hg : g ≠ 0) (hκ0 : 0 < κ) (hΔ : 0 < Δ) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) : 8 * √(8 * L) * (1 + 4 * L * κ / Δ) *
      Real.exp (-(2 * (fluxCutoff L g κ Δ ε : ℝ) *
        Real.arsinh (|g| * (fluxCutoff L g κ Δ ε : ℝ) / (8 * √κ)))) ≤ ε := by
  have hℓ3 := (three_le_log L hε hε1).trans (log_le_cutoffLog L hκ0 hΔ hε)
  have hΛ : cutoffLog L κ Δ ε + √(8 * √κ * cutoffLog L κ Δ ε / |g|) ≤ fluxCutoff L g κ Δ ε :=
    Nat.le_ceil _
  have hℓ : Real.exp (cutoffLog L κ Δ ε) = 24 * (L + 1) * (1 + 4 * L * κ / Δ) / ε :=
    Real.exp_log (by positivity)
  set Λ : ℝ := ((fluxCutoff L g κ Δ ε : ℕ) : ℝ) with hΛdef
  set ℓ := cutoffLog L κ Δ ε with hℓdef
  have hg0 : 0 < |g| := abs_pos.2 hg
  have hκs : 0 < √κ := Real.sqrt_pos.2 hκ0
  have hΛ1 : ℓ ≤ Λ := le_trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hΛ
  have hΛ0 : 0 < Λ := by linarith
  -- the exponent is at least `ℓ`
  have hexp : ℓ ≤ 2 * Λ * Real.arsinh (|g| * Λ / (8 * √κ)) := by
    have h1 := min_one_div_two_le_arsinh (x := |g| * Λ / (8 * √κ)) (by positivity)
    have h2 : ℓ ≤ Λ * min (|g| * Λ / (8 * √κ)) 1 := by
      rcases le_total (|g| * Λ / (8 * √κ)) 1 with h | h
      · rw [min_eq_left h]
        have h3 : 8 * √κ * ℓ / |g| ≤ Λ ^ 2 := by
          rw [← Real.sqrt_le_left hΛ0.le]
          linarith
        rw [div_le_iff₀ hg0] at h3
        rw [mul_div_assoc', le_div_iff₀ (by positivity)]
        linarith
      · rw [min_eq_right h, mul_one]
        exact hΛ1
    nlinarith
  have hs : √(8 * L) ≤ 3 * (L + 1) := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  calc _ ≤ 8 * (3 * (L + 1)) * (1 + 4 * L * κ / Δ) * Real.exp (-ℓ) := by
        gcongr
    _ = ε := by
        rw [Real.exp_neg, hℓ]
        have : 0 < 1 + 4 * L * κ / Δ := by positivity
        field_simp
        ring

/-- **The bond dimension** for the cutoff `Λ₀ = fluxCutoff L g κ Δ ε`:
`(4Λ₀ - 1) ⌊exp(C(q) (1 + 2κ/Δ) + 64 √((1 + 2κ/Δ) B(q)) log(8 (L + 1) c / ε))⌋`,
`q = 2 (4Λ₀ - 1)`. -/
def schwingerBondDim (L : ℕ) (g κ Δ ε : ℝ) : ℕ :=
  (4 * fluxCutoff L g κ Δ ε - 1) *
    areaLawBondDim (L + 1) (2 * (4 * fluxCutoff L g κ Δ ε - 1)) (2 * κ / Δ) (ε / 4)

/-- **The ground state of the untruncated Schwinger model is approximated by a gauge-invariant
matrix product state.** Let `Ω` be a normalized ground state, with energy `E₀` and gap `Δ > 0`, of

`H = (g²/2) Σ_l x_l² + Σ_v m_v n_v + Σ_l (t_l ψ†_l U_l ψ_{l+1} + h.c.)`, `g ≠ 0`, `|t_l| ≤ κ`,

on all square-summable functions of the occupations of the `L + 1` sites of an open chain and of the
integer fluxes of its `L` links: `H Ω = E₀ Ω`, `‖Ω‖ = 1`, and `⟨y, H y⟩ ≥ (E₀ + Δ) ‖y‖²` for the
finitely supported `y ⟂ Ω`. For every `0 < ε ≤ 1` there are static charges `s`, and a function `Ψ`
with `‖Ψ‖ = 1` and `‖Ψ - Ω‖ ≤ ε`, such that

* `Ω` and `Ψ` vanish on the configurations that violate Gauss' law `n_v = x_v - x_{v-1} + s_v`;
* `Ψ` vanishes on the configurations with `|x_l| ≥ 2Λ₀` for some link, where
  `Λ₀ = ⌈ℓ + √(8 √κ ℓ / |g|)⌉` and `ℓ = log(24 (L + 1) (1 + 4 L κ / Δ) / ε)`
  (`LGT.GroundStateMPS.fluxCutoff`);
* `Ψ` is a matrix product state of `L + 1` sites with local dimension `2 (4Λ₀ - 1)` and bond
  dimension `LGT.GroundStateMPS.schwingerBondDim L g κ Δ ε`, where the digit of the site `v` is the
  occupation of `v` and the flux of the link to its right. The configurations of the chain give all
  the configurations with `|x_l| < 2Λ₀` (`LGT.GroundStateMPS.range_chainConfig`); the flux digit of
  the last site, which has no link to its right, is not used.

No cutoff and no penalty enters the hypotheses. The library's own statement; for the model see
arXiv:1305.3765. -/
theorem exists_isOpenMPS_schwinger (hg : g ≠ 0) (hκ0 : 0 < κ) (hκ : ∀ l, ‖t l‖ ≤ κ) (hΔ : 0 < Δ)
    (hΩ : (Schwinger.hopData g m t).IsGappedGroundState Ω E₀ Δ) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) :
    ∃ (s : Fin (L + 1) → ℤ) (Ψ : ℓ²((Fin (L + 1) → Bool) × (Fin L → ℤ), ℂ)),
      ‖Ψ‖ = 1 ∧ ‖Ψ - Ω‖ ≤ ε ∧ (∀ c ∉ gaussSector s, Ω c = 0) ∧ (∀ c ∉ gaussSector s, Ψ c = 0) ∧
      (∀ c l, 2 * (fluxCutoff L g κ Δ ε : ℤ) ≤ |c.2 l| → Ψ c = 0) ∧
      IsOpenMPS (L + 1) (2 * (4 * fluxCutoff L g κ Δ ε - 1)) (schwingerBondDim L g κ Δ ε)
        (fun c ↦ Ψ (chainConfig L (fluxCutoff L g κ Δ ε) c)) := by
  obtain ⟨s, hs⟩ := exists_gaussSector hΔ hΩ
  obtain ⟨Ψ, h1, h2, h3, h4, h5⟩ := exists_isOpenMPS_schwinger_of_cutoff hg hκ0 hκ hΔ hΩ hs hε hε1
    (fluxCutoff_pos L g hκ0 hΔ hε hε1) (fluxCutoff_spec L hg hκ0 hΔ hε hε1)
  exact ⟨s, Ψ, h1, h2, hs, h3, h4, h5⟩

/-- **The same with the gap stated for gauge-invariant states.** Let `Ω` be a normalized solution of
`H Ω = E₀ Ω` that satisfies Gauss' law with static charges `s`. Assume that the energy of the
finitely supported states with static charges `s` that are orthogonal to `Ω` is at least `E₀ + Δ`,
and that the energy of every finitely supported state that vanishes on this sector is at least
`E₀ + Δ`: other static charges cost at least the energy `Δ`. Then `Ω` is approximated by a matrix
product state with static charges `s`, as in `LGT.GroundStateMPS.exists_isOpenMPS_schwinger`. -/
theorem exists_isOpenMPS_schwinger_of_sector (hg : g ≠ 0) (hκ0 : 0 < κ) (hκ : ∀ l, ‖t l‖ ≤ κ)
    (hΔ : 0 < Δ) (s : Fin (L + 1) → ℤ) (hnorm : ‖Ω‖ = 1)
    (heigen : ∀ c, (Schwinger.hopData g m t).act Ω c = E₀ * Ω c)
    (hs : ∀ c ∉ gaussSector s, Ω c = 0)
    (hgap : ∀ y : (Fin (L + 1) → Bool) × (Fin L → ℤ) →₀ ℂ, (∀ c ∉ gaussSector s, y c = 0) →
      ∑ c ∈ y.support, conj (Ω c) * y c = 0 →
        (E₀ + Δ) * ∑' c, ‖y c‖ ^ 2 ≤ (Schwinger.hopData g m t).form y)
    (hother : ∀ y : (Fin (L + 1) → Bool) × (Fin L → ℤ) →₀ ℂ, (∀ c ∈ gaussSector s, y c = 0) →
      (E₀ + Δ) * ∑' c, ‖y c‖ ^ 2 ≤ (Schwinger.hopData g m t).form y)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ Ψ : ℓ²((Fin (L + 1) → Bool) × (Fin L → ℤ), ℂ),
      ‖Ψ‖ = 1 ∧ ‖Ψ - Ω‖ ≤ ε ∧ (∀ c ∉ gaussSector s, Ψ c = 0) ∧
      (∀ c l, 2 * (fluxCutoff L g κ Δ ε : ℤ) ≤ |c.2 l| → Ψ c = 0) ∧
      IsOpenMPS (L + 1) (2 * (4 * fluxCutoff L g κ Δ ε - 1)) (schwingerBondDim L g κ Δ ε)
        (fun c ↦ Ψ (chainConfig L (fluxCutoff L g κ Δ ε) c)) := by
  have hiff (c) : staticCharge (Schwinger.chain L) c = s ↔ c ∈ gaussSector s :=
    staticCharge_eq_iff
  refine exists_isOpenMPS_schwinger_of_cutoff hg hκ0 hκ hΔ
    (HopData.IsGappedGroundState.of_sector (staticCharge_perm (Schwinger.chain L) _ g m t) hnorm
      heigen (s := s) (fun c hc ↦ hs c ((hiff c).not.1 hc))
      (fun y hy ↦ hgap y fun c hc ↦ hy c ((hiff c).not.2 hc))
      fun y hy ↦ hother y fun c hc ↦ hy c ((hiff c).2 hc)) hs hε hε1
    (fluxCutoff_pos L g hκ0 hΔ hε hε1) (fluxCutoff_spec L hg hκ0 hΔ hε hε1)

/-- The cutoff grows at most with the logarithm of `24 (L + 1) / ε`. -/
private theorem fluxCutoff_le (hg : g ≠ 0) (hκ0 : 0 < κ) (hΔ : 0 < Δ) :
    ∃ C, 1 ≤ C ∧ ∀ (L : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 →
      (fluxCutoff L g κ Δ ε : ℝ) ≤ C * Real.log (24 * (L + 1) / ε) := by
  have hg0 : 0 < |g| := abs_pos.2 hg
  set a := √κ / |g| with ha
  have ha0 : 0 ≤ a := by positivity
  set b := 1 + 4 * κ / Δ with hb
  have hb1 : 1 ≤ b := le_add_of_nonneg_right (by positivity)
  set C₁ := 2 + Real.log b with hC₁
  have hC₁2 : 2 ≤ C₁ := le_add_of_nonneg_right (Real.log_nonneg hb1)
  refine ⟨C₁ + 8 * a * C₁ + 1, by nlinarith [mul_nonneg ha0 (by linarith : 0 ≤ C₁)],
    fun L ε hε hε1 ↦ ?_⟩
  set x := 24 * ((L : ℝ) + 1) / ε with hx
  set ℓ := Real.log x with hℓ
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hx0 : 0 < x := by positivity
  have hxL : (L : ℝ) + 1 ≤ x := by
    rw [hx, le_div_iff₀ hε]
    nlinarith
  have hℓ3 : 3 ≤ ℓ := three_le_log L hε hε1
  have h1 : cutoffLog L κ Δ ε ≤ C₁ * ℓ := by
    have h2 : 24 * ((L : ℝ) + 1) * (1 + 4 * L * κ / Δ) / ε ≤ x * (b * x) := by
      have h3 : 1 + 4 * L * κ / Δ ≤ b * x := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left hxL (by linarith))
        have : 0 ≤ 4 * κ / Δ := by positivity
        rw [hb, show 4 * L * κ / Δ = L * (4 * κ / Δ) by ring]
        nlinarith
      calc _ = x * (1 + 4 * L * κ / Δ) := by rw [hx]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 hx0.le
    have h4 : cutoffLog L κ Δ ε ≤ Real.log (x * (b * x)) :=
      Real.log_le_log (by positivity) h2
    rw [Real.log_mul hx0.ne' (by positivity), Real.log_mul (by positivity) hx0.ne'] at h4
    have h5 := mul_nonneg (Real.log_nonneg hb1) (by linarith : 0 ≤ ℓ - 1)
    rw [hC₁]
    linarith
  have h1' : 3 ≤ cutoffLog L κ Δ ε := hℓ3.trans (log_le_cutoffLog L hκ0 hΔ hε)
  refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
  have h2 : √(8 * √κ * cutoffLog L κ Δ ε / |g|) ≤ 8 * a * (C₁ * ℓ) + 1 := by
    rw [show 8 * √κ * cutoffLog L κ Δ ε / |g| = 8 * a * cutoffLog L κ Δ ε by rw [ha]; ring]
    have h3 : 0 ≤ 8 * a * cutoffLog L κ Δ ε := by positivity
    have h4 : 8 * a * cutoffLog L κ Δ ε ≤ 8 * a * (C₁ * ℓ) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  linarith

/-- **The growth of the bond dimension.** For fixed `g ≠ 0`, `κ > 0` and `Δ > 0` there is a constant
`C` such that for every length `L` and every accuracy `0 < ε ≤ 1` the bond dimension is at most
`x^{C log log x}`, `x = 24 (L + 1) / ε`: almost polynomial in the length and the inverse
accuracy. -/
theorem exists_schwingerBondDim_le (hg : g ≠ 0) (hκ0 : 0 < κ) (hΔ : 0 < Δ) :
    ∃ C, 0 < C ∧ ∀ (L : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 → (schwingerBondDim L g κ Δ ε : ℝ) ≤
      Real.exp (C * Real.log (24 * (L + 1) / ε) * Real.log (Real.log (24 * (L + 1) / ε))) := by
  obtain ⟨C₂, hC₂1, hC₂⟩ := fluxCutoff_le hg hκ0 hΔ
  obtain ⟨C, hC0, hC⟩ := exists_areaLawBondDim_le (θ := 2 * κ / Δ) (by positivity)
    (K := 8 * C₂) (by linarith)
  refine ⟨4 * C₂ + C, by linarith, fun L ε hε hε1 ↦ ?_⟩
  have hℓ3 := three_le_log L hε hε1
  have hΛ := hC₂ L ε hε hε1
  have hΛ0 := fluxCutoff_pos L g hκ0 hΔ hε hε1
  rw [schwingerBondDim]
  set Λ₀ := fluxCutoff L g κ Δ ε
  set ℓ := Real.log (24 * ((L : ℝ) + 1) / ε)
  have hF : ((4 * Λ₀ - 1 : ℕ) : ℝ) ≤ 4 * C₂ * ℓ := by
    have h2 : ((4 * Λ₀ - 1 : ℕ) : ℝ) ≤ ((4 * Λ₀ : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
    rw [Nat.cast_mul, Nat.cast_ofNat] at h2
    linarith
  have hD := hC (L + 1) (2 * (4 * Λ₀ - 1)) (24 * (L + 1) / ε) (ε / 4) (by omega) (by omega)
    (by positivity) hℓ3 (by rw [Nat.cast_mul, Nat.cast_ofNat]; linarith) (by
      push_cast
      rw [div_div_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]) hε.le)
    (by linarith)
  have hlam : 1 ≤ Real.log ℓ :=
    (Real.le_log_iff_exp_le (by linarith)).2 (Real.exp_one_lt_d9.le.trans (by linarith))
  have hFe : ((4 * Λ₀ - 1 : ℕ) : ℝ) ≤ Real.exp (4 * C₂ * ℓ * Real.log ℓ) := by
    refine hF.trans ((le_mul_of_one_le_right (by positivity) hlam).trans ?_)
    linarith [Real.add_one_le_exp (4 * C₂ * ℓ * Real.log ℓ)]
  rw [Nat.cast_mul]
  refine (mul_le_mul hFe hD (Nat.cast_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  change 4 * C₂ * ℓ * Real.log ℓ + C * ℓ * Real.log ℓ = _
  ring

end Main

end GroundStateMPS

end LGT
