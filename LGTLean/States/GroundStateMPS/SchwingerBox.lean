/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Schwinger.Fermions
import LGTLean.States.GroundStateMPS.Chain

/-!
# The untruncated Schwinger model on a box of fluxes

The lattice Schwinger model with fermions on an open chain of `L + 1` sites and `L` links acts on
the square-summable functions of the occupations `n_v ∈ {0, 1}` and the integer fluxes `x_l ∈ ℤ`
(`LGT.Schwinger.hopData`). This file describes the model on the finite box of configurations with
`|x_l| < 2Λ₀` for every link as a chain of `L + 1` sites. The digit of the site `v` is the
occupation of `v` and the flux of the link to its right, `2 (4Λ₀ - 1)` levels
(`LGT.GroundStateMPS.chainConfig`); the last site has no link to its right, and its flux digit is
not used.

* The matrix of the Hamiltonian on the box is a sum of functions of one occupation or one flux and
  of the hopping terms `t_l ψ†_l U_l ψ_{l+1} + h.c.`, which act on two neighbouring sites and have
  norm `|t_l|` (`LGT.GroundStateMPS.boxMatrix_hopData`, `LGT.GroundStateMPS.norm_hopMatrix_le`). In
  the order of the chain there are no Jordan–Wigner signs.
* Gauss' law `n_v = x_v - x_{v-1} + s_v` with static charges `s` is a local law of the chain: the
  digit of a site determines the flux `x_{v-1} = x_v - n_v + s_v` of the link to its left
  (`LGT.GroundStateMPS.linkLaw_iff_mem_gaussSector`). A hop changes the flux of its link and keeps
  the flux that Gauss' law prescribes to the left of its left end
  (`LGT.GroundStateMPS.hopMatrix_ne_zero`).

For the model see Bañuls, Cichy, Cirac and Jansen, arXiv:1305.3765; there the fluxes are eliminated
by Gauss' law, here they are kept.

## Main definitions

* `LGT.GroundStateMPS.fluxBox`, `LGT.GroundStateMPS.chainConfig` — the box, and its configurations
  as those of the chain.
* `LGT.GroundStateMPS.hopMatrix` — the hopping term of a link.
* `LGT.GroundStateMPS.gaussSector` — the configurations that satisfy Gauss' law.

## Main results

* `LGT.GroundStateMPS.boxMatrix_hopData` — **the Hamiltonian on the box**.
* `LGT.GroundStateMPS.linkLaw_iff_mem_gaussSector` — **Gauss' law on the chain**.
-/

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator lp ComplexConjugate

noncomputable section

namespace LGT

namespace GroundStateMPS

open FluxTail FluxMatter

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

/-- The digit of the flux zero, for the unused flux digit of the last site. -/
def zeroFlux (hΛ₀ : 0 < Λ₀) : Fin (4 * Λ₀ - 1) :=
  ⟨2 * Λ₀ - 1, by omega⟩

theorem fluxValue_zeroFlux (hΛ₀ : 0 < Λ₀) : fluxValue Λ₀ (zeroFlux hΛ₀) = 0 := by
  rw [fluxValue, zeroFlux]
  simp only
  omega

/-- The flux of the link to the left of a site that Gauss' law with static charges `s` prescribes:
`x_{v-1} = x_v - n_v + s_v`. -/
def incomingFlux (Λ₀ : ℕ) (s : Fin (L + 1) → ℤ) (v : Fin (L + 1))
    (p : Bool × Fin (4 * Λ₀ - 1)) : ℤ :=
  fluxValue Λ₀ p.2 - (if p.1 then 1 else 0) + s v

/-- **Gauss' law is a local law of the chain**: the flux to the right of a site and the occupation
of the site determine the flux to its left. -/
theorem linkLaw_iff_mem_gaussSector (hΛ₀ : 0 < Λ₀) (s : Fin (L + 1) → ℤ)
    (i : (Fin (L + 1) → Bool) × (Fin L → Fin (4 * Λ₀ - 1))) :
    LinkLaw (fluxValue Λ₀) (incomingFlux Λ₀ s) 0 (zeroFlux hΛ₀) i ↔
      fluxBox L Λ₀ i ∈ gaussSector s := by
  refine forall_congr' fun v ↦ ?_
  have h1 : fluxValue Λ₀ (outgoing (zeroFlux hΛ₀) i.2 v) =
      if h : v.val < L then fluxValue Λ₀ (i.2 ⟨v.val, h⟩) else 0 := by
    induction v using Fin.lastCases with
    | last => simp [outgoing, fluxValue_zeroFlux]
    | cast l => simp [outgoing]
  have h2 : incoming (fluxValue Λ₀) 0 i.2 v =
      if h : 0 < v.val then fluxValue Λ₀ (i.2 ⟨v.val - 1, by omega⟩) else 0 := by
    induction v using Fin.cases with
    | zero => simp [incoming]
    | succ l => simp [incoming]
  rw [gaussCharge, divergence_chain, fluxBox_apply, incomingFlux, h1, h2, occNum]
  constructor <;> intro h <;> linarith

/-- A hop changes the flux of its link, and not the flux that Gauss' law prescribes to the left of
its left end. -/
theorem hopMatrix_ne_zero {a : ℂ} (s : Fin (L + 1) → ℤ) (v : Fin (L + 1))
    {p p' : Bool × Fin (4 * Λ₀ - 1) × Bool} (h : hopMatrix Λ₀ a p p' ≠ 0) :
    incomingFlux Λ₀ s v (p.1, p.2.1) = incomingFlux Λ₀ s v (p'.1, p'.2.1) ∧ p.2.1 ≠ p'.2.1 := by
  have key {p p' : Bool × Fin (4 * Λ₀ - 1) × Bool} (h : hopLeft Λ₀ a p p' ≠ 0) :
      incomingFlux Λ₀ s v (p.1, p.2.1) = incomingFlux Λ₀ s v (p'.1, p'.2.1) ∧
        p.2.1 ≠ p'.2.1 := by
    obtain ⟨⟨h1, -⟩, ⟨h2, -⟩, h3⟩ := hopLeft_ne_zero h
    refine ⟨?_, fun h4 ↦ ?_⟩
    · simp only [incomingFlux, h1, h2, h3]
      simp
    · rw [h4] at h3
      omega
  by_cases h1 : hopLeft Λ₀ a p p' = 0
  · have h2 : hopLeft Λ₀ a p' p ≠ 0 := fun h2 ↦ h (by
      rw [hopMatrix, Matrix.add_apply, conjTranspose_apply, h1, h2, star_zero, add_zero])
    exact ⟨(key h2).1.symm, (key h2).2.symm⟩
  · exact key h1

end GroundStateMPS

end LGT
