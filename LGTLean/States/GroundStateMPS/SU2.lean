/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU2Lattice.HoppingGap
import LGTLean.States.GroundStateMPS.ChainHopping

/-!
# Matrix product states for `SU(2)` lattice gauge theory in one space dimension

`SU(2)` lattice gauge theory with fermions on the open chain with the vertices `0, …, L`,

`H = (g²/2) Σ_l j_l (j_l + 1) + Σ_v m_v n_v + Σ_l (t_l ψ†_l U_l ψ_{l+1} + h.c.)`,

acts on the functions of the states of the vertices (four each) and of the basis states `|j, a, b⟩`
of the links, for all spins `j`. A configuration with the spins `j_l < 2Λ₀` is a configuration of a
chain of `L + 1` sites with the local dimension `4 Σ_{K < 4Λ₀} (K + 1)² ≤ 256 Λ₀³`: a site carries
the state of a vertex and of the link to its right (`LGT.GroundStateMPS.spinConfig`).

Let `Ω` be a normalized ground state of `H`, over the states of finite support with all static
charges, with a gap `Δ`. Its weight on spins `j_l ≥ 2Λ₀` is small
(`LGT.SU2Lattice.Untruncated.norm_cut_compl_spinBox_le`), the hopping terms are terms on the links
(`LGT.GroundStateMPS.exists_boxMatrix_interactionOp_eq_linkTerm`), and the area law for a bounded
interaction between unbounded one-site energies gives a matrix product state close to `Ω`
(`LGT.GroundStateMPS.exists_isOpenMPS_su2_of_cutoff`). Its bond dimension depends on the gap, on
`|t_l|` and on the logarithm of the local dimension, and not on the electric energies `~ g² Λ₀²`.

The theorem is the library's own. The gap is a hypothesis here, and it is one for all static
charges: a gap only among the gauge-invariant states does not suffice for this proof. Numerical
matrix product states for this model: Bañuls, Cichy, Cirac, Jansen and Kühn, arXiv:1707.06434.

## Main definitions

* `LGT.GroundStateMPS.spinDim` — the local dimension.
* `LGT.GroundStateMPS.spinConfig` — the basis state of a configuration of the chain.

## Main results

* `LGT.GroundStateMPS.exists_boxMatrix_chain` — the truncated Hamiltonian as a chain with terms on
  the links.
* `LGT.GroundStateMPS.exists_isOpenMPS_su2_of_cutoff` — **matrix product states for the ground
  state, for a given cutoff**.
-/

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator lp

noncomputable section

namespace LGT

namespace GroundStateMPS

open FluxTail GaugeSystem Schwinger SU2Lattice SU2Lattice.Untruncated SU2Irreps
  TNLean.MPS.AreaLaw

/-! ### The configurations with bounded spins as those of a chain -/

/-- The basis states `(K, a, b)`, `a, b ≤ K`, of a link with the spin `K/2 < 2Λ₀`. -/
abbrev SpinLabel (Λ₀ : ℕ) : Type := Σ K : Fin (4 * Λ₀), Fin ((K : ℕ) + 1) × Fin ((K : ℕ) + 1)

/-- The basis states of a link with a spin below the cutoff, among all basis states. -/
def spinLabel (Λ₀ : ℕ) : SpinLabel Λ₀ ↪ Σ K : ℕ, Fin (K + 1) × Fin (K + 1) :=
  ⟨fun s ↦ ⟨s.1, s.2⟩, by
    rintro ⟨⟨K, hK⟩, a⟩ ⟨⟨K', hK'⟩, a'⟩ h
    obtain rfl : K = K' := congrArg Sigma.fst h
    obtain rfl : a = a' := eq_of_heq (Sigma.mk.inj h).2
    rfl⟩

/-- **The local dimension of the chain**, `4 Σ_{K < 4Λ₀} (K + 1)²`: the four states of a vertex and
the basis states of a link with spin below `2Λ₀`. -/
def spinDim (Λ₀ : ℕ) : ℕ := Fintype.card ((Unit ⊕ Fin 2 ⊕ Unit) × SpinLabel Λ₀)

theorem spinDim_eq (Λ₀ : ℕ) : spinDim Λ₀ = 4 * ∑ K : Fin (4 * Λ₀), ((K : ℕ) + 1) ^ 2 := by
  simp [spinDim, SpinLabel, Fintype.card_sigma, pow_two]

theorem spinDim_pos {Λ₀ : ℕ} (hΛ₀ : 0 < Λ₀) : 1 ≤ spinDim Λ₀ :=
  Fintype.card_pos_iff.2 ⟨(.inl (), ⟨⟨0, by omega⟩, 0, 0⟩)⟩

/-- The local dimension is at most `256 Λ₀³`. -/
theorem spinDim_le (Λ₀ : ℕ) : spinDim Λ₀ ≤ 256 * Λ₀ ^ 3 := by
  rw [spinDim_eq]
  have h : ∑ K : Fin (4 * Λ₀), ((K : ℕ) + 1) ^ 2 ≤ 4 * Λ₀ * (4 * Λ₀) ^ 2 := by
    refine (Finset.sum_le_card_nsmul _ _ ((4 * Λ₀) ^ 2) fun K _ ↦
      Nat.pow_le_pow_left K.2 2).trans_eq ?_
    rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  calc _ ≤ 4 * (4 * Λ₀ * (4 * Λ₀) ^ 2) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

/-- The digits of the chain are the pairs of a state of a vertex and a state of the link to its
right. -/
def spinBasis (Λ₀ : ℕ) : Fin (spinDim Λ₀) ≃ (Unit ⊕ Fin 2 ⊕ Unit) × SpinLabel Λ₀ :=
  (Fintype.equivFin _).symm

/-- **The basis state of a configuration of the chain**: the digit of the site `v` is the state of
the vertex `v` and the state of the link to its right. The link digit of the last site, which has no
link to its right, is not used. -/
def spinConfig (L Λ₀ : ℕ) (c : Fin (L + 1) → Fin (spinDim Λ₀)) :
    (Fin (L + 1) → Unit ⊕ Fin 2 ⊕ Unit) × (Fin L → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)) :=
  linkBox L _ (spinLabel Λ₀) (chainCode (spinBasis Λ₀) L c).1

variable {L Λ₀ : ℕ}

theorem range_linkBox_spinLabel : Set.range (linkBox L (Unit ⊕ Fin 2 ⊕ Unit) (spinLabel Λ₀)) =
    spinBox (Fin (L + 1)) (Fin L) Λ₀ := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩ l
    exact (i.2 l).1.2
  · intro hx
    exact ⟨(x.1, fun l ↦ ⟨⟨(x.2 l).1, hx l⟩, (x.2 l).2⟩), rfl⟩

/-- The configurations of the chain give all basis states with the spins `j_l < 2Λ₀`. -/
theorem range_spinConfig (hΛ₀ : 0 < Λ₀) :
    Set.range (spinConfig L Λ₀) = spinBox (Fin (L + 1)) (Fin L) Λ₀ := by
  rw [← range_linkBox_spinLabel]
  refine Set.Subset.antisymm (Set.range_subset_iff.2 fun c ↦ ⟨_, rfl⟩)
    (Set.range_subset_iff.2 fun i ↦ ?_)
  refine ⟨(chainCode (spinBasis Λ₀) L).symm (i, ⟨⟨0, by omega⟩, 0, 0⟩), ?_⟩
  rw [spinConfig, Equiv.apply_symm_apply]

/-! ### The theorem for a given cutoff -/

variable {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ} {hD : ∀ g, (D g).det = 1}
  {g2 κ Δ : ℝ} {m : Fin (L + 1) → ℝ} {t : Fin L → ℂ}
  {Ω : ℓ²((Fin (L + 1) → Unit ⊕ Fin 2 ⊕ Unit) × (Fin L → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)), ℂ)}

theorem interactionBound_chain_le (hκ : ∀ l, ‖t l‖ ≤ κ) :
    interactionBound (P := Empty) Empty.elim t ≤ 8 * (L * κ) := by
  rw [interactionBound, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, zero_add]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact (Finset.sum_le_card_nsmul Finset.univ _ κ fun l _ ↦ hκ l).trans_eq (by simp)

variable (D hD t) in
/-- The hopping term `t_l ψ†_l U_l ψ_{l+1} + h.c.` of a link of the open chain. -/
abbrev chainHop (l : Fin L) :
    Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) (Fin (L + 1)) (Fin L)) :=
  (RepBasis.system D (normCoupling D hD) (chain L)).interactionOp (fun _ ↦ SU2Fermion.parity)
    (P := Empty) Empty.elim Empty.elim t (.inr l)

theorem interactionTerm_chain :
    interactionTerm D hD (chain L) (P := Empty) Empty.elim Empty.elim t =
    ∑ l, chainHop D hD t l := by
  rw [interactionTerm, ← GaugeSystem.sum_interactionOp, Fintype.sum_sum_type,
    Finset.univ_eq_empty, Finset.sum_empty, zero_add]

theorem isBoundedBy_chainHop (hκ : ∀ l, ‖t l‖ ≤ κ) (l : Fin L) :
    IsBoundedBy (orthoBasis _ _) (chainHop D hD t l) (8 * κ) := by
  have h := ((isBoundedBy_fermionHopping (D := D) (hD := hD) (Λ := chain L)
    (.forward l (.nil _))).smul (t l)).add ((isBoundedBy_fermionHopping (D := D) (hD := hD)
      (Λ := chain L) (.backward l (.nil _))).smul (star (t l)))
  refine fun y ↦ (h y).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [norm_star]
  linarith [hκ l]

/-- **The matrix of the truncated Hamiltonian on the open chain** is a sum of functions of one
variable and of terms on the links. -/
theorem exists_boxMatrix_chain (hκ0 : 0 ≤ κ) (hκ : ∀ l, ‖t l‖ ≤ κ) (hΛ₀ : 0 < Λ₀) :
    ∃ K : Fin L → Matrix ((Unit ⊕ Fin 2 ⊕ Unit) × SpinLabel Λ₀ × (Unit ⊕ Fin 2 ⊕ Unit))
        ((Unit ⊕ Fin 2 ⊕ Unit) × SpinLabel Λ₀ × (Unit ⊕ Fin 2 ⊕ Unit)) ℂ,
      (∀ l, (K l).IsHermitian) ∧ (∀ l, ‖K l‖ ≤ 8 * κ) ∧
      boxMatrix (linkBox L _ (spinLabel Λ₀)) (diagEnergy g2 m)
        (extend (orthoBasis _ _)
          (interactionTerm D hD (chain L) (P := Empty) Empty.elim Empty.elim t)) =
        diagonal (fun k : (Fin (L + 1) → Unit ⊕ Fin 2 ⊕ Unit) × (Fin L → SpinLabel Λ₀) ↦
          ((∑ v, m v * siteOccupation (k.1 v) +
            ∑ l, g2 / 2 * (((k.2 l).1 : ℝ) / 2 * (((k.2 l).1 : ℝ) / 2 + 1)) : ℝ) : ℂ)) +
          ∑ l, linkTerm l (K l) := by
  choose K hK hKH hKn using fun l ↦ exists_boxMatrix_interactionOp_eq_linkTerm
    (isUniformTheory (D := D) (hD := hD) (chain L)) (P := Empty) (plaq := Empty.elim)
    (β := Empty.elim) (t := t) (occ := fun y ↦ (siteOccupation y : ℤ)) (par := fun z ↦ (z.1 : ℤ))
    (fun y ↦ by rw [siteSign_eq, zpow_natCast]) (fun i j z z' hz ↦ by
      rcases eq_of_repr_U_ne_zero hz with h | h
      · refine ⟨0, ?_⟩
        have := h.1
        omega
      · refine ⟨-1, ?_⟩
        have := h.1
        omega) (spinLabel Λ₀) (fun _ ↦ .inl (), fun _ ↦ ⟨⟨0, by omega⟩, 0, 0⟩) l
    (by positivity : (0 : ℝ) ≤ 8 * κ) (isBoundedBy_chainHop hκ l)
  refine ⟨K, hKH, hKn, ?_⟩
  ext i j
  rw [boxMatrix_extend_apply (isBoundedBy_interactionTerm _ _ _), Matrix.add_apply,
    Matrix.sum_apply]
  congr 1
  · rw [diagonal_apply, diagonal_apply, diagEnergy_eq]
    rfl
  · rw [interactionTerm_chain, LinearMap.sum_apply, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← hK l, boxMatrix_extend_apply (isBoundedBy_chainHop hκ l)]
    simp [diagonal_apply]

/-- **The ground state of `SU(2)` lattice gauge theory in one space dimension is approximated by
matrix product states**, for every cutoff that satisfies an explicit condition. -/
theorem exists_isOpenMPS_su2_of_cutoff (hg : 0 < g2) (hκ0 : 0 < κ) (hκ : ∀ l, ‖t l‖ ≤ κ)
    (hΔ : 0 < Δ)
    (hΩ : IsGappedGroundStateIn (orthoBasis _ _) (chainHamiltonian D hD g2 m t) Set.univ Δ Ω)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hΛ₀ : 0 < Λ₀)
    (hsmall : 8 * √(96 * L) * (1 + 16 * L * κ / Δ) *
      Real.exp (-(2 * Λ₀ * Real.arsinh (√(g2 / (16 * κ)) * Λ₀ / 8))) ≤ ε) :
    ∃ Ψ, ‖Ψ‖ = 1 ∧ ‖Ψ - Ω‖ ≤ ε ∧ (∀ x ∉ spinBox (Fin (L + 1)) (Fin L) Λ₀, Ψ x = 0) ∧
      IsOpenMPS (L + 1) (spinDim Λ₀)
        (areaLawBondDim (L + 1) (spinDim Λ₀) (16 * κ / Δ) (ε / 4))
        (fun c ↦ Ψ (spinConfig L Λ₀ c)) := by
  have hb := isBoundedBy_interactionTerm (D := D) (hD := hD) (Λ := chain L) (P := Empty) Empty.elim
    Empty.elim t
  have hs := isAdjoint_interactionTerm (D := D) (hD := hD) (Λ := chain L) (P := Empty) Empty.elim
    Empty.elim t
  have hn := interactionBound_nonneg (P := Empty) Empty.elim t
  have hH : chainHamiltonian D hD g2 m t = diagOp (orthoBasis _ _) (diagEnergy g2 m) +
      interactionTerm D hD (chain L) (P := Empty) Empty.elim Empty.elim t :=
    hermitianHamiltonian_eq_add
  -- the weight beyond the cutoff
  have hE : IsEnergyBound (orthoBasis _ _) (chainHamiltonian D hD g2 m t)
      (groundEnergyOn (orthoBasis _ _) (chainHamiltonian D hD g2 m t) Set.univ) := fun y ↦
    groundEnergyOn_mul_le (isEnergyBound_neg hg.le _ _ m t) fun x hx ↦ absurd (Set.mem_univ x) hx
  have hW := isWindow_span_of_linear (A := actL2 (orthoBasis _ _) (chainHamiltonian D hD g2 m t))
    (ψ := fun _ : Unit ↦ Ω) (fun c x ↦ actL2_sum _ _ c _ x)
    ⟨fun _ ↦ hΩ.norm_eq_one, fun i j h ↦ absurd (Subsingleton.elim i j) h⟩ (fun _ ↦ hΩ.eigen)
    (fun _ ↦ le_rfl) (fun _ ↦ (add_zero _).ge) le_rfl
  have hη := norm_cut_compl_spinBox_le (D := D) (hD := hD) (Λ := chain L) (P := Empty)
    (fun p ↦ p.elim) hg hE hW (v := 4 * κ) (by positivity) (fun l ↦ by
      rw [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      linarith [hκ l]) hΛ₀ (by positivity) (Submodule.subset_span (Set.mem_range_self ()))
  rw [hΩ.norm_eq_one, mul_one, Fintype.card_fin, div_div, show 4 * (4 * κ) = 16 * κ by ring,
    ← range_linkBox_spinLabel] at hη
  rw [hH] at hΩ
  obtain ⟨K, hKH, hKn, hbox⟩ := exists_boxMatrix_chain (D := D) (hD := hD) (g2 := g2) (m := m)
    hκ0.le hκ hΛ₀
  obtain ⟨Ψ, h1, h2, h3, h4⟩ := exists_isOpenMPS_of_linkTerm_of_gap (spinBasis Λ₀)
    (isSelfAdjoint_extend hn hb hs) ((norm_extend_le hn hb).trans (interactionBound_chain_le hκ))
    hΔ (hΩ.isGappedGroundState hn hb hs) hη hε hε1 (le_of_eq_of_le (by ring) hsmall)
    (spinDim_pos hΛ₀) (⟨⟨0, by omega⟩, 0, 0⟩ : SpinLabel Λ₀)
    (f := fun v y ↦ m v * siteOccupation y)
    (h := fun _ z ↦ g2 / 2 * ((z.1 : ℝ) / 2 * ((z.1 : ℝ) / 2 + 1))) hKH
    (by positivity : 0 < 8 * κ) hKn hbox
  refine ⟨Ψ, h1, h2, fun x hx ↦ h3 x (by rwa [range_linkBox_spinLabel]), ?_⟩
  rw [show 2 * (8 * κ) / Δ = 16 * κ / Δ by ring] at h4
  exact h4

end GroundStateMPS

end LGT
