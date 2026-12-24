/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Contraction
import LGTLean.Reduction.FluxTailBasis

/-!
# The magnetic and hopping terms as operators of definite charge on a link

Let a gauge system with untruncated links act on a space with a basis in which `U⁻¹ = U†`, and let
`N` be an operator of the link `l` for which the row `a` of `U_l` carries an integer charge of
modulus at most one. The magnetic and hopping terms

`Σ_p (β_p tr W_p + h.c.) + Σ_e (t_e ψ†_{src e} U_e ψ_{dst e} + h.c.)`

are `Σ_k (A_k + A_k†)` with `r²` operators `A_k` of norm at most `|β_p|` for every plaquette and
`r²` of norm at most `|t_e|` for every link, `r` the dimension of the representation of the link
variable, and every `A_k` carries a charge of `N` in `{0, 1, -1}`, which vanishes for the plaquettes
that do not contain `l` and the links other than `l`
(`LGT.GaugeSystem.exists_hasCharge_decomposition`). This is the hypothesis of
`LGT.FluxTail.tsum_abs_tail_le_of_hasCharge`, with `v = r² (Σ_{p ∋ l} |β_p| + |t_l|)`: the tail of
the flux on a link sees the terms at the link only.

Sources of the terms: arXiv:1409.3085v2, `Hint`, `mag`; arXiv:1503.02312v2, lines 450–530.

## Main results

* `LGT.GaugeSystem.exists_wilsonLoop_eq_sum`, `LGT.GaugeSystem.exists_fermionHopping_eq_sum`.
* `LGT.GaugeSystem.exists_hasCharge_decomposition`.
-/

open Matrix ManyBody

noncomputable section

namespace LGT

namespace GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*} {X M : Type*}
  [AddCommGroup M] [Module ℂ M] {b : Module.Basis X ℂ M} [∀ e, Ring (AL e)]
  [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  (S : GaugeSystem Λ D AL AM (Module.End ℂ M))

/-- **Every Wilson loop is a sum of `r²` contractions of definite charge on a given link**, for a
path that follows no link twice. -/
theorem exists_wilsonLoop_eq_sum [DecidableEq E]
    (hadj : ∀ e i j, IsAdjoint b (S.Urev e i j) (S.U e j i)) (hinv : ∀ e, (S.link e).IsInvertible)
    {l : E} {N : AL l} {w : n → ℤ} (hU : ∀ a a', HasCharge (S.linkEmb l N) (w a : ℂ) (S.U l a a'))
    (hUrev : ∀ a a', HasCharge (S.linkEmb l N) (-w a' : ℂ) (S.Urev l a a'))
    (hw : ∀ a, |w a| ≤ 1) {x : V} (p : Λ.Path x x) (hp : p.links.card = p.length) :
    ∃ (A A' : n × n → Module.End ℂ M) (κ : n × n → ℤ), ∑ k, A k = S.wilsonLoop p ∧
      ∑ k, A' k = S.wilsonLoop p.reverse ∧ (∀ k, IsAdjoint b (A k) (A' k)) ∧
        (∀ k, IsBoundedBy b (A k) 1) ∧ (∀ k, HasCharge (S.linkEmb l N) (κ k : ℂ) (A k)) ∧
          (∀ k, |κ k| ≤ 1) ∧ (l ∉ p.links → ∀ k, κ k = 0) := by
  obtain ⟨z, q, r, κ, hqr, h1, h2, h3⟩ := S.exists_append_hasCharge hU hUrev hw p hp
  have hadj' : ∀ k : n × n, IsAdjoint b (S.wilsonLine q k.1 k.2 * S.wilsonLine r k.2 k.1)
      (S.wilsonLine r.reverse k.1 k.2 * S.wilsonLine q.reverse k.2 k.1) := fun k ↦
    (S.isAdjoint_wilsonLine hadj q _ _).mul (S.isAdjoint_wilsonLine hadj r _ _)
  have hsum : ∑ k : n × n, S.wilsonLine q k.1 k.2 * S.wilsonLine r k.2 k.1 = S.wilsonLoop p := by
    rw [hqr, wilsonLoop, wilsonLine_append, Fintype.sum_prod_type]
    rfl
  refine ⟨_, _, fun k ↦ κ k.2, hsum, ?_, hadj', fun k ↦ ?_, fun k ↦ h3 _ _ _, fun k ↦ h1 _,
    fun hl k ↦ h2 hl _⟩
  · have := IsAdjoint.sum Finset.univ fun k _ ↦ hadj' k
    rw [hsum] at this
    exact this.unique (S.isAdjoint_wilsonLoop hadj p)
  · simpa using (S.isBoundedBy_wilsonLine hadj hinv q k.1 k.2).mul zero_le_one
      (S.isBoundedBy_wilsonLine hadj hinv r k.2 k.1)

variable [LinearOrder V] [Fintype V] {τ : ∀ v, AM v}

/-- **Every hopping term is a sum of `r²` contractions of definite charge on a given link**: the
charge of the row of the link variable on the link itself, zero on every other link. -/
theorem exists_fermionHopping_eq_sum
    (hadj : ∀ e i j, IsAdjoint b (S.Urev e i j) (S.U e j i)) (hinv : ∀ e, (S.link e).IsInvertible)
    (hτ : ∀ v, IsAdjoint b (S.matterEmb v (τ v)) (S.matterEmb v (τ v)))
    (hψ : ∀ v a, IsAdjoint b (S.creation v a) (S.annihilation v a))
    (hJ : ∀ v, (S.matter v).IsJWString (τ v)) (hc : ∀ v, (S.matter v).IsCAR)
    {l : E} {N : AL l} {w : n → ℤ} (hU : ∀ a a', HasCharge (S.linkEmb l N) (w a : ℂ) (S.U l a a'))
    (hw : ∀ a, |w a| ≤ 1) (e : E) :
    ∃ (A A' : n × n → Module.End ℂ M) (κ : n × n → ℤ),
      ∑ k, A k = S.fermionHopping τ (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e)) ∧
      ∑ k, A' k = S.fermionHopping τ (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e)) ∧
      (∀ k, IsAdjoint b (A k) (A' k)) ∧ (∀ k, IsBoundedBy b (A k) 1) ∧
      (∀ k, HasCharge (S.linkEmb l N) (κ k : ℂ) (A k)) ∧ (∀ k, |κ k| ≤ 1) ∧
      (e ≠ l → ∀ k, κ k = 0) := by
  classical
  have hsum : ∑ k : n × n, S.jwCreation τ (Λ.src e) k.1 *
      (S.U e k.1 k.2 * S.jwAnnihilation τ (Λ.dst e) k.2) =
        S.fermionHopping τ (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e)) := by
    simp only [Fintype.sum_prod_type, fermionHopping, dotProduct, mulVec, Finset.mul_sum,
      wilsonLine_forward, wilsonLine_nil, Matrix.mul_one]
  have hCadj : ∀ k : n × n, IsAdjoint b (S.jwCreation τ (Λ.src e) k.1 *
      (S.U e k.1 k.2 * S.jwAnnihilation τ (Λ.dst e) k.2)) (S.jwCreation τ (Λ.dst e) k.2 *
        S.Urev e k.2 k.1 * S.jwAnnihilation τ (Λ.src e) k.1) := fun k ↦
    (S.isAdjoint_jwCreation hτ hψ _ _).mul
      ((hadj _ _ _).symm.mul (S.isAdjoint_jwCreation hτ hψ _ _).symm)
  refine ⟨_, _, fun k ↦ if e = l then w k.1 else 0, hsum, ?_, hCadj, fun k ↦ ?_, fun k ↦ ?_,
    fun k ↦ ?_, fun he k ↦ by simp [he]⟩
  · have := IsAdjoint.sum Finset.univ fun k _ ↦ hCadj k
    rw [hsum] at this
    exact this.unique (S.isAdjoint_fermionHopping hτ hψ hadj _)
  · have hUb : IsBoundedBy b (S.U e k.1 k.2) 1 := by
      simpa using S.isBoundedBy_wilsonLine hadj hinv (.forward e (.nil (Λ.dst e))) k.1 k.2
    simpa using (S.isBoundedBy_jwCreation hτ hψ hJ hc _ _).mul zero_le_one
      (hUb.mul zero_le_one (S.isBoundedBy_jwAnnihilation hτ hψ hJ hc _ _))
  · have h1 : HasCharge (S.linkEmb l N) ((if e = l then w k.1 else 0 : ℤ) : ℂ)
        (S.U e k.1 k.2) := by
      by_cases he : e = l
      · subst he
        simpa using hU k.1 k.2
      · simp only [he, ite_false, Int.cast_zero]
        exact HasCharge.of_commute (S.link_commute (Ne.symm he) _ _)
    have h2 := (HasCharge.of_commute (𝕜 := ℂ)
      (S.commute_linkEmb_jwCreation (τ := τ) l N (Λ.src e) k.1)).mul
        (h1.mul (HasCharge.of_commute (𝕜 := ℂ)
          (S.commute_linkEmb_jwAnnihilation (τ := τ) l N (Λ.dst e) k.2)))
    rwa [zero_add, add_zero] at h2
  · split_ifs
    · exact hw _
    · simp

variable [DecidableEq E] [Fintype E] {P : Type*} [Fintype P]

/-- **The magnetic and hopping terms as operators of definite charge on a link.** Let `N` be an
operator of the link `l` for which the row `a` of `U_l` carries the charge `w a`, `|w a| ≤ 1`, and
let no plaquette follow a link twice. Then
`Σ_p (β_p tr W_p + h.c.) + Σ_e (t_e ψ† U_e ψ + h.c.) = Σ_k (A_k + A_k†)`, `k` a pair of colour
indices for every plaquette and every link, with `‖A_k‖ ≤ |β_p|` or `|t_e|`; `A_k` carries a charge
of `N` in `{0, 1, -1}`, equal to zero if `p` does not contain `l` or `e ≠ l`. -/
theorem exists_hasCharge_decomposition
    (hadj : ∀ e i j, IsAdjoint b (S.Urev e i j) (S.U e j i)) (hinv : ∀ e, (S.link e).IsInvertible)
    (hτ : ∀ v, IsAdjoint b (S.matterEmb v (τ v)) (S.matterEmb v (τ v)))
    (hψ : ∀ v a, IsAdjoint b (S.creation v a) (S.annihilation v a))
    (hJ : ∀ v, (S.matter v).IsJWString (τ v)) (hc : ∀ v, (S.matter v).IsCAR)
    {l : E} {N : AL l} {w : n → ℤ} (hU : ∀ a a', HasCharge (S.linkEmb l N) (w a : ℂ) (S.U l a a'))
    (hUrev : ∀ a a', HasCharge (S.linkEmb l N) (-w a' : ℂ) (S.Urev l a a'))
    (hw : ∀ a, |w a| ≤ 1) (plaq : P → Σ x : V, Λ.Path x x)
    (hp : ∀ p, (plaq p).2.links.card = (plaq p).2.length) (β : P → ℂ) (t : E → ℂ) :
    ∃ (A A' : P × n × n ⊕ E × n × n → Module.End ℂ M) (κ : P × n × n ⊕ E × n × n → ℤ),
      (∑ k, (A k + A' k) =
        ∑ p, (β p • S.wilsonLoop (plaq p).2 + star (β p) • S.wilsonLoop (plaq p).2.reverse) +
          (∑ e, t e • S.fermionHopping τ
              (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e)) +
            ∑ e, star (t e) • S.fermionHopping τ
              (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e)))) ∧
      (∀ k, IsAdjoint b (A k) (A' k)) ∧
      (∀ k, IsBoundedBy b (A k) (Sum.elim (fun k ↦ ‖β k.1‖) (fun k ↦ ‖t k.1‖) k)) ∧
      (∀ k, HasCharge (S.linkEmb l N) (κ k : ℂ) (A k)) ∧ (∀ k, |κ k| ≤ 1) ∧
      (∀ p k, l ∉ (plaq p).2.links → κ (.inl (p, k)) = 0) ∧
      ∀ e k, e ≠ l → κ (.inr (e, k)) = 0 := by
  choose B B' κ hB hB' hBadj hBb hBc hκ hκ0 using fun p ↦
    S.exists_wilsonLoop_eq_sum hadj hinv hU hUrev hw (plaq p).2 (hp p)
  choose C C' μ hC hC' hCadj hCb hCc hμ hμ0 using
    S.exists_fermionHopping_eq_sum hadj hinv hτ hψ hJ hc hU hw
  refine ⟨Sum.elim (fun k ↦ β k.1 • B k.1 k.2) (fun k ↦ t k.1 • C k.1 k.2),
    Sum.elim (fun k ↦ star (β k.1) • B' k.1 k.2) (fun k ↦ star (t k.1) • C' k.1 k.2),
    Sum.elim (fun k ↦ κ k.1 k.2) (fun k ↦ μ k.1 k.2), ?_, ?_, ?_, ?_, ?_,
    fun p k hl ↦ hκ0 p hl k, fun e k he ↦ hμ0 e he k⟩
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    congr 1
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← hB, ← hB', Finset.smul_sum, Finset.smul_sum, Finset.sum_add_distrib]
    · rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
      congr 1 <;> refine Finset.sum_congr rfl fun e _ ↦ ?_
      · rw [← hC, Finset.smul_sum]
      · rw [← hC', Finset.smul_sum]
  · rintro (k | k)
    · exact (hBadj k.1 k.2).smul _
    · exact (hCadj k.1 k.2).smul _
  · rintro (k | k)
    · simpa using (hBb k.1 k.2).smul (β k.1)
    · simpa using (hCb k.1 k.2).smul (t k.1)
  · rintro (k | k)
    · exact (hBc k.1 k.2).smul _
    · exact (hCc k.1 k.2).smul _
  · rintro (k | k)
    · exact hκ k.1 k.2
    · exact hμ k.1 k.2

end GaugeSystem

end LGT
