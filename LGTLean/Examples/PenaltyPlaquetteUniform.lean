/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PenaltyPlaquetteSector
import LGTLean.Reduction.GaussPenaltyUniform

/-!
# Plaquettes from a Gauss-law penalty: an error per hop on a lattice of any size

The bosonic proposal of `LGT.PenaltyPlaquette` with at most `M` atoms on every link: the space is
`ℓ²` of the configurations `n : E → {0, …, M}`, the Gauss generators and the hops `a†_p a_q` are the
compressions of those of the Fock space, and a hop onto a link with `M` atoms vanishes. In contrast
to the sector of fixed atom number (`LGTLean.Examples.PenaltyPlaquetteSector`), whose constants grow
with the lattice, a hop has norm at most `M + 1`, and hops between disjoint pairs of links still
commute. The hypotheses of `LGT.GaussPenaltyUniform` hold with `z = 4 r` when at most `r` hops touch
each vertex (`localHops_box`).

With amplitudes `t_k / N₀`, `|t_k| ≤ A`, and `M + 1 ≤ C N₀` atoms, `N₀` the condensate occupation,
the error is `4800 r² |κ| (A C)³ / λ²` for `|κ|` hops: for each hop it depends neither on the
lattice nor on `N₀` (`exists_isometry_box`). The statements on eigenvalues are those of
`LGT.GaussPenaltyUniform.LocalHops`, applied to `localHops_box`.

**Scope restriction (at most `M` atoms on every link):** the source has the Fock space, on which the
hops are unbounded, and an occupation that stays near `N₀`. The electric energy of the proposal
(local scattering, lines 1809–1811) is not included. See
`docs/paper-gaps/zcr16_penalty_second_order.tex`.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312, `eq:HG` (lines 1749–1760),
`fig:Generation-of-plaquette` (lines 1815–1834) and `eq:modgauss` (lines 1842–1844).

## Main definitions

* `LGT.PenaltyPlaquette.box` — the configurations with at most `M` atoms on every link.
* `LGT.PenaltyPlaquette.gaussBox`, `LGT.PenaltyPlaquette.hopBox` — the Gauss generators and hops.

## Main results

* `LGT.PenaltyPlaquette.norm_hopBox_le`, `LGT.PenaltyPlaquette.commute_hopBox`.
* `LGT.PenaltyPlaquette.localHops_box` — the hypotheses of the uniform bound.
* `LGT.PenaltyPlaquette.exists_isometry_box` — the second-order Hamiltonian with an error per hop.
-/

namespace LGT

namespace PenaltyPlaquette

open Boson GaussPenalty GaussPenaltyBound GaussPenaltyUniform Compression Module.End

open scoped InnerProductSpace

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

variable (E) in
/-- The configurations with at most `M` atoms on every link. -/
def box (M : ℕ) : Finset (E → ℕ) :=
  Fintype.piFinset fun _ ↦ Finset.range (M + 1)

theorem mem_box {M : ℕ} {n : E → ℕ} : n ∈ box E M ↔ ∀ e, n e ≤ M := by
  simp [box]

variable (Λ : Lattice V E)

/-- The sum Gauss law `G_n` with integer charges on the space with at most `M` atoms on every
link: the compression of `LGT.PenaltyPlaquette.gauss`. Source: arXiv:1503.02312,
`eq:modgauss`. -/
noncomputable def gaussBox (d : V → ℤ) (M : ℕ) (v : V) :
    Module.End ℂ (EuclideanSpace ℂ (box E M)) :=
  compress (box E M) (gauss Λ (fun v ↦ (d v : ℂ)) v)

/-- The hop `a†_p a_q` with at most `M` atoms on every link: the compression of the hop of the
Fock space, which vanishes on configurations with `M` atoms on `p`. Source: arXiv:1503.02312,
`fig:Generation-of-plaquette`. -/
noncomputable def hopBox (M : ℕ) (p q : E) : Module.End ℂ (EuclideanSpace ℂ (box E M)) :=
  compress (box E M) (cr p * an q)

/-- The hop `k` between the links `p k` and `q k` touches the vertex `v`. -/
def Touches {κ : Type*} (p q : κ → E) (k : κ) (v : V) : Prop :=
  Λ.src (p k) = v ∨ Λ.dst (p k) = v ∨ Λ.src (q k) = v ∨ Λ.dst (q k) = v

/-- **A hop with at most `M` atoms on every link has norm at most `M + 1`.** -/
theorem norm_hopBox_le (M : ℕ) (p q : E) (x : EuclideanSpace ℂ (box E M)) :
    ‖hopBox M p q x‖ ≤ (M + 1) * ‖x‖ := by
  refine norm_compress_le_of_single (fun c _ ↦ hop_single p q c)
    (hop_injOn fun n h h0 ↦ h (by rw [h0, Boson.sq_zero, zero_mul])) (by positivity) fun c _ ↦ ?_
  have hc := mem_box.mp c.property
  have h1 : ((c : E → ℕ) - Boson.e q) p + 1 ≤ M + 1 := by
    rw [Pi.sub_apply]
    have := hc p
    omega
  have h3 : ∀ {n : ℕ}, n ≤ M + 1 → ‖Boson.sq n‖ ≤ √(M + 1) := fun {n} hn ↦ by
    rw [Boson.sq, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  rw [norm_mul]
  exact (mul_le_mul (h3 ((hc q).trans (Nat.le_succ M))) (h3 h1) (norm_nonneg _)
    (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (by positivity))

/-- **Hops between disjoint pairs of links commute**, also with at most `M` atoms on every
link. -/
theorem commute_hopBox (M : ℕ) {p q p' q' : E} (hpq : p ≠ q) (hpq' : p' ≠ q') (hpp : p ≠ p')
    (hpq₁ : p ≠ q') (hqp : q ≠ p') : Commute (hopBox M p q) (hopBox M p' q') := by
  have key : ∀ {p q p' q' : E}, p' ≠ q' → p' ≠ p → p' ≠ q →
      hopBox M p q * hopBox M p' q' =
        compress (box E M) (cr p * an q * (cr p' * an q')) := fun {p q p' q'} h1 h2 h3 ↦ by
    refine (compress_mul_of_forall fun c hc m hm hne c' hc' ↦ ?_).symm
    rw [hop_single, Finsupp.single_apply] at hne ⊢
    refine ite_eq_right_iff.mpr fun h ↦ absurd hc' ?_
    have hm' : c - Boson.e q' + Boson.e p' = m := by
      by_contra hcm
      exact hne (ite_eq_right (Ne.symm hcm))
    rw [mem_box] at hc hm ⊢
    push Not at hm
    obtain ⟨e, he⟩ := hm
    have hep : e = p' := by
      by_contra hep
      rw [← hm', add_e_apply_of_ne hep, Pi.sub_apply] at he
      have := hc e
      omega
    subst hep
    intro hall
    have h4 := hall e
    rw [h, add_e_apply_of_ne h2, sub_e_apply_of_ne h3] at h4
    omega
  rw [commute_iff_eq, key hpq' hpp.symm hqp.symm, key hpq hpp hpq₁]
  have h1 : Commute (cr p) (cr p') := cr_mul_cr p p'
  have h2 : Commute (cr p) (an q') := (an_mul_cr_of_ne hpq₁).symm
  have h3 : Commute (an q) (cr p') := an_mul_cr_of_ne hqp.symm
  have h4 : Commute (an q) (an q') := an_mul_an q q'
  rw [((h1.mul_right h2).mul_left (h3.mul_right h4)).eq]

/-! ### A family of hops -/

section Family

variable {κ : Type*} [Fintype κ] (p q : κ → E)

open Classical in
/-- The hops that share a vertex with the hop `k`, itself included. -/
noncomputable def neighbours (k : κ) : Finset κ :=
  Finset.univ.filter fun l ↦ ∃ v, Touches Λ p q k v ∧ Touches Λ p q l v

variable {Λ p q}

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem mem_neighbours {k l : κ} :
    l ∈ neighbours Λ p q k ↔ ∃ v, Touches Λ p q k v ∧ Touches Λ p q l v := by
  simp [neighbours]

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
open Classical in
/-- If at most `r` hops touch each vertex, a hop has at most `4 r` neighbours. -/
theorem card_neighbours_le {r : ℕ}
    (hr : ∀ v, (Finset.univ.filter fun l ↦ Touches Λ p q l v).card ≤ r) (k : κ) :
    (neighbours Λ p q k).card ≤ 4 * r := by
  have hsub : neighbours Λ p q k ⊆
      ({Λ.src (p k), Λ.dst (p k), Λ.src (q k), Λ.dst (q k)} : Finset V).biUnion fun v ↦
        Finset.univ.filter fun l ↦ Touches Λ p q l v := fun l hl ↦ by
    obtain ⟨v, hk, hl⟩ := mem_neighbours.mp hl
    refine Finset.mem_biUnion.mpr ⟨v, ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩⟩
    rcases hk with h | h | h | h <;> simp [h]
  exact (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le_card_mul _ _ r fun v _ ↦
    hr v).trans (Nat.mul_le_mul_right r Finset.card_le_four))

omit [Fintype V] [Fintype E] [DecidableEq E] [Fintype κ] in
private theorem shift_eq_zero {k : κ} {v : V} (h : ¬Touches Λ p q k v) :
    inc Λ v (p k) - inc Λ v (q k) = 0 := by
  simp only [Touches, not_or] at h
  simp [inc, h.1, h.2.1, h.2.2.1, h.2.2.2]

variable (h : HopFamily Λ κ) (d : V → ℤ) (M : ℕ)

/-- **The bosonic proposal satisfies the hypotheses of the uniform bound**, on the space with at
most `M` atoms on every link: hops `t_k a†_{p k} a_{q k}` with `|t_k| (M + 1) ≤ J`, at most `r` of
them touching each vertex. Every hop then has at most `4 r` neighbours, and none of the constants
involves the size of the lattice. Source: arXiv:1503.02312, `eq:HG` (lines 1749–1760),
`fig:Generation-of-plaquette` (lines 1815–1834) and `eq:modgauss` (lines 1842–1844). -/
theorem localHops_box {J : ℝ} (hJ0 : 0 ≤ J) (hJ : ∀ k, ‖h.amp k‖ * (M + 1) ≤ J) {r : ℕ}
    (hr : ∀ v, {l | Touches Λ h.p h.q l v}.ncard ≤ r) :
    LocalHops (gaussBox Λ d M) (fun k ↦ h.amp k • hopBox M (h.p k) (h.q k))
      (fun k v ↦ inc Λ v (h.p k) - inc Λ v (h.q k)) (neighbours Λ h.p h.q) (4 * r) J where
  isSymmetric_gauss v := isSymmetric_compress_diagEnd fun c _ ↦ by
    obtain ⟨z, hz⟩ := gauss_int Λ d v c
    rw [hz, map_intCast]
  commute_gauss v v' := by
    ext x c
    simp only [mul_apply_eq_comp, gaussBox, gauss, compress_diagEnd_apply]
    ring
  exists_int v μ hμ := by
    obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
    obtain ⟨c, hc⟩ : ∃ c, x c ≠ 0 := by
      by_contra hne
      push Not at hne
      exact hx.2 (by ext c; exact hne c)
    obtain ⟨z, hz⟩ := gauss_int Λ d v c
    have h1 := congrArg (fun y : EuclideanSpace ℂ (box E M) ↦ y c) hx.apply_eq_smul
    simp only [gaussBox, gauss, compress_diagEnd_apply, PiLp.smul_apply, smul_eq_mul, hz] at h1
    exact ⟨z, Complex.ofReal_injective ((mul_right_cancel₀ hc h1).symm.trans (by push_cast; rfl))⟩
  shifts k := (shifts_compress_diagEnd (shifts_hop Λ (fun v ↦ (d v : ℂ)) (h.ne k))).smul _
  shift_ne_zero k h0 := by
    have h1 := h.sum_sq k
    simp only [congrFun h0, Pi.zero_apply] at h1
    norm_num at h1
  isSymmetric_sum := h.isSymmetric_sum_smul fun k x y ↦ by
    rw [h.p_rev, h.q_rev]
    exact inner_compress_cr_mul_an _ _ _ x y
  commute k l hl := by
    have hsep : ∀ {e e' : E}, Touches Λ h.p h.q k (Λ.src e) → Touches Λ h.p h.q l (Λ.src e') →
        e ≠ e' := fun h1 h2 he ↦ hl (mem_neighbours.mpr ⟨_, h1, he ▸ h2⟩)
    have hP : ∀ k, Touches Λ h.p h.q k (Λ.src (h.p k)) := fun _ ↦ Or.inl rfl
    have hQ : ∀ k, Touches Λ h.p h.q k (Λ.src (h.q k)) := fun _ ↦ Or.inr (Or.inr (Or.inl rfl))
    exact ((commute_hopBox M (h.ne k) (h.ne l) (hsep (hP k) (hP l)) (hsep (hP k) (hQ l))
      (hsep (hQ k) (hP l))).smul_left _).smul_right _
  disjoint k l hl v := by
    by_cases hk : Touches Λ h.p h.q k v
    · exact Or.inr (shift_eq_zero fun hlv ↦ hl (mem_neighbours.mpr ⟨v, hk, hlv⟩))
    · exact Or.inl (shift_eq_zero hk)
  symm k l hl := by
    obtain ⟨v, h1, h2⟩ := mem_neighbours.mp hl
    exact mem_neighbours.mpr ⟨v, h2, h1⟩
  card_le := by
    classical
    refine card_neighbours_le fun v ↦ ?_
    rw [← Set.ncard_coe_finset]
    simpa using hr v
  norm_le k x := by
    rw [LinearMap.smul_apply, norm_smul]
    calc ‖h.amp k‖ * ‖hopBox M (h.p k) (h.q k) x‖ ≤ ‖h.amp k‖ * ((M + 1) * ‖x‖) := by
          gcongr
          exact norm_hopBox_le M _ _ x
      _ = ‖h.amp k‖ * (M + 1) * ‖x‖ := by ring
      _ ≤ J * ‖x‖ := by
          gcongr
          exact hJ k
  nonneg := hJ0

/-- The hops `V = Σ_k t_k a†_{p k} a_{q k}` with at most `M` atoms on every link. -/
noncomputable def HopFamily.boxHops : Module.End ℂ (EuclideanSpace ℂ (box E M)) :=
  ∑ k, h.amp k • hopBox M (h.p k) (h.q k)

/-- **The bosonic proposal to second order, uniformly in the lattice.** For hops of amplitudes
`t_k / N₀`, `|t_k| ≤ A`, with at most `M ≤ C N₀ - 1` atoms on every link and `4 r A C ≤ λ`, there is
a unitary `W` with `‖W (H_G + V) W⁻¹ - (H_G + T)‖ ≤ 4800 r² |κ| (A C)³ / λ²`, where `T` commutes
with `H_G = λ Σ_v G_v²` and equals `-(2 λ)⁻¹ P V² P` on the gauge-invariant subspace: an error per
hop that depends neither on the lattice nor on `N₀`. Source: arXiv:1503.02312,
lines 1749–1834. -/
theorem exists_isometry_box {A C : ℝ} (hA0 : 0 ≤ A) (hA : ∀ k, ‖h.amp k‖ ≤ A) {N₀ : ℕ}
    (hN₀ : 0 < N₀) (hM : (M + 1 : ℝ) ≤ C * N₀) {r : ℕ}
    (hr : ∀ v, {l | Touches Λ h.p h.q l v}.ncard ≤ r) {l : ℝ} (hl : 0 < l)
    (hlJ : 4 * r * (A * C) ≤ l) :
    ∃ (W : EuclideanSpace ℂ (box E M) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (box E M))
      (T : Module.End ℂ (EuclideanSpace ℂ (box E M))), T.IsSymmetric ∧
      Commute T (penalty (gaussBox Λ d M) (l : ℂ)) ∧
      (∀ x ∈ gaugeInvariant (gaussBox Λ d M), T x = -(((l * 2 : ℝ) : ℂ)⁻¹ •
        (gaugeInvariant (gaussBox Λ d M)).starProjection
          ((h.scale (N₀ : ℝ)⁻¹).boxHops M ((h.scale (N₀ : ℝ)⁻¹).boxHops M x)))) ∧
      ∀ x, ‖W ((penalty (gaussBox Λ d M) (l : ℂ) + (h.scale (N₀ : ℝ)⁻¹).boxHops M) (W.symm x)) -
          (penalty (gaussBox Λ d M) (l : ℂ) + T) x‖ ≤
        4800 * r ^ 2 * Fintype.card κ * (A * C) ^ 3 / l ^ 2 * ‖x‖ := by
  have hN : (0 : ℝ) < N₀ := by exact_mod_cast hN₀
  have h1 : (N₀ : ℝ)⁻¹ * (M + 1) ≤ C := by rwa [inv_mul_le_iff₀ hN, mul_comm]
  have hC : 0 ≤ C := le_trans (by positivity) h1
  have L := localHops_box (h.scale (N₀ : ℝ)⁻¹) d M (J := A * C) (by positivity) (fun k ↦ by
    rw [HopFamily.scale_amp, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      mul_comm (N₀ : ℝ)⁻¹, mul_assoc]
    exact mul_le_mul (hA k) h1 (by positivity) hA0) hr
  obtain ⟨W, hW⟩ := L.exists_isometry hl (by push_cast; linarith)
  refine ⟨W, _, L.isSymmetric_effective, L.commute_effective,
    fun x hx ↦ L.effective_apply hl two_ne_zero (h.scale (N₀ : ℝ)⁻¹).sum_sq_ofReal hx,
    fun x ↦ (hW x).trans_eq ?_⟩
  push_cast
  ring

end Family

end PenaltyPlaquette

end LGT
