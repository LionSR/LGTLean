/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PenaltyPlaquetteRotor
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

With amplitudes `κ₀ / N₀` and `M + 1 ≤ C N₀` atoms, `N₀` the condensate occupation, the error is
`4800 r² |κ| (|κ₀| C)³ / λ²` for `|κ|` hops: for each hop it depends neither on the lattice nor on
`N₀` (`exists_isometry_box`). The statements on eigenvalues are those of
`LGT.GaussPenaltyUniform.LocalHops`, applied to `localHops_box`.

**Scope restriction (at most `M` atoms on every link):** the source has the Fock space, on which the
hops are unbounded, and an occupation that stays near `N₀`. The electric energy of the proposal
(local scattering, lines 1809–1811) is not included. See
`docs/paper-gaps/zcr16_penalty_second_order.tex`.

The section `LGT.Compression` states no gauge theory and belongs next to
`LGTLean.Examples.PenaltyPlaquetteSector`'s section of the same name; it moves with it.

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

namespace Compression

variable {X : Type*} [DecidableEq X] {s : Finset X}

/-- **The compression of a product**, when what `Z` moves out of `s` is not moved back by `Y`. -/
theorem compress_mul_of_forall {Y Z : Module.End ℂ (X →₀ ℂ)}
    (h : ∀ c ∈ s, ∀ m ∉ s, Z (Finsupp.single c 1) m ≠ 0 →
      ∀ c' ∈ s, Y (Finsupp.single m 1) c' = 0) :
    compress s (Y * Z) = compress s Y * compress s Z := by
  ext x c'
  rw [Module.End.mul_apply, compress_apply, compress_apply]
  simp only [compress_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hlin : ∀ f : X →₀ ℂ, Y f c' = f.sum fun m z ↦ z * Y (Finsupp.single m 1) c' := fun f ↦ by
    conv_lhs => rw [← Finsupp.sum_single f]
    rw [Finsupp.sum, map_sum, Finsupp.finsetSum_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
  rw [Module.End.mul_apply, hlin, Finsupp.sum, Finset.sum_mul]
  set f := Z (Finsupp.single (c : X) 1)
  have h1 : ∑ m ∈ f.support, f m * Y (Finsupp.single m 1) c' * x c =
      ∑ m ∈ s, f m * Y (Finsupp.single m 1) c' * x c := by
    refine (Finset.sum_subset Finset.subset_union_left fun m _ hm ↦ ?_).trans
      (Finset.sum_subset (Finset.subset_union_right (s₁ := f.support)) fun m _ hm ↦ ?_).symm
    · rw [Finsupp.notMem_support_iff.mp hm, zero_mul, zero_mul]
    · by_cases hf : f m = 0
      · rw [hf, zero_mul, zero_mul]
      · rw [h c c.property m hm hf c' c'.property, mul_zero, zero_mul]
  rw [h1, ← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- **Compression preserves the shift relation with diagonal generators**, for every operator:
matrix elements that are left out do not matter. -/
theorem shifts_compress_diagEnd {ι : Type*} {g : ι → X → ℂ} {Y : Module.End ℂ (X →₀ ℂ)}
    {δ : ι → ℂ} (h : GaussPenalty.Shifts (fun n ↦ diagEnd (g n)) Y δ) :
    GaussPenalty.Shifts (fun n ↦ compress s (diagEnd (g n))) (compress s Y) δ := by
  intro n
  ext x c'
  have h1 : ∀ c : s, g n c' * Y (Finsupp.single (c : X) 1) c' =
      Y (Finsupp.single (c : X) 1) c' * (g n c + δ n) := fun c ↦ by
    have h2 := DFunLike.congr_fun (LinearMap.congr_fun (h n) (Finsupp.single (c : X) 1)) (c' : X)
    simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
      Module.End.one_apply, diagEnd_single, diagEnd_apply, mul_one] at h2
    rw [h2, ← Finsupp.smul_single_one, ← add_smul, map_smul, Finsupp.smul_apply, smul_eq_mul,
      mul_comm]
  rw [Module.End.mul_apply, compress_diagEnd_apply, compress_apply, Module.End.mul_apply,
    compress_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, PiLp.add_apply,
    PiLp.smul_apply, compress_diagEnd_apply, smul_eq_mul, ← add_mul, ← mul_assoc, ← mul_assoc,
    h1 c]

end Compression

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

omit [Fintype E] in
theorem hop_single (p q : E) (c : E → ℕ) :
    (cr p * an q) (Finsupp.single c 1) =
      Finsupp.single (c - Boson.e q + Boson.e p)
        (Boson.sq ((c - Boson.e q) p + 1) * Boson.sq (c q)) := by
  rw [Module.End.mul_apply, an_single, cr_single, mul_one]

/-- **A hop with at most `M` atoms on every link has norm at most `M + 1`.** -/
theorem norm_hopBox_le (M : ℕ) (p q : E) (x : EuclideanSpace ℂ (box E M)) :
    ‖hopBox M p q x‖ ≤ (M + 1) * ‖x‖ := by
  refine norm_compress_le_of_single (σ := fun c ↦ c - Boson.e q + Boson.e p)
    (w := fun c ↦ Boson.sq ((c - Boson.e q) p + 1) * Boson.sq (c q))
    (fun c _ ↦ hop_single p q c) (fun c _ c' _ hc hc' h ↦ ?_) (by positivity) fun c _ ↦ ?_
  · have hq : ∀ {n : E → ℕ}, Boson.sq ((n - Boson.e q) p + 1) * Boson.sq (n q) ≠ 0 → n q ≠ 0 :=
      fun {n} hn h0 ↦ hn (by rw [h0, Boson.sq_zero, mul_zero])
    have h1 := congrArg (· - Boson.e p) h
    simp only [add_e_sub_e] at h1
    rw [← sub_e_add_e (hq hc), h1, sub_e_add_e (hq hc')]
  · have hc := mem_box.mp c.property
    have h1 : ((c : E → ℕ) - Boson.e q) p + 1 ≤ M + 1 := by
      rw [Pi.sub_apply]
      have := hc p
      omega
    have h2 : (c : E → ℕ) q ≤ M + 1 := (hc q).trans (Nat.le_succ M)
    have h3 : ∀ {n : ℕ}, n ≤ M + 1 → ‖Boson.sq n‖ ≤ √(M + 1) := fun {n} hn ↦ by
      rw [Boson.sq, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
    calc ‖Boson.sq (((c : E → ℕ) - Boson.e q) p + 1) * Boson.sq ((c : E → ℕ) q)‖
        ≤ √(M + 1) * √(M + 1) := by
          rw [norm_mul]
          exact mul_le_mul (h3 h1) (h3 h2) (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = M + 1 := Real.mul_self_sqrt (by positivity)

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
      exact hne (ite_eq_right hcm)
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
    rw [← h, add_e_apply_of_ne h2, sub_e_apply_of_ne h3] at h4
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

/-- **The bosonic proposal satisfies the hypotheses of the uniform bound.** Hops
`w_k a†_{p k} a_{q k}` between links meeting `a k, b k` and `b k, c k` with `a k ≠ c k`, closed
under reversal with conjugate amplitudes, at most `r` of them touching each vertex, on the
space with at most `M` atoms on every link, with `|w_k| (M + 1) ≤ J`. Every hop then has at most
`4 r` neighbours, and none of the constants involves the size of the lattice. Source:
arXiv:1503.02312, `eq:HG` (lines 1749–1760), `fig:Generation-of-plaquette` (lines 1815–1834) and
`eq:modgauss` (lines 1842–1844). -/
theorem localHops_box (d : V → ℤ) (M : ℕ) (w : κ → ℂ) (a b c : κ → V) (hpq : ∀ k, p k ≠ q k)
    (hac : ∀ k, a k ≠ c k)
    (hp : ∀ k v, inc Λ v (p k) = (if v = a k then 1 else 0) + (if v = b k then 1 else 0))
    (hq : ∀ k v, inc Λ v (q k) = (if v = b k then 1 else 0) + (if v = c k then 1 else 0))
    (σ : κ ≃ κ) (hσ : ∀ k, p (σ k) = q k ∧ q (σ k) = p k)
    (hw : ∀ k, w (σ k) = starRingEnd ℂ (w k)) {J : ℝ} (hJ0 : 0 ≤ J)
    (hJ : ∀ k, ‖w k‖ * (M + 1) ≤ J) {r : ℕ}
    (hr : ∀ v, {l | Touches Λ p q l v}.ncard ≤ r) :
    LocalHops (gaussBox Λ d M) (fun k ↦ w k • hopBox M (p k) (q k))
      (fun k v ↦ inc Λ v (p k) - inc Λ v (q k)) (neighbours Λ p q) (4 * r) J where
  isSymmetric_gauss v := isSymmetric_compress_diagEnd fun c _ ↦ by
    obtain ⟨z, hz⟩ := gauss_int Λ d v c
    rw [hz, map_intCast]
  commute_gauss v v' := by
    ext x c
    simp only [Module.End.mul_apply, gaussBox, gauss, compress_diagEnd_apply]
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
  shifts k v := by
    have h := shifts_compress_diagEnd (s := box E M) (shifts_hop Λ (fun v ↦ (d v : ℂ)) (hpq k)) v
    rw [mul_smul_comm, smul_mul_assoc]
    exact congrArg (w k • ·) h
  shift_ne_zero k h0 := by
    have h1 := sum_sq_shift Λ (hac k) (hp k) (hq k)
    simp only [congrFun h0, Pi.zero_apply] at h1
    norm_num at h1
  isSymmetric_sum x y := by
    simp only [LinearMap.sum_apply, sum_inner, inner_sum, LinearMap.smul_apply]
    rw [← Equiv.sum_comp σ (fun k ↦ ⟪x, w k • hopBox M (p k) (q k) y⟫_ℂ)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [(hσ k).1, (hσ k).2, hw, inner_smul_left, inner_smul_right]
    congr 1
    exact inner_compress (fun c c' ↦ hop_apply_single_eq_conj (p k) (q k) c c') x y
  commute k l hl := by
    have hsep : ∀ {e e' : E}, Touches Λ p q k (Λ.src e) → Touches Λ p q l (Λ.src e') →
        e ≠ e' := fun h1 h2 he ↦ hl (mem_neighbours.mpr ⟨_, h1, he ▸ h2⟩)
    have hP : ∀ k, Touches Λ p q k (Λ.src (p k)) := fun _ ↦ Or.inl rfl
    have hQ : ∀ k, Touches Λ p q k (Λ.src (q k)) := fun _ ↦ Or.inr (Or.inr (Or.inl rfl))
    exact ((commute_hopBox M (hpq k) (hpq l) (hsep (hP k) (hP l)) (hsep (hP k) (hQ l))
      (hsep (hQ k) (hP l))).smul_left _).smul_right _
  disjoint k l hl v := by
    by_cases hk : Touches Λ p q k v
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
    calc ‖w k‖ * ‖hopBox M (p k) (q k) x‖ ≤ ‖w k‖ * ((M + 1) * ‖x‖) := by
          gcongr
          exact norm_hopBox_le M _ _ x
      _ = ‖w k‖ * (M + 1) * ‖x‖ := by ring
      _ ≤ J * ‖x‖ := by
          gcongr
          exact hJ k
  nonneg := hJ0

/-- **The bosonic proposal to second order, uniformly in the lattice.** For hops of amplitude
`κ₀ / N₀` with at most `M ≤ C N₀ - 1` atoms on every link and `4 r |κ₀| C ≤ λ`, there is a unitary
`W` with `‖W (H_G + V) W⁻¹ - (H_G + T)‖ ≤ 4800 r² |κ| (|κ₀| C)³ / λ²`, where `T` commutes with
`H_G = λ Σ_v G_v²` and equals `-(2 λ)⁻¹ P V² P` on the gauge-invariant subspace: an error per hop
that depends neither on the lattice nor on `N₀`. Source: arXiv:1503.02312, lines 1749–1834. -/
theorem exists_isometry_box (d : V → ℤ) (M : ℕ) {κ₀ C : ℝ} {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hM : (M + 1 : ℝ) ≤ C * N₀) (a b c : κ → V) (hpq : ∀ k, p k ≠ q k) (hac : ∀ k, a k ≠ c k)
    (hp : ∀ k v, inc Λ v (p k) = (if v = a k then 1 else 0) + (if v = b k then 1 else 0))
    (hq : ∀ k v, inc Λ v (q k) = (if v = b k then 1 else 0) + (if v = c k then 1 else 0))
    (σ : κ ≃ κ) (hσ : ∀ k, p (σ k) = q k ∧ q (σ k) = p k) {r : ℕ}
    (hr : ∀ v, {l | Touches Λ p q l v}.ncard ≤ r) {l : ℝ} (hl : 0 < l)
    (hlJ : 4 * r * (|κ₀| * C) ≤ l) :
    ∃ (W : EuclideanSpace ℂ (box E M) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (box E M))
      (T : Module.End ℂ (EuclideanSpace ℂ (box E M))), T.IsSymmetric ∧
      Commute T (penalty (gaussBox Λ d M) (l : ℂ)) ∧
      (∀ x ∈ gaugeInvariant (gaussBox Λ d M), T x = -(((l * 2 : ℝ) : ℂ)⁻¹ •
        (gaugeInvariant (gaussBox Λ d M)).starProjection
          ((∑ k, ((κ₀ / N₀ : ℝ) : ℂ) • hopBox M (p k) (q k))
            ((∑ k, ((κ₀ / N₀ : ℝ) : ℂ) • hopBox M (p k) (q k)) x)))) ∧
      ∀ x, ‖W ((penalty (gaussBox Λ d M) (l : ℂ) +
            ∑ k, ((κ₀ / N₀ : ℝ) : ℂ) • hopBox M (p k) (q k)) (W.symm x)) -
          (penalty (gaussBox Λ d M) (l : ℂ) + T) x‖ ≤
        4800 * r ^ 2 * Fintype.card κ * (|κ₀| * C) ^ 3 / l ^ 2 * ‖x‖ := by
  have hN : (0 : ℝ) < N₀ := by exact_mod_cast hN₀
  have hC : 0 ≤ C := by
    by_contra hneg
    have := mul_neg_of_neg_of_pos (not_le.mp hneg) hN
    have : (0 : ℝ) ≤ M := M.cast_nonneg
    linarith
  have L := localHops_box (Λ := Λ) d M (fun _ : κ ↦ ((κ₀ / N₀ : ℝ) : ℂ)) a b c hpq hac hp hq σ hσ
    (fun _ ↦ (Complex.conj_ofReal _).symm) (J := |κ₀| * C) (by positivity) (fun _ ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hN, div_mul_eq_mul_div,
        div_le_iff₀ hN, mul_assoc]
      exact mul_le_mul_of_nonneg_left hM (abs_nonneg _)) hr
  have hc : ∀ k, ∑ v, (inc Λ v (p k) - inc Λ v (q k)) ^ 2 = ((2 : ℝ) : ℂ) := fun k ↦ by
    rw [sum_sq_shift Λ (hac k) (hp k) (hq k)]
    norm_num
  obtain ⟨W, hW⟩ := L.exists_isometry hl (by push_cast; linarith)
  refine ⟨W, _, L.isSymmetric_effective, L.commute_effective,
    fun x hx ↦ L.effective_apply hl two_ne_zero hc hx, fun x ↦ (hW x).trans_eq ?_⟩
  push_cast
  ring

end Family

end PenaltyPlaquette

end LGT
