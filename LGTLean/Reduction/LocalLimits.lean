/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.UnitaryEquivalence
import LGTLean.Reduction.LimitVectors

/-!
# Closed spaces of local limits

For subspaces `W i` in finite volumes and a closed sector `M` in the limit,
`localLimitSpace` consists of those vectors in `M` that are local limits of vectors in
`W i`. Two completeness arguments give the tools to work with this space.

* If every accuracy is eventually achievable, a single family achieves all accuracies.
  The size parameter `P` tending to infinity is used only for the diagonal selection.
* Approximation by families with a limit in `M` gives a limit in `M` whenever the local
  norms converge. No rate, or bound on the dimension of the local spaces, is required.

This file belongs in QICLean together with `TendstoLocally`.
-/

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace LGT

variable {I : Type*} {l : Filter I} {H : I → Type*} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)] {𝒜 : Type*} [AddCommGroup 𝒜] [Module ℂ 𝒜]
  {v : ∀ i, 𝒜 →ₗ[ℂ] H i} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {u : 𝒜 →ₗ[ℂ] K} {M : Submodule ℂ K} {W : ∀ i, Submodule ℂ (H i)}
  {y y' : ∀ i, H i} {x x' : K}

namespace TendstoLocally

theorem sub (h : TendstoLocally l v u y x) (h' : TendstoLocally l v u y' x') :
    TendstoLocally l v u (fun i ↦ y i - y' i) (x - x') := by
  simpa only [neg_one_smul, sub_eq_add_neg] using h.add (h'.smul (-1))

theorem congr' (h : TendstoLocally l v u y x) (he : ∀ᶠ i in l, y i = y' i) :
    TendstoLocally l v u y' x := by
  intro ε hε
  obtain ⟨X, hx, hX⟩ := h ε hε
  exact ⟨X, hx, (hX.and he).mono fun i hi ↦ hi.2 ▸ hi.1⟩

theorem unique [l.NeBot] (hu : ∀ X, Tendsto (fun i ↦ ‖v i X‖) l (𝓝 ‖u X‖))
    (h : TendstoLocally l v u y x) (h' : TendstoLocally l v u y x') : x = x' := by
  have h₁ := (h.sub h').tendsto_norm hu
  simp only [sub_self, norm_zero] at h₁
  exact sub_eq_zero.1 (norm_eq_zero.1 (tendsto_nhds_unique h₁ tendsto_const_nhds))

/-- Polarization also gives convergence of the scalar products. -/
theorem tendsto_inner (hu : ∀ X, Tendsto (fun i ↦ ‖v i X‖) l (𝓝 ‖u X‖))
    (h : TendstoLocally l v u y x) (h' : TendstoLocally l v u y' x') :
    Tendsto (fun i ↦ ⟪y i, y' i⟫_ℂ) l (𝓝 ⟪x, x'⟫_ℂ) := by
  have hs : ∀ {z : ∀ i, H i} {t : K}, TendstoLocally l v u z t →
      Tendsto (fun i ↦ (‖z i‖ : ℂ) ^ 2) l (𝓝 ((‖t‖ : ℂ) ^ 2)) :=
    fun {_ _} hz ↦ ((Complex.continuous_ofReal.tendsto _).comp (hz.tendsto_norm hu)).pow 2
  simp only [inner_eq_sum_norm_sq_div_four]
  exact (((hs (h.add h')).sub (hs (h.sub h'))).add
    (((hs (h.sub (h'.smul Complex.I))).sub (hs (h.add (h'.smul Complex.I)))).mul_const
      Complex.I)).div_const 4

/-- **A single approximating family.** Each local approximant of `x` may have its own
nearby vectors in `W i`. Select them to converge to `x` simultaneously. -/
theorem exists_of_near {P : I → ℕ} (hP : Tendsto P l atTop)
    (hu : ∀ X, Tendsto (fun i ↦ ‖v i X‖) l (𝓝 ‖u X‖))
    (h : ∀ ε > 0, ∃ X, ‖x - u X‖ ≤ ε ∧ ∀ᶠ i in l, ∃ w ∈ W i, ‖v i X - w‖ ≤ ε) :
    ∃ y : ∀ i, H i, (∀ i, y i ∈ W i) ∧ TendstoLocally l v u y x := by
  classical
  obtain ⟨d, hd, hd₀, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose X hX hw using fun n ↦ h (d n) (hd₀ n)
  let p := fun i n ↦ ∃ w ∈ W i, ∀ k ≤ n, ‖w - v i (X k)‖ ≤ 4 * d k
  have hp : ∀ n, ∀ᶠ i in l, p i n := by
    intro n
    have h₁ : ∀ᶠ i in l, ∀ k ∈ Finset.range (n + 1),
        ‖v i (X n) - v i (X k)‖ < 3 * d k := by
      refine (eventually_all_finset _).2 fun k hk ↦ ?_
      have hk' := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
      have h₂ : ‖u (X n - X k)‖ < 3 * d k := by
        rw [map_sub, ← sub_add_sub_cancel (u (X n)) x]
        refine (norm_add_le _ _).trans_lt ?_
        rw [norm_sub_rev (u (X n))]
        linarith [hX n, hX k, hd.antitone hk', hd₀ k]
      simpa only [map_sub] using (hu (X n - X k)).eventually_lt_const h₂
    filter_upwards [h₁, hw n] with i h₂ ⟨w, hw₁, hw₂⟩
    refine ⟨w, hw₁, fun k hk ↦ ?_⟩
    rw [← sub_add_sub_cancel w (v i (X n))]
    rw [norm_sub_rev] at hw₂
    exact (norm_add_le _ _).trans (by
      linarith [h₂ k (Finset.mem_range.2 (Nat.lt_succ_of_le hk)), hd.antitone hk])
  let m := fun i ↦ Nat.findGreatest (p i) (P i)
  have hsel : ∀ i, ∃ w ∈ W i, p i (m i) → ∀ k ≤ m i, ‖w - v i (X k)‖ ≤ 4 * d k := by
    intro i
    by_cases h₁ : p i (m i)
    · obtain ⟨w, hw₁, hw₂⟩ := h₁
      exact ⟨w, hw₁, fun _ ↦ hw₂⟩
    · exact ⟨0, (W i).zero_mem, fun h₂ ↦ (h₁ h₂).elim⟩
  choose y hy hy' using hsel
  refine ⟨y, hy, fun ε hε ↦ ?_⟩
  obtain ⟨k, hk⟩ := (ht.eventually_lt_const (show 0 < ε / 4 by positivity)).exists
  refine ⟨X k, (hX k).trans (by linarith), ?_⟩
  filter_upwards [hp k, hP.eventually (eventually_ge_atTop k)] with i hi hki
  exact (hy' i (Nat.findGreatest_spec hki hi) k (Nat.le_findGreatest hki hi)).trans
    (by linarith)

end TendstoLocally

/-- **Completeness of local convergence.** An asymptotically local family for the core of
converging families has a limit in the same closed sector. -/
theorem IsAsymptoticallyLocal.exists_tendstoLocally [l.NeBot] [CompleteSpace K]
    (hu : ∀ X, Tendsto (fun i ↦ ‖v i X‖) l (𝓝 ‖u X‖)) (hM : IsClosed (M : Set K))
    (h : IsAsymptoticallyLocal l (familyVector l v u M) y) :
    ∃ x ∈ M, TendstoLocally l v u y x := by
  obtain ⟨d, hd, hd₀, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose w hw using fun n ↦ h (d n) (hd₀ n)
  choose z hz hz' using fun n ↦ (w n).property
  have hC : CauchySeq z := by
    refine cauchySeq_of_le_tendsto_0 (fun n ↦ d n + d n) ?_ (by simpa using ht.add ht)
    intro n m N hn hm
    rw [dist_eq_norm]
    refine le_of_tendsto (((hz' n).sub (hz' m)).tendsto_norm hu) ?_
    filter_upwards [hw n, hw m] with i hi hj
    change ‖(w n).val i - (w m).val i‖ ≤ _
    rw [← sub_add_sub_cancel ((w n).val i) (y i)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_sub_rev ((w n).val i)]
    exact add_le_add (hi.trans (hd.antitone hn)) (hj.trans (hd.antitone hm))
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨x, hM.mem_of_tendsto hx (.of_forall hz), fun ε hε ↦ ?_⟩
  obtain ⟨n, hn, hn'⟩ := ((Metric.tendsto_nhds.1 hx (ε / 2) (half_pos hε)).and
    (ht.eventually_le_const (half_pos hε))).exists
  obtain ⟨X, h₁, h₂⟩ := hz' n (ε / 2) (half_pos hε)
  refine ⟨X, ?_, ?_⟩
  · rw [dist_comm, dist_eq_norm] at hn
    rw [← sub_add_sub_cancel x (z n)]
    exact (norm_add_le _ _).trans (by linarith)
  · filter_upwards [hw n, h₂] with i hi hj
    change ‖y i - (w n).val i‖ ≤ d n at hi
    rw [← sub_add_sub_cancel (y i) ((w n).val i)]
    exact (norm_add_le _ _).trans (by linarith)

variable (l v u M W) in
/-- Vectors in `M` attainable by locally converging vectors in `W i`. -/
def localLimitSpace : Submodule ℂ K where
  carrier := {x | x ∈ M ∧ ∃ y : ∀ i, H i, (∀ i, y i ∈ W i) ∧ TendstoLocally l v u y x}
  zero_mem' := ⟨M.zero_mem, fun _ ↦ 0, fun i ↦ (W i).zero_mem, by
    simpa only [map_zero] using TendstoLocally.of_local (l := l) (v := v) (u := u) 0⟩
  add_mem' := by
    rintro x x' ⟨hx, y, hy, h⟩ ⟨hx', y', hy', h'⟩
    exact ⟨M.add_mem hx hx', _, fun i ↦ (W i).add_mem (hy i) (hy' i), h.add h'⟩
  smul_mem' := by
    rintro a x ⟨hx, y, hy, h⟩
    exact ⟨M.smul_mem _ hx, _, fun i ↦ (W i).smul_mem _ (hy i), h.smul a⟩

/-- The attainable vectors form a closed subspace. -/
theorem isClosed_localLimitSpace {P : I → ℕ} (hP : Tendsto P l atTop)
    (hu : ∀ X, Tendsto (fun i ↦ ‖v i X‖) l (𝓝 ‖u X‖)) (hM : IsClosed (M : Set K))
    (W : ∀ i, Submodule ℂ (H i)) : IsClosed (localLimitSpace l v u M W : Set K) := by
  have hle : localLimitSpace l v u M W ≤ M := fun _ hx ↦ hx.1
  refine isClosed_of_closure_subset fun x hx ↦ ⟨closure_minimal hle hM hx,
    TendstoLocally.exists_of_near hP hu ?_⟩
  intro ε hε
  obtain ⟨x', ⟨-, y, hy, h⟩, hx'⟩ := Metric.mem_closure_iff.1 hx (ε / 2) (half_pos hε)
  obtain ⟨X, hX, h₁⟩ := h (ε / 2) (half_pos hε)
  refine ⟨X, ?_, h₁.mono fun i hi ↦ ⟨y i, hy i, ?_⟩⟩
  · rw [dist_eq_norm] at hx'
    rw [← sub_add_sub_cancel x x']
    exact (norm_add_le _ _).trans (by linarith)
  · rw [norm_sub_rev]
    linarith

/-- **Local symmetries extend to the vacuum Hilbert space.** The local operators
are dense on the vacuum. If isometries in finite volume eventually agree with an
invertible relabelling of each local operator, then a unitary implements the same
relabelling on the limiting vectors, including limits of nonlocal excitations. -/
theorem exists_unitary_of_local_symmetry [l.NeBot] [CompleteSpace K]
    (hu : ∀ X, Tendsto (fun i ↦ ‖v i X‖) l (𝓝 ‖u X‖)) (hd : DenseRange u)
    (e : 𝒜 ≃ₗ[ℂ] 𝒜) (V : ∀ i, H i →ₗᵢ[ℂ] H i)
    (hV : ∀ X, ∀ᶠ i in l, V i (v i X) = v i (e X)) :
    ∃ U : K ≃ₗᵢ[ℂ] K, (∀ X, U (u X) = u (e X)) ∧ ∀ {y x}, TendstoLocally l v u y x →
      TendstoLocally l v u (fun i ↦ V i (y i)) (U x) := by
  have hi : ∀ X Y, ⟪u (e X), u (e Y)⟫_ℂ = ⟪u X, u Y⟫_ℂ := by
    intro X Y
    have ht := fun A B ↦ (TendstoLocally.of_local A).tendsto_inner hu
      (TendstoLocally.of_local B)
    refine tendsto_nhds_unique (ht (e X) (e Y)) ((ht X Y).congr' ?_)
    filter_upwards [hV X, hV Y] with i hX hY
    rw [← hX, ← hY, LinearIsometry.inner_map_map]
  obtain ⟨U, hU⟩ := ManyBody.exists_unitary_of_inner hd hd e hi
  refine ⟨U, hU, fun {y x} h ε hε ↦ ?_⟩
  obtain ⟨X, hx, hX⟩ := h ε hε
  refine ⟨e X, by rwa [← hU, ← map_sub, LinearIsometryEquiv.norm_map], ?_⟩
  filter_upwards [hV X, hX] with i h₁ h₂
  rwa [← h₁, ← map_sub, LinearIsometry.norm_map]

end LGT

end
