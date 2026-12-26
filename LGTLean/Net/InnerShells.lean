/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BadShellLaw
import LGTLean.Net.InnerBox
import LGTLean.Net.ShellIteration
import LGTLean.Net.ShellScales

/-!
# Good shells in a box inside of a larger system

A box of cubic cells inside of a larger system, for example of a torus, whose other elements touch
the box only in links of its surface.

* `LGT.CubicCells.outerChains_congr_of_isBox`, `LGT.CubicCells.mean_congr_of_isBox`: a good shell in
  the interior of the box decouples its inside from everything outside, also from the elements
  outside of the box. *Proof:* what the elements outside of the box span on the surface of the box
  is also spanned if all links of the surface are open, so the statement for the box applies.
* `LGT.CubicCells.abs_mean_sub_mean_le`: **the influence of the outside on a function of several
  cells**, at most `2 B (N ∑_{i ∈ K_N} (P'(i open) - P(i open)) + ∏ ε_i)`, for a function of the
  cells in the sub-box `K_0` with conditional means of the absolute value of at most `B`, where `N`
  shells between `K_0` and `K_N` are not good with probabilities of at most `ε_i`.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset LGT.Ising LGT.SpinClusters LGT.Linking

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.CubicCells

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {n : Fin 3 → ℕ}
  {S : E → Finset V} {ι : BoxLink n ↪ V} {j : BoxPlaq n ⊕ BoxLink n ↪ E}

/-- The links in the surface of the box as cells. -/
def surfaceCells (n : Fin 3 → ℕ) : Finset (BoxPlaq n ⊕ BoxLink n) :=
  (univ.filter fun l : BoxLink n ↦ IsBoundary l).map (linkEmb n)

theorem notMem_cellsIn_of_mem_surfaceCells {lo hi : Fin 3 → ℕ} (hn : ∀ i, 0 < lo i ∧ hi i < n i)
    {e : BoxPlaq n ⊕ BoxLink n} (he : e ∈ surfaceCells n) : e ∉ cellsIn lo hi := fun h1 ↦ by
  obtain ⟨l, hl, rfl⟩ := mem_map.1 he
  obtain ⟨i, hi, h2⟩ := (mem_filter.1 hl).2
  have h3 := mem_cellsIn_inr.1 h1 i
  rw [ite_eq_right hi] at h3
  have := hn i
  omega

omit [Fintype E] in
private theorem union_sdiff_aux {A K F : Finset E} (h : ∀ e ∈ F, e ∉ K) :
    (A \ K ∪ F) \ K = A \ K ∪ F := by
  ext e
  have h1 := h e
  simp only [mem_union, Finset.mem_sdiff]
  tauto

omit [Fintype E] in
private theorem union_inter_aux {A K K' F : Finset E} (h : ∀ e ∈ F, e ∉ K') :
    (A \ K ∪ F) ∩ (K' \ K) = A ∩ (K' \ K) := by
  ext e
  have h1 := h e
  simp only [mem_union, mem_inter, Finset.mem_sdiff]
  tauto

/-- In the box: with a good shell the chains on `K` do not change if all links of the surface are
opened. -/
theorem outerChains_surface {lo hi lo' hi' : Fin 3 → ℕ} (hn : ∀ i, 0 < lo' i ∧ hi' i < n i)
    (hK : ∀ i, lo' i < lo i ∧ hi i < hi' i) {ζ ζ' : Finset (BoxPlaq n ⊕ BoxLink n)}
    (hζ : ζ ∩ (cellsIn lo' hi' \ cellsIn lo hi) ∈ goodShells lo hi lo' hi')
    (h : ζ ∩ (cellsIn lo' hi' \ cellsIn lo hi) = ζ' ∩ (cellsIn lo' hi' \ cellsIn lo hi)) :
    openSpan (boxSet n) (ζ \ cellsIn lo hi ∪ surfaceCells n) ⊓
        supportedOn (ZMod 2) (linksIn lo hi) =
      openSpan (boxSet n) (ζ' \ cellsIn lo hi) ⊓ supportedOn (ZMod 2) (linksIn lo hi) := by
  have hn' : ∀ i, 0 < lo i ∧ hi i < n i := fun i ↦
    ⟨(hn i).1.trans (hK i).1, (hK i).2.trans (hn i).2⟩
  have h2 := union_inter_aux (A := ζ) (K := cellsIn lo hi) fun e he ↦
    notMem_cellsIn_of_mem_surfaceCells hn he
  have h3 := outerChains_congr_of_isGood (fun i ↦ (hn i).2.le) hK (h2.symm ▸ hζ) (h2.trans h)
  rw [outerChains, outerChains, union_sdiff_aux fun e he ↦
    notMem_cellsIn_of_mem_surfaceCells hn' he] at h3
  exact h3

/-- **A good shell in the interior of the box determines the chains that everything outside
spans.** -/
theorem outerChains_congr_of_isBox (hbox : IsBox (boxSet n) S ι j)
    (hout : ∀ e, (∀ e', j e' ≠ e) → ∀ l, ι l ∈ S e → IsBoundary l) {lo hi lo' hi' : Fin 3 → ℕ}
    (hn : ∀ i, 0 < lo' i ∧ hi' i < n i) (hK : ∀ i, lo' i < lo i ∧ hi i < hi' i) {η η' : Finset E}
    (hη : innerPart j η ∩ (cellsIn lo' hi' \ cellsIn lo hi) ∈ goodShells lo hi lo' hi')
    (h : innerPart j η ∩ (cellsIn lo' hi' \ cellsIn lo hi) =
      innerPart j η' ∩ (cellsIn lo' hi' \ cellsIn lo hi)) :
    outerChains S ((cellsIn lo hi).map j) (ι '' linksIn lo hi) η =
      outerChains S ((cellsIn lo hi).map j) (ι '' linksIn lo hi) η' := by
  have key : ∀ ζ ζ' : Finset E,
      innerPart j ζ ∩ (cellsIn lo' hi' \ cellsIn lo hi) ∈ goodShells lo hi lo' hi' →
      innerPart j ζ ∩ (cellsIn lo' hi' \ cellsIn lo hi) =
        innerPart j ζ' ∩ (cellsIn lo' hi' \ cellsIn lo hi) →
      outerChains S ((cellsIn lo hi).map j) (ι '' linksIn lo hi) ζ ≤
        outerChains S ((cellsIn lo hi).map j) (ι '' linksIn lo hi) ζ' := fun ζ ζ' hζ hζζ ↦
    (hbox.outerChains_le (B := {l | IsBoundary l}) hout (F := surfaceCells n)
      (fun l hl ↦ ⟨.inr l, mem_map_of_mem (linkEmb n) (mem_filter.2 ⟨mem_univ _, hl⟩), rfl⟩) _ _
        ζ).trans (le_trans (Submodule.map_mono (outerChains_surface hn hK hζ hζζ).le)
          (hbox.le_outerChains _ _ ζ'))
  exact le_antisymm (key η η' hη h) (key η' η (h ▸ hη) h.symm)

/-- **A good shell decouples the inside from everything outside**, for a function of the cells
inside. -/
theorem mean_congr_of_isBox (hbox : IsBox (boxSet n) S ι j)
    (hout : ∀ e, (∀ e', j e' ≠ e) → ∀ l, ι l ∈ S e → IsBoundary l) {lo hi lo' hi' : Fin 3 → ℕ}
    (hn : ∀ i, 0 < lo' i ∧ hi' i < n i) (hK : ∀ i, lo' i < lo i ∧ hi i < hi' i) (p : E → ℝ)
    {F : Finset E → ℝ} (hF : ∀ O O', O ∩ (cellsIn lo hi).map j = O' ∩ (cellsIn lo hi).map j →
      F O = F O') {η η' : Finset E}
    (hη : innerPart j η ∩ (cellsIn lo' hi' \ cellsIn lo hi) ∈ goodShells lo hi lo' hi')
    (h : innerPart j η ∩ (cellsIn lo' hi' \ cellsIn lo hi) =
      innerPart j η' ∩ (cellsIn lo' hi' \ cellsIn lo hi)) :
    SpinClusters.mean S (outerValues ((cellsIn lo hi).map j) p η) F =
      SpinClusters.mean S (outerValues ((cellsIn lo hi).map j) p η') F := by
  refine mean_outerValues_congr (L := ι '' linksIn lo hi) (fun e he v hv ↦ ?_) hF
    (outerChains_congr_of_isBox hbox hout hn hK hη h)
  obtain ⟨e', he', rfl⟩ := mem_map.1 he
  rw [hbox.map_eq] at hv
  obtain ⟨l, hl, rfl⟩ := mem_map.1 hv
  exact ⟨l, links_subset_linksIn e' he' l hl, rfl⟩

theorem innerPart_inter_map (η : Finset E) (Q : Finset (BoxPlaq n ⊕ BoxLink n)) :
    innerPart j (η ∩ Q.map j) = innerPart j η ∩ Q := by
  ext e
  rw [mem_innerPart, mem_inter, mem_inter, mem_innerPart, mem_map']

open scoped Classical in
/-- **The influence of the outside on a function of several cells.** See the module docstring. -/
theorem abs_mean_sub_mean_le (hbox : IsBox (boxSet n) S ι j)
    (hout : ∀ e, (∀ e', j e' ≠ e) → ∀ l, ι l ∈ S e → IsBoundary l) {τ : Fin 3} {m : ℕ}
    (hm : 0 < m) {x : BoxVertex n} {k N : ℕ} (hk : 0 < k) (hx : IsDeep τ m x (2 ^ N * k))
    {P p p' : E → ℝ} {F : Finset E → ℝ}
    (hF : ∀ O O', O ∩ (ballCells τ m x k).map j = O' ∩ (ballCells τ m x k).map j → F O = F O')
    {B : ℝ} (hP0 : ∀ e, 0 ≤ P e) (hP1 : ∀ e, P e ≤ 1)
    (hB : ∀ η, SpinClusters.mean S (outerValues ((ballCells τ m x k).map j) P η)
      (fun O ↦ |F O|) ≤ B)
    {ε : ℕ → ℝ} (hε0 : ∀ i, 0 ≤ ε i) (hε1 : ∀ i, ε i ≤ 1)
    (hbad : ∀ i < N, ∀ η, SpinClusters.mean S
      (outerValues ((ballCells τ m x (2 * (2 ^ i * k))).map j) P η) (fun O ↦
        if innerPart j O ∩ (ballCells τ m x (2 * (2 ^ i * k)) \ ballCells τ m x (2 ^ i * k)) ∈
          goodShells (ballLo τ m x (2 ^ i * k)) (ballHi τ m x (2 ^ i * k))
            (ballLo τ m x (2 * (2 ^ i * k))) (ballHi τ m x (2 * (2 ^ i * k))) then 0 else 1) ≤ ε i)
    (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p' e ≤ 1) (h : ∀ e, p e ≤ p' e)
    (hpK : ∀ e ∈ (ballCells τ m x (2 ^ N * k)).map j, p e = P e)
    (hpK' : ∀ e ∈ (ballCells τ m x (2 ^ N * k)).map j, p' e = P e) :
    |SpinClusters.mean S p' F - SpinClusters.mean S p F| ≤
      2 * B * (N * ∑ e ∈ ballCells τ m x (2 ^ N * k), (openProb S p' (j e) - openProb S p (j e)) +
        ∏ i ∈ range N, ε i) := by
  set K : ℕ → Finset E := fun i ↦ (ballCells τ m x (2 ^ i * k)).map j with hK
  set Q : ℕ → Finset E := fun i ↦
    (ballCells τ m x (2 * (2 ^ i * k)) \ ballCells τ m x (2 ^ i * k)).map j with hQ
  set good : ℕ → Set (Finset E) := fun i ↦ {A | innerPart j A ∈
    goodShells (ballLo τ m x (2 ^ i * k)) (ballHi τ m x (2 ^ i * k))
      (ballLo τ m x (2 * (2 ^ i * k))) (ballHi τ m x (2 * (2 ^ i * k)))} with hgoodd
  have hpow : ∀ i, 2 ^ (i + 1) * k = 2 * (2 ^ i * k) := fun i ↦ by ring
  have hle : ∀ {i i' : ℕ}, i ≤ i' → 2 ^ i * k ≤ 2 ^ i' * k := fun hi ↦
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos hi)
  have hK0 : K 0 = (ballCells τ m x k).map j := by rw [hK]; simp only [pow_zero, one_mul]
  have hKsub : ∀ {i i' : ℕ}, i ≤ i' → K i ⊆ K i' := fun hi ↦
    map_subset_map.2 (ballCells_mono x (hle hi))
  have hside := blockSide_pos (τ := τ) hm
  -- the shells are in the interior
  have hin : ∀ i < N, ∀ l, 0 < ballLo τ m x (2 * (2 ^ i * k)) l ∧
      ballHi τ m x (2 * (2 ^ i * k)) l < n l := fun i hi l ↦ by
    have h1 := Nat.mul_le_mul_left (blockSide τ m l) (hle (Nat.succ_le_of_lt hi))
    rw [Nat.succ_eq_add_one, hpow] at h1
    have h2 := hx l
    rw [ballLo, ballHi]
    omega
  have hin' : ∀ i < N, ∀ l, ballLo τ m x (2 * (2 ^ i * k)) l < ballLo τ m x (2 ^ i * k) l ∧
      ballHi τ m x (2 ^ i * k) l < ballHi τ m x (2 * (2 ^ i * k)) l := fun i hi l ↦ by
    have h1 := hin i hi l
    have h2 : 0 < blockSide τ m l * (2 ^ i * k) := Nat.mul_pos (hside l) (by positivity)
    have h3 : blockSide τ m l * (2 * (2 ^ i * k)) = 2 * (blockSide τ m l * (2 ^ i * k)) := by ring
    simp only [ballLo, ballHi, h3] at h1 ⊢
    omega
  have hBabs : ∀ η, |SpinClusters.mean S (outerValues (K 0) P η) F| ≤ B := fun η ↦ by
    have h0 := outerValues_nonneg (K 0) hP0 η
    have h1 := outerValues_le_one (K 0) hP1 η
    refine abs_le.2 ⟨?_, (SpinClusters.mean_mono h0 h1 fun O ↦ le_abs_self _).trans (hK0 ▸ hB η)⟩
    have h2 := SpinClusters.mean_mono (S := S) (F := fun O ↦ -1 * |F O|) h0 h1 fun O ↦ by
      have := neg_abs_le (F O); linarith
    rw [mean_const_mul] at h2
    have h3 := hB η
    rw [← hK0] at h3
    linarith
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hBabs ∅)
  -- one sign
  have key : ∀ G : Finset E → ℝ, (∀ O O', O ∩ K 0 = O' ∩ K 0 → G O = G O') →
      (∀ η, |SpinClusters.mean S (outerValues (K 0) P η) G| ≤ B) →
      SpinClusters.mean S p' G - SpinClusters.mean S p G ≤ 2 * B *
        (∑ i ∈ range N, (∏ i' ∈ range i, ε i') * ∑ e ∈ Q i, (openProb S p' e - openProb S p e) +
          ∏ i ∈ range N, ε i) := fun G hG hGB ↦ by
    refine mean_sub_mean_le_of_shells (p₀ := P) (K := K) (Q := Q) (good := good) (by linarith) hε0
      (fun η η' _ ↦ ?_) (fun i _ ↦ hKsub (Nat.le_succ i)) (fun i _ ↦ ?_) (fun i hi η η' h1 h2 ↦ ?_)
      (fun i hi η ↦ ?_) hp hp1 h hpK hpK'
    · have h1 := abs_le.1 (hGB η)
      have h2 := abs_le.1 (hGB η')
      linarith
    · exact (disjoint_map j).2 sdiff_disjoint
    · have h3 : innerPart j (η ∩ Q i) ∈ goodShells (ballLo τ m x (2 ^ i * k))
          (ballHi τ m x (2 ^ i * k)) (ballLo τ m x (2 * (2 ^ i * k)))
            (ballHi τ m x (2 * (2 ^ i * k))) := h1
      rw [hQ, innerPart_inter_map] at h3
      have h4 := congrArg (innerPart j) h2
      simp only [hQ, innerPart_inter_map] at h4
      exact mean_congr_of_isBox hbox hout (hin i hi) (hin' i hi) P
        (fun O O' hO ↦ hG O O' (by
          have h5 : ∀ A : Finset E, A ∩ K 0 = A ∩ K i ∩ K 0 := fun A ↦ by
            rw [inter_assoc, inter_eq_right.2 (hKsub (Nat.zero_le i))]
          have hO' : O ∩ K i = O' ∩ K i := hO
          rw [h5, hO', ← h5])) h3 h4
    · have h1 := hbad i hi η
      have h2 : K (i + 1) = (ballCells τ m x (2 * (2 ^ i * k))).map j := by
        rw [hK]; simp only [hpow]
      rw [h2]
      refine le_trans (le_of_eq (congrArg _ (funext fun O ↦ ?_))) h1
      have h3 : O ∩ Q i ∈ good i ↔ innerPart j O ∩ (ballCells τ m x (2 * (2 ^ i * k)) \
          ballCells τ m x (2 ^ i * k)) ∈ goodShells (ballLo τ m x (2 ^ i * k))
            (ballHi τ m x (2 ^ i * k)) (ballLo τ m x (2 * (2 ^ i * k)))
              (ballHi τ m x (2 * (2 ^ i * k))) := by
        rw [← innerPart_inter_map]
        rfl
      exact if_congr h3 rfl rfl
  -- the sum over the shells
  have hd : ∀ e, 0 ≤ openProb S p' e - openProb S p e := fun e ↦
    sub_nonneg.2 (openProb_le hp hp1 h e)
  have hsum : ∑ i ∈ range N, (∏ i' ∈ range i, ε i') * ∑ e ∈ Q i, (openProb S p' e -
      openProb S p e) ≤ N * ∑ e ∈ ballCells τ m x (2 ^ N * k),
        (openProb S p' (j e) - openProb S p (j e)) := by
    have h1 : ∀ i ∈ range N, (∏ i' ∈ range i, ε i') * ∑ e ∈ Q i, (openProb S p' e -
        openProb S p e) ≤ ∑ e ∈ ballCells τ m x (2 ^ N * k),
          (openProb S p' (j e) - openProb S p (j e)) := fun i hi ↦ by
      refine (mul_le_of_le_one_left (sum_nonneg fun e _ ↦ hd e)
        (prod_le_one₀ (fun i' _ ↦ hε0 i') fun i' _ ↦ hε1 i')).trans ?_
      rw [hQ, sum_map]
      refine sum_le_sum_of_subset_of_nonneg (sdiff_subset.trans ?_) fun e _ _ ↦ hd _
      rw [← hpow]
      exact ballCells_mono x (hle (Nat.succ_le_of_lt (mem_range.1 hi)))
    refine (sum_le_sum h1).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
  have hfin := mul_le_mul_of_nonneg_left (add_le_add_left hsum (∏ i ∈ range N, ε i))
    (by linarith : 0 ≤ 2 * B)
  have hG1 := key F (fun O O' hO ↦ hF O O' (hK0 ▸ hO)) hBabs
  have hneg : ∀ q : E → ℝ, SpinClusters.mean S q (fun O ↦ -1 * F O) =
      -SpinClusters.mean S q F := fun q ↦ by rw [mean_const_mul, neg_one_mul]
  have hG2 := key (fun O ↦ -1 * F O) (fun O O' hO ↦ by rw [hF O O' (hK0 ▸ hO)])
    fun η ↦ by rw [hneg, abs_neg]; exact hBabs η
  rw [hneg, hneg] at hG2
  exact abs_le.2 ⟨by linarith, by linarith⟩

end LGT.CubicCells

end
