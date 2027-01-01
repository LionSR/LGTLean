/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Routing.Halving

/-!
# Depth versus interaction length for in-place scans

Each extra halving level doubles the maximum stride and adds at most
two parallel layers around the smaller problem. The total number of
gates is at most twice the number of edges, even at full recursion.
The adjoint implements a parallel prefix computation.

This finite-register construction belongs with the unitary circuit model in QICLean.
-/

open Finset Matrix QuantumCircuit ManyBody.Reversible ManyBody.Routing
open ManyBody.SpectralFlow.Regional

noncomputable section

namespace ManyBody.Reversible.Chain

variable {V G I : Type} [Fintype V] [DecidableEq V] [Fintype G] [DecidableEq G]
  [Nonempty G] [Fintype I] {Γ : QuantumCircuit.Geometry V}
  {A : V → V → Prop} {d n k : ℕ}

local notation "𝕏" => (fun _ : V ↦ G)

variable {a : I → ℕ → V} {m : I → ℕ} {T : I → Finset ℕ}
  {F H K : Config (fun _ : V ↦ G) →
  Config (fun _ : V ↦ G)} {f : I → ℕ → G → G → G}

/-- Wall depth for `n` edges, with `k` rounds of halving. -/
def depth (n k : ℕ) : ℕ := n / 2 ^ k + 2 * k

/-- A bound obtained by summing the shrinking chain lengths,
exact at `k = 0` and for `2^k ∣ n`. -/
def work (n k : ℕ) : ℕ := 2 * n - n / 2 ^ k

@[simp] theorem depth_zero (n : ℕ) : depth n 0 = n := by simp [depth]

@[simp] theorem work_zero (n : ℕ) : work n 0 = n := by
  simp only [work, pow_zero, Nat.div_one]
  omega

theorem work_le (n k : ℕ) : work n k ≤ 2 * n := Nat.sub_le _ _

private theorem sum_work (n k : ℕ) :
    (first n).card + (work (n / 2) k + (last n).card) ≤ work n (k + 1) := by
  have hh : (first n).card + (last n).card = n := by
    rw [first, last, card_filter_add_card_filter_not, card_range]
  simp only [work, pow_succ', ← Nat.div_div_eq_div_mul]
  have := Nat.div_le_self (n / 2) (2 ^ k)
  omega

/-- In-place differences on chains of any lengths up to `n`, in parallel.
Each chain pays only for its own length, with no padding or garbage. -/
theorem Segments.parallel (hfit : Segments a m k A) (hn : ∀ i, m i ≤ n)
    (hΓ : HasBlocks Γ (Pair A)) (D : Difference G) (B : I → G → G) :
    ∃ F : Config 𝕏 → Config 𝕏, Costed Γ (depth n k) (∑ i, work (m i) k) F ∧
      Edits a (fun i ↦ range (m i)) (D.edge B) F := by
  induction k generalizing a m n with
  | zero =>
    simpa only [depth_zero, work_zero, card_range] using
      hfit.pass (d := n) (f := D.edge B) hΓ (T := fun i ↦ range (m i))
        (fun _ ↦ Subset.refl _) (fun _ t ↦ n - (t + 1))
        (fun i _ h ↦ Nat.sub_lt (Nat.zero_lt_of_lt ((mem_range.1 h).trans_le (hn i)))
          (Nat.succ_pos _))
        (fun i _ _ h ↦ by have := (mem_range.1 h).trans_le (hn i); omega)
        (fun _ _ _ _ ↦ D.sub_inj _)
  | succ k ih =>
    obtain ⟨F, hc, hF⟩ := hfit.pass (d := 1) (f := D.edge B) hΓ (T := fun i ↦ first (m i))
      (fun _ ↦ filter_subset ..) (fun _ _ ↦ 0) (fun _ _ _ ↦ by decide) (fun _ _ h h' ↦ by
        have := (mem_filter.1 h).2
        have := (mem_filter.1 h').2
        omega) (fun _ _ _ _ ↦ D.sub_inj _)
    obtain ⟨H, hd, hH⟩ := ih (n := n / 2) hfit.halve (fun i ↦ Nat.div_le_div_right (hn i))
    obtain ⟨K, he, hK⟩ := hfit.pass (d := 1) (f := fun _ _ ↦ D.cut) hΓ
      (T := fun i ↦ last (m i)) (fun _ ↦ filter_subset ..) (fun _ _ ↦ 0)
      (fun _ _ _ ↦ by decide) (fun _ _ h h' ↦ by
        have := (mem_filter.1 h).2
        have := (mem_filter.1 h').2
        omega) (fun _ _ _ _ ↦ D.cut_inj _)
    refine ⟨_, (hc.then_do (hd.then_do he)).mono ?_ ?_,
      merge (F := F) (K := K) (H := H) hfit hF hH hK⟩
    · simp only [depth, pow_succ', ← Nat.div_div_eq_div_mul]
      omega
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun _ _ ↦ sum_work _ _

/-- Equal-length chains. No divisibility conditions are needed. -/
theorem Fits.scan (hfit : Fits a n k A) (hΓ : HasBlocks Γ (Pair A))
    (D : Difference G) (B : I → G → G) :
    ∃ F : Config 𝕏 → Config 𝕏,
      Costed Γ (depth n k) (Fintype.card I * work n k) F ∧
      Writes a (range n) (D.edge B) F := by
  simpa only [sum_const, card_univ, smul_eq_mul] using
    hfit.parallel (n := n) (fun _ ↦ le_rfl) hΓ D B

end ManyBody.Reversible.Chain

end
