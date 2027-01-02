/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Band.TorusScales
import LGTLean.Examples.Z2Square.ToricGeometry

/-!
# Weak erasure on a torus by spectral transport

For a path of Hamiltonians on the links of a square torus, assume a
uniform isolation gap and a uniform Lipschitz bound on each interaction.
A region erasable at the initial point is still indistinguishable to
a fixed accuracy at the endpoint after leaving a linear buffer.
The dimension of the band may grow with the torus. This is the
finite-volume argument corresponding to the locality of spectral flow
in arXiv:1102.0842, Theorems 4.5 and 4.8.
-/

open Matrix ManyBody Finset Filter
open LGT.AbelianDuality (TorusLink)
open LGT.AbelianFields (card_near_of_centres_le exists_distance_of_centres)
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

variable {L : ℕ} [NeZero L]

/-- Link neighbourhood measured between the initial vertices. -/
def linkBall (q : ℕ) (i : TorusLink L L) : Finset (TorusLink L L) :=
  univ.filter fun j ↦ AbelianDuality.torusDist i.1 j.1 ≤ q

theorem mem_linkBall {q : ℕ} {i j : TorusLink L L} :
    j ∈ linkBall q i ↔ AbelianDuality.torusDist i.1 j.1 ≤ q := by simp [linkBall]

theorem card_torus_links :
    (Fintype.card (TorusLink L L) : ℝ) = 2 * (L : ℝ) ^ 2 := by
  simp only [TorusLink, Fintype.card_prod, Fintype.card_bool, ZMod.card]
  push_cast
  ring

variable {J : Type*} {σ : TorusLink L L → Type*}
  [∀ i, Fintype (σ i)] [∀ i, DecidableEq (σ i)]
  {h : ℝ → TorusLink L L → Matrix (Config σ) (Config σ) ℂ}
  {w : ℝ → J → EuclideanSpace ℂ (Config σ)} {E : ℝ → ℝ} {B δ Δ : ℝ}

/-- The band of a Lipschitz path on the square torus. At each parameter
one is free to choose an eigenbasis independently. -/
structure IsTorusPath (h : ℝ → TorusLink L L → Matrix (Config σ) (Config σ) ℂ)
    (w : ℝ → J → EuclideanSpace ℂ (Config σ)) (E : ℝ → ℝ) (B δ Δ : ℝ) : Prop where
  positive : 0 < B
  local_terms : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, (h t i).IsHermitian ∧
    h t i ∈ supportedOperators σ (linkBall 2 i) ∧ ‖h t i‖ ≤ B
  change : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
    ∀ i, ‖h t i - h u i‖ ≤ B * |t - u|
  band : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsGappedVacua (∑ i, h t i) (w t) (E t) δ Δ
  basis : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, ∃ e : ℝ,
    toEuclideanLin (∑ i, h t i) (w t k) = (e : ℂ) • w t k ∧ e ≤ E t + δ

namespace IsTorusPath

theorem near_le (P : IsTorusPath h w E B δ Δ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (i : TorusLink L L) : ∑ j ∈ near (linkBall 2) i, ‖h t j‖ ≤ 162 * B := by
  have ha := card_near_of_centres_le (S := linkBall 2) (r := 2)
    (fun _ _ h' ↦ mem_linkBall.mp h') i
  have hc : ((near (linkBall 2) i).card : ℝ) ≤ 162 := by
    exact_mod_cast show (near (linkBall 2) i).card ≤ 162 by simpa using ha
  refine (sum_le_sum (fun j _ ↦ (P.local_terms t ht j).2.2)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc P.positive.le

private theorem exists_buffer (u : ℕ) (i : TorusLink L L) :
    ∃ d : TorusLink L L → ℕ,
      (∀ j, ∀ x ∈ linkBall 2 j, ∀ y ∈ linkBall 2 j, d x ≤ d y + 1) ∧
      (∀ x ∈ linkBall 2 i, d x = 0) ∧ ∀ x, d x ≤ u → x ∈ linkBall (4 * u + 2) i := by
  refine exists_distance_of_centres (q := 2) (by decide)
    (fun _ _ h' ↦ mem_linkBall.mp h') ?_
  intro e he f hf
  have h₁ := mem_linkBall.mp he
  have h₂ := mt mem_linkBall.mpr hf
  have h₃ := AbelianDuality.torusDist_triangle i.1 e.1 f.1
  omega

/-- A fixed accuracy on a smaller region, with a buffer of width at
least `L / K`. The bound on the width of the band need only be a small
fraction of the spectral separation. -/
theorem coarse_erasure [Nonempty J] (P : IsTorusPath h w E B δ Δ)
    (hΔ : 0 < Δ) (hδ : δ ≤ Δ / 4) {K : ℕ} (a : TorusScales L K B Δ)
    {X Y : Finset (TorusLink L L)}
    (hxy : ∀ i ∈ X, ∀ j ∉ Y, L ≤ K * AbelianDuality.torusDist i.1 j.1)
    (hY : HasDistinguishabilityLE (Submodule.span ℂ (Set.range (w 0)))
      (supportedOperators σ Y) 0) :
    HasDistinguishabilityLE (Submodule.span ℂ (Set.range (w 1)))
      (supportedOperators σ X) (1 / 2) := by
  let t (j : ℕ) := 1 - (j : ℝ) / a.N
  have hn : 0 < (a.N : ℝ) := by exact_mod_cast a.steps
  have ht (j : ℕ) (hj : j ≤ a.N) : t j ∈ Set.Icc (0 : ℝ) 1 := by
    unfold t
    exact ⟨sub_nonneg.mpr ((div_le_one hn).mpr (by exact_mod_cast hj)),
      sub_le_self _ (by positivity)⟩
  have hchange (j : ℕ) (hj : j < a.N) (i : TorusLink L L) :
      ‖h (t (j + 1)) i - h (t j) i‖ ≤ B / a.N := by
    apply (P.change _ (ht _ hj) _ (ht _ hj.le) i).trans
    rw [show t (j + 1) - t j = - (1 / (a.N : ℝ)) by unfold t; push_cast; ring,
      abs_neg, abs_of_pos (by positivity : 0 < 1 / (a.N : ℝ))]
    exact le_of_eq (by ring)
  let q := 4 * a.u + 2
  have hc : ∀ i : TorusLink L L, ∀ e ∈ linkBall q i, AbelianDuality.torusDist i.1 e.1 ≤ q :=
    fun _ _ he ↦ mem_linkBall.mp he
  have hdist (i) (hi : i ∈ X) (j) (hj : j ∉ Y) :
      2 * q * a.r < AbelianDuality.torusDist i.1 j.1 := by
    by_contra! hle
    exact (hxy i hi j hj).not_gt ((Nat.mul_le_mul_left K hle).trans_lt a.space)
  obtain ⟨d, hvar, hx, hy⟩ := exists_distance_of_centres (show 0 < q by unfold q; omega) hc hdist
  have hnear (i : TorusLink L L) : (near (linkBall q) i).card ≤ a.a :=
    (card_near_of_centres_le hc i).trans a.overlaps
  have hcard : (Fintype.card (TorusLink L L) : ℝ) ≤ a.Q :=
    card_torus_links.le.trans a.volume
  have horigin : t a.N = 0 := by unfold t; rw [div_self hn.ne', sub_self]
  have hstart : t 0 = 1 := by simp [t]
  have hB := P.positive
  have hb := distinguishability_le_of_path
    (h := fun j ↦ h (t j)) (w := fun j ↦ w (t j)) (E := fun j ↦ E (t j))
    (S := linkBall 2) (R := linkBall q)
    hcard hB.le (by positivity : 0 ≤ B / a.N) (by positivity : 0 < 162 * B)
    a.radius a.time (p := 1) le_rfl (by positivity : 0 < Δ / 4)
    (by linarith : δ < Δ) hΔ.le (by linarith [a.mesh]) a.short a.transfer
    (fun j hj ↦ P.band _ (ht _ hj)) (fun j hj ↦ P.basis _ (ht _ hj))
    (fun j hj i ↦ (P.local_terms _ (ht _ hj) i).2.1)
    (fun j hj i ↦ (P.local_terms _ (ht _ hj) i).1)
    (fun j hj i ↦ (P.local_terms _ (ht _ hj) i).2.2)
    (fun j hj ↦ P.near_le (ht _ hj)) hchange (exists_buffer a.u)
    (fun i ↦ mem_linkBall.mpr (by simp [AbelianDuality.torusDist_self])) hnear
    hvar hx hy (η := 0) (by rw [horigin]; exact hY)
  rw [hstart, zero_add] at hb
  exact hb.mono a.total

end IsTorusPath

end LGT
