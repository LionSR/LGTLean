/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.PositionSign

/-!
# The string of a set of edges

Let `Γ` be a graph with a linear order of its vertices, the positions, and let `ε` be a `ℤ₂` field
on its edges. The sign `W(ε)` of the pairs of edges that interlace (`LGT.PositionParity.edgeSign`)
absorbs the string between the two ends of an edge, up to signs of edges that touch the edge
(`LGT.PositionParity.edgeSign_mul_edgeSign`). This file has the same for any set of edges: the
product of the parities over a set `I` of positions is, up to a constant sign,

`W(ε + R) W(ε) ∏_{g ∈ Z} (-1)^{ε_g}`

(`LGT.PositionParity.IsEdgeString`). The property is closed under symmetric differences
(`LGT.PositionParity.IsEdgeString.symmDiff`). For paths from the positions `x_i` to a common
position, an even number of them, `I` is such that the product over `I` is that of the products over
the positions from `x_i` on, `R` is the sum of the paths, and the edges of `Z` touch the paths
(`LGT.PositionParity.exists_isEdgeString_paths`).

An even operator of the fermions near a position changes the parities at an even number of
positions, and its Jordan–Wigner strings are such a product.
-/

open LGT.YangMills.MatterSites

noncomputable section

namespace LGT

namespace PositionParity

variable {P F : Type*} [LinearOrder P] [Fintype P] [Fintype F] [DecidableEq F] {Γ : Lattice P F}

/-- The product of signs over a symmetric difference. -/
theorem prod_symmDiff_of_mul_self {ι : Type*} [DecidableEq ι] {g : ι → ℂ}
    (hg : ∀ i, g i * g i = 1) (A B : Finset ι) :
    ∏ i ∈ symmDiff A B, g i = (∏ i ∈ A, g i) * ∏ i ∈ B, g i := by
  have h1 := Finset.prod_inter_mul_prod_sdiff A B g
  have h2 := Finset.prod_inter_mul_prod_sdiff B A g
  rw [Finset.inter_comm B A] at h2
  have h3 : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
  have h4 : (∏ i ∈ A ∩ B, g i) * ∏ i ∈ A ∩ B, g i = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ hg i
  rw [symmDiff_def, Finset.prod_union h3, ← h1, ← h2]
  linear_combination -(∏ i ∈ A \ B, g i) * (∏ i ∈ B \ A, g i) * h4

variable (Γ) in
/-- **The string over `I` is absorbed by the sign `W`**, if the edges in `R` are flipped, up to the
signs of the edges in `Z` and a constant sign. -/
def IsEdgeString (I : Finset P) (R Z : Finset F) : Prop :=
  ∃ c : ℂ, c * c = 1 ∧ ∀ ε : F → Bool, ∏ x ∈ I, vertexSign Γ ε x =
    c * (edgeSign Γ (addBits ε fun f ↦ decide (f ∈ R)) * edgeSign Γ ε * ∏ g ∈ Z, bitSign (ε g))

theorem vertexSign_mul_self' (ε : F → Bool) (x : P) : vertexSign Γ ε x * vertexSign Γ ε x = 1 := by
  rw [← vertexSign_addBits, addBits_self, vertexSign_zero]

theorem isEdgeString_empty : IsEdgeString Γ ∅ ∅ ∅ :=
  ⟨1, one_mul 1, fun ε ↦ by
    have h0 : (fun f : F ↦ decide (f ∈ (∅ : Finset F))) = fun _ ↦ false := funext fun f ↦ by simp
    rw [h0, addBits_zero, edgeSign_mul_self]
    simp⟩

/-- One edge: the string over its interval, with the edges that dress it. -/
theorem isEdgeString_singleton (f : F) : IsEdgeString Γ (Γ.interval f) {f} (Γ.dressing f) :=
  ⟨1, one_mul 1, fun ε ↦ by
    have h0 : (fun g : F ↦ decide (g ∈ ({f} : Finset F))) = oneBit f := funext fun g ↦ by
      simp [oneBit]
    have h1 := edgeSign_mul_edgeSign (Γ := Γ) (S := Empty) (α := Unit)
      (w := fun x _ ↦ vertexSign Γ ε x) (ε := ε) (k := fun _ ↦ ()) (fun _ ↦ rfl) f
    rw [h0, h1, one_mul]⟩

/-- **The strings of two sets of edges** give that of the symmetric difference. -/
theorem IsEdgeString.symmDiff {I I' : Finset P} {R R' Z Z' : Finset F} (h : IsEdgeString Γ I R Z)
    (h' : IsEdgeString Γ I' R' Z') :
    IsEdgeString Γ (symmDiff I I') (symmDiff R R') (symmDiff Z Z') := by
  obtain ⟨c, hc, h1⟩ := h
  obtain ⟨c', hc', h2⟩ := h'
  set δ : F → Bool := fun f ↦ decide (f ∈ R) with hδ
  have hb (A : Finset F) (ε : F → Bool) : (∏ g ∈ A, bitSign (ε g)) * ∏ g ∈ A, bitSign (ε g) = 1 :=
    prod_bitSign_mul_self A ε
  have hv : (∏ x ∈ I', vertexSign Γ δ x) * ∏ x ∈ I', vertexSign Γ δ x = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun x _ ↦ vertexSign_mul_self' δ x
  have hR : (fun f ↦ decide (f ∈ _root_.symmDiff R R')) = addBits δ fun f ↦ decide (f ∈ R') :=
    funext fun f ↦ by
      by_cases h3 : f ∈ R <;> by_cases h4 : f ∈ R' <;>
        simp [addBits, hδ, Finset.mem_symmDiff, h3, h4]
  refine ⟨c * c' * (∏ x ∈ I', vertexSign Γ δ x) * ∏ g ∈ Z', bitSign (δ g), ?_, fun ε ↦ ?_⟩
  · linear_combination (c' * c' * ((∏ x ∈ I', vertexSign Γ δ x) * ∏ x ∈ I', vertexSign Γ δ x) *
      ((∏ g ∈ Z', bitSign (δ g)) * ∏ g ∈ Z', bitSign (δ g))) * hc +
      (((∏ x ∈ I', vertexSign Γ δ x) * ∏ x ∈ I', vertexSign Γ δ x) *
      ((∏ g ∈ Z', bitSign (δ g)) * ∏ g ∈ Z', bitSign (δ g))) * hc' +
      ((∏ g ∈ Z', bitSign (δ g)) * ∏ g ∈ Z', bitSign (δ g)) * hv + hb Z' δ
  · have h3 := h1 ε
    have h4 := h2 (addBits ε δ)
    have h5 : ∏ x ∈ I', vertexSign Γ (addBits ε δ) x =
        (∏ x ∈ I', vertexSign Γ ε x) * ∏ x ∈ I', vertexSign Γ δ x := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun x _ ↦ vertexSign_addBits _ _ _
    have h6 : ∏ g ∈ Z', bitSign (addBits ε δ g) =
        (∏ g ∈ Z', bitSign (ε g)) * ∏ g ∈ Z', bitSign (δ g) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun g _ ↦ bitSign_xor _ _
    rw [h5, h6, addBits_assoc'] at h4
    have h7 := edgeSign_mul_self (Γ := Γ) (addBits ε δ)
    rw [prod_symmDiff_of_mul_self (fun x ↦ vertexSign_mul_self' ε x),
      prod_symmDiff_of_mul_self (fun g ↦ bitSign_mul_self (ε g)), hR, h3]
    have h8 : ∏ x ∈ I', vertexSign Γ ε x = (∏ x ∈ I', vertexSign Γ δ x) *
        (c' * (edgeSign Γ (addBits ε (addBits δ fun f ↦ decide (f ∈ R'))) *
          edgeSign Γ (addBits ε δ) * ((∏ g ∈ Z', bitSign (ε g)) * ∏ g ∈ Z', bitSign (δ g)))) := by
      linear_combination (∏ x ∈ I', vertexSign Γ δ x) * h4 - (∏ x ∈ I', vertexSign Γ ε x) * hv
    rw [h8]
    linear_combination (c * c' * (∏ x ∈ I', vertexSign Γ δ x) * edgeSign Γ ε *
      edgeSign Γ (addBits ε (addBits δ fun f ↦ decide (f ∈ R'))) * (∏ g ∈ Z, bitSign (ε g)) *
      (∏ g ∈ Z', bitSign (ε g)) * ∏ g ∈ Z', bitSign (δ g)) * h7

/-! ### Paths -/

/-- The positions from `x` on. -/
def upperSet (x : P) : Finset P := Finset.univ.filter fun z ↦ x ≤ z

omit [Fintype F] [DecidableEq F] in
theorem interval_eq_symmDiff (f : F) :
    Γ.interval f = symmDiff (upperSet (Γ.src f)) (upperSet (Γ.dst f)) := by
  ext z
  rw [Lattice.mem_interval, Finset.mem_symmDiff]
  simp only [upperSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases le_total (Γ.src f) (Γ.dst f) with h | h
  · rw [min_eq_left h, max_eq_right h, ← not_le]
    exact ⟨fun h1 ↦ .inl h1, fun h1 ↦ h1.elim id fun h2 ↦ absurd (h.trans h2.1) h2.2⟩
  · rw [min_eq_right h, max_eq_left h, ← not_le]
    exact ⟨fun h1 ↦ .inr h1, fun h1 ↦ h1.elim (fun h2 ↦ absurd (h.trans h2.1) h2.2) id⟩

/-- **The string of a path**: the positions between its ends, with edges that touch the path. -/
theorem exists_isEdgeString_path {x y : P} (p : Γ.Path x y) : ∃ R Z : Finset F,
    IsEdgeString Γ (symmDiff (upperSet x) (upperSet y)) R Z ∧ (∀ f ∈ R, f ∈ p.links) ∧
      (∀ g ∈ Z, ∃ f ∈ p.links, g ∈ Γ.dressing f) ∧ ∀ f, decide (f ∈ R) = pathBits p f := by
  have key : ∀ (f : F) {u v w : P} (R Z : Finset F) (L : Finset F) (q : F → Bool),
      symmDiff (upperSet u) (upperSet v) = Γ.interval f →
      IsEdgeString Γ (symmDiff (upperSet v) (upperSet w)) R Z → (∀ f ∈ R, f ∈ L) →
      (∀ g ∈ Z, ∃ f ∈ L, g ∈ Γ.dressing f) → (∀ f, decide (f ∈ R) = q f) →
      ∃ R Z : Finset F, IsEdgeString Γ (symmDiff (upperSet u) (upperSet w)) R Z ∧
        (∀ f' ∈ R, f' ∈ insert f L) ∧ (∀ g ∈ Z, ∃ f' ∈ insert f L, g ∈ Γ.dressing f') ∧
          ∀ f', decide (f' ∈ R) = addBits (oneBit f) q f' := by
    intro f u v w R Z L q hf h1 h2 h3 h4
    refine ⟨symmDiff {f} R, symmDiff (Γ.dressing f) Z, ?_, fun f' hf' ↦ ?_, fun g hg ↦ ?_,
      fun f' ↦ ?_⟩
    · have h5 := (isEdgeString_singleton (Γ := Γ) f).symmDiff h1
      rwa [← hf, symmDiff_assoc, symmDiff_symmDiff_cancel_left] at h5
    · rcases Finset.mem_symmDiff.1 hf' with h | h
      · exact Finset.mem_insert.2 (.inl (Finset.mem_singleton.1 h.1))
      · exact Finset.mem_insert_of_mem (h2 _ h.1)
    · rcases Finset.mem_symmDiff.1 hg with h | h
      · exact ⟨f, Finset.mem_insert_self _ _, h.1⟩
      · obtain ⟨f', h6, h7⟩ := h3 g h.1
        exact ⟨f', Finset.mem_insert_of_mem h6, h7⟩
    · have h5 := h4 f'
      rw [addBits, ← h5, oneBit]
      by_cases h6 : f' = f <;> by_cases h7 : f' ∈ R <;> simp [Finset.mem_symmDiff, h6, h7] <;>
        simp_all
  induction p with
  | nil v =>
    refine ⟨∅, ∅, ?_, by simp, by simp, fun f ↦ by simp [pathBits]⟩
    rw [symmDiff_self]
    exact isEdgeString_empty
  | forward f p ih =>
    obtain ⟨R, Z, h1, h2, h3, h4⟩ := ih
    exact key f R Z _ _ (interval_eq_symmDiff f).symm h1 h2 h3 h4
  | backward f p ih =>
    obtain ⟨R, Z, h1, h2, h3, h4⟩ := ih
    exact key f R Z _ _ (by rw [interval_eq_symmDiff, symmDiff_comm]) h1 h2 h3 h4

/-- **The string of a family of paths to one position.** The product of signs over `I` is the
product over the positions from the beginnings of the paths on, if the number of paths is even; the
flipped edges change the parities at these beginnings; and the edges are in the paths or touch them.
-/
theorem exists_isEdgeString_paths {ι : Type*} {x₀ : P} {x : ι → P} (p : ∀ i, Γ.Path (x i) x₀)
    (Q : Finset ι) : ∃ (I : Finset P) (R Z : Finset F), IsEdgeString Γ I R Z ∧
      (∀ g : P → ℂ, (∀ z, g z * g z = 1) → ∏ z ∈ I, g z =
        (∏ i ∈ Q, ∏ z ∈ upperSet (x i), g z) * (∏ z ∈ upperSet x₀, g z) ^ Q.card) ∧
      (∀ z, vertexSign Γ (fun f ↦ decide (f ∈ R)) z =
        (∏ i ∈ Q, bitSign (decide (z = x i))) * bitSign (decide (z = x₀)) ^ Q.card) ∧
      (∀ f ∈ R, ∃ i ∈ Q, f ∈ (p i).links) ∧
      ∀ g ∈ Z, ∃ i ∈ Q, ∃ f ∈ (p i).links, g ∈ Γ.dressing f := by
  classical
  induction Q using Finset.induction_on with
  | empty =>
    refine ⟨∅, ∅, ∅, isEdgeString_empty, fun g _ ↦ by simp, fun z ↦ ?_, by simp, by simp⟩
    have h0 : (fun f : F ↦ decide (f ∈ (∅ : Finset F))) = fun _ ↦ false := funext fun f ↦ by simp
    rw [h0, vertexSign_zero]
    simp
  | insert i Q hi ih =>
    obtain ⟨I, R, Z, h1, h2, h3, h4, h5⟩ := ih
    obtain ⟨R', Z', h1', h2', h3', h4'⟩ := exists_isEdgeString_path (p i)
    refine ⟨_, _, _, h1'.symmDiff h1, fun g hg ↦ ?_, fun z ↦ ?_, fun f hf ↦ ?_, fun g hg ↦ ?_⟩
    · rw [prod_symmDiff_of_mul_self hg, prod_symmDiff_of_mul_self hg, h2 g hg,
        Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ]
      ring
    · have h6 : (fun f ↦ decide (f ∈ symmDiff R' R)) =
          addBits (pathBits (p i)) fun f ↦ decide (f ∈ R) := funext fun f ↦ by
        rw [addBits, ← h4' f]
        by_cases h7 : f ∈ R <;> by_cases h8 : f ∈ R' <;> simp [Finset.mem_symmDiff, h7, h8]
      rw [h6, vertexSign_addBits, h3, vertexSign_pathBits, bitSign_xor, Finset.prod_insert hi,
        Finset.card_insert_of_notMem hi, pow_succ]
      ring
    · rcases Finset.mem_symmDiff.1 hf with h | h
      · exact ⟨i, Finset.mem_insert_self _ _, h2' f h.1⟩
      · obtain ⟨j, hj, h7⟩ := h4 f h.1
        exact ⟨j, Finset.mem_insert_of_mem hj, h7⟩
    · rcases Finset.mem_symmDiff.1 hg with h | h
      · exact ⟨i, Finset.mem_insert_self _ _, h3' g h.1⟩
      · obtain ⟨j, hj, h7⟩ := h5 g h.1
        exact ⟨j, Finset.mem_insert_of_mem hj, h7⟩

end PositionParity

end LGT

end
