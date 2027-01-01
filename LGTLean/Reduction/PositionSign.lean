/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.PositionParity
import LGTLean.Gauge.InterlacingCutSign

/-!
# The strings of an order of the positions as signs of an auxiliary `ℤ₂` field

Let `Γ` be a graph of positions with a linear order of the positions, and let `W(ε) = ± 1` be the
sign of the pairs of edges that interlace and are both occupied (`LGT.PositionParity.edgeSign`). Let
`ε` obey the Gauss law for the parities `w_x` of a configuration.

* **A string between two neighbouring positions** (`LGT.PositionParity.edgeSign_mul_edgeSign`): if
  the edge `f` is added to `ε`, then `W` changes by the product of the parities `w_x` over the
  positions in the interval of `f`, times the signs of the edges that have a common end with `f`. So
  `W` replaces the string by an operator near `f`.
* **A closed path** (`LGT.PositionParity.exists_edgeSign_addBits_pathBits`): if the edges of a
  closed path are added to `ε`, then `W` changes by signs of edges that touch the path.

There can be any number of fermion modes at a position. The statements are about signs only; the
operators are not treated in this file.
-/

open ManyBody LGT.Z2Chains

noncomputable section

namespace LGT

namespace PositionParity

variable {S α P F : Type*} [LinearOrder P] [Fintype P] [Fintype F] [DecidableEq F] {Γ : Lattice P F}

variable (Γ) in
/-- **The sign `W`** of the occupied pairs of edges that interlace. -/
def edgeSign (ε : F → Bool) : ℂ :=
  pairSignValue Γ.interlacedPairs fun f ↦ bitSign (ε f)

theorem edgeSign_mul_self (ε : F → Bool) : edgeSign Γ ε * edgeSign Γ ε = 1 :=
  pairSignValue_mul_self _ fun _ ↦ bitSign_mul_self _

omit [Fintype F] [DecidableEq F] in
theorem prod_bitSign_mul_self (A : Finset F) (ε : F → Bool) :
    (∏ f ∈ A, bitSign (ε f)) * ∏ f ∈ A, bitSign (ε f) = 1 := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun _ _ ↦ bitSign_mul_self _

/-- **The change of `W` if one edge is added.** -/
theorem edgeSign_addBits_oneBit (ε : F → Bool) (f : F) :
    edgeSign Γ (addBits ε (oneBit f)) =
      edgeSign Γ ε * ∏ g ∈ Γ.interlaced f, bitSign (ε g) := by
  classical
  have hval : ∀ a a' : Bool, controlledValue (𝕜 := ℂ) (fun x : Bool ↦ if x then bitSign a' else
      bitSign a) s(false, true) = if a && a' then -1 else 1 := by
    intro a a'
    rw [controlledValue_mk]
    cases a <;> cases a' <;> simp [bitSign] <;> norm_num
  have hpair : ∀ (δ : F → Bool) (g g' : F), controlledValue (𝕜 := ℂ) (fun f ↦ bitSign (δ f))
      s(g, g') = if δ g && δ g' then -1 else 1 := by
    intro δ g g'
    have h1 := hval (δ g) (δ g')
    rw [controlledValue_mk] at h1 ⊢
    simpa using h1
  -- the factor of a pair
  have h1 : ∀ p ∈ Γ.interlacedPairs,
      controlledValue (𝕜 := ℂ) (fun g ↦ bitSign (addBits ε (oneBit f) g)) p =
        controlledValue (fun g ↦ bitSign (ε g)) p *
          ∏ g ∈ Γ.interlaced f, if s(f, g) = p then bitSign (ε g) else 1 := by
    intro p
    induction p with
    | _ g g' =>
      intro hp
      rw [hpair, hpair]
      have hgg : g' ∈ Γ.interlaced g := Lattice.mem_interlacedPairs.1 hp
      have hne : g ≠ g' := fun h ↦ Lattice.self_notMem_interlaced g (by rwa [← h] at hgg)
      by_cases h2 : g = f
      · subst h2
        have h3 : ∀ x, (s(g, x) = s(g, g')) ↔ x = g' := fun x ↦ by
          rw [Sym2.eq_iff]
          exact ⟨fun h ↦ h.elim And.right fun h ↦ absurd h.1 hne, fun h ↦ .inl ⟨rfl, h⟩⟩
        simp only [h3, Finset.prod_ite_eq', hgg, ite_true]
        simp only [addBits, oneBit, decide_true, hne.symm, decide_false, Bool.xor_true,
          Bool.xor_false]
        cases ε g <;> cases ε g' <;> simp [bitSign]
      · by_cases h4 : g' = f
        · subst h4
          have h3 : ∀ x, (s(g', x) = s(g, g')) ↔ x = g := fun x ↦ by
            rw [Sym2.eq_iff]
            exact ⟨fun h ↦ h.elim (fun h ↦ absurd h.1 (Ne.symm hne)) And.right,
              fun h ↦ .inr ⟨rfl, h⟩⟩
          simp only [h3, Finset.prod_ite_eq', Lattice.mem_interlaced_comm.1 hgg, ite_true]
          simp only [addBits, oneBit, decide_true, hne, decide_false, Bool.xor_true,
            Bool.xor_false]
          cases ε g <;> cases ε g' <;> simp [bitSign]
        · rw [Finset.prod_eq_one fun x _ ↦ ite_eq_right fun h ↦ ?_, mul_one]
          · simp [addBits, oneBit, h2, h4]
          · rcases Sym2.eq_iff.1 h with h | h
            exacts [h2 h.1.symm, h4 h.1.symm]
  rw [edgeSign, edgeSign, pairSignValue, pairSignValue, Finset.prod_congr rfl h1,
    Finset.prod_mul_distrib, Finset.prod_comm]
  congr 1
  refine Finset.prod_congr rfl fun g hg ↦ ?_
  rw [Finset.prod_ite_eq, ite_eq_left (Lattice.mem_interlacedPairs.2 hg)]

/-- **The change of `W` if the edges of a path are added.** -/
theorem exists_edgeSign_addBits_pathBits {x y : P} (p : Γ.Path x y) :
    ∃ c : ℂ, c * c = 1 ∧ ∀ ε, edgeSign Γ (addBits ε (pathBits p)) =
      c * edgeSign Γ ε * ∏ g ∈ p.interlaced, bitSign (ε g) := by
  classical
  have hsymm : ∀ (A B : Finset F) (ε : F → Bool), ∏ g ∈ symmDiff A B, bitSign (ε g) =
      (∏ g ∈ A, bitSign (ε g)) * ∏ g ∈ B, bitSign (ε g) := by
    intro A B ε
    have h1 := Finset.prod_inter_mul_prod_sdiff A B fun g ↦ bitSign (ε g)
    have h2 := Finset.prod_inter_mul_prod_sdiff B A fun g ↦ bitSign (ε g)
    rw [Finset.inter_comm B A] at h2
    have h3 : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
    rw [symmDiff_def, Finset.prod_union h3, ← h1, ← h2]
    linear_combination -(∏ g ∈ A \ B, bitSign (ε g)) * (∏ g ∈ B \ A, bitSign (ε g)) *
      prod_bitSign_mul_self (A ∩ B) ε
  have key : ∀ (f : F) (q : F → Bool) (B : Finset F) (c : ℂ), c * c = 1 →
      (∀ ε, edgeSign Γ (addBits ε q) = c * edgeSign Γ ε * ∏ g ∈ B, bitSign (ε g)) →
      ∃ c' : ℂ, c' * c' = 1 ∧ ∀ ε, edgeSign Γ (addBits ε (addBits (oneBit f) q)) =
        c' * edgeSign Γ ε * ∏ g ∈ symmDiff (Γ.interlaced f) B, bitSign (ε g) := by
    intro f q B c hc h
    refine ⟨c * ∏ g ∈ B, bitSign (oneBit f g), ?_, fun ε ↦ ?_⟩
    · linear_combination (∏ g ∈ B, bitSign (oneBit f g)) * (∏ g ∈ B, bitSign (oneBit f g)) * hc +
        prod_bitSign_mul_self B (oneBit f)
    · have h1 : ∏ g ∈ B, bitSign (addBits ε (oneBit f) g) =
          (∏ g ∈ B, bitSign (ε g)) * ∏ g ∈ B, bitSign (oneBit f g) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun g _ ↦ bitSign_xor _ _
      rw [← addBits_assoc', h, edgeSign_addBits_oneBit, h1, hsymm]
      ring
  induction p with
  | nil v =>
    refine ⟨1, one_mul 1, fun ε ↦ ?_⟩
    rw [pathBits, addBits_zero, Lattice.Path.interlaced, Finset.prod_empty, one_mul, mul_one]
  | forward f p ih =>
    obtain ⟨c, hc, h⟩ := ih
    exact key f _ _ c hc h
  | backward f p ih =>
    obtain ⟨c, hc, h⟩ := ih
    exact key f _ _ c hc h

/-! ### The Gauss law -/

omit [Fintype P] [DecidableEq F] in
/-- **The parities in a set of positions** are the signs of the edges that leave it. -/
theorem prod_vertexSign_eq_crossing (A : Finset P) (ε : F → Bool) :
    ∏ x ∈ A, vertexSign Γ ε x = ∏ f ∈ Γ.crossing A, bitSign (ε f) := by
  classical
  simp only [vertexSign]
  rw [Finset.prod_comm, ← Finset.prod_subset (Finset.subset_univ (Γ.crossing A)) fun f _ hf ↦ ?_]
  · refine Finset.prod_congr rfl fun f hf ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq, Finset.prod_ite_eq]
    have h1 := Lattice.mem_crossing.1 hf
    by_cases h2 : Γ.src f ∈ A
    · rw [ite_eq_left h2, ite_eq_right fun h3 ↦ h1 (iff_of_true h2 h3), mul_one]
    · rw [ite_eq_right h2, ite_eq_left (by tauto), one_mul]
  · rw [Finset.prod_mul_distrib, Finset.prod_ite_eq, Finset.prod_ite_eq]
    have h1 : Γ.src f ∈ A ↔ Γ.dst f ∈ A := by
      by_contra h
      exact hf (Lattice.mem_crossing.2 h)
    by_cases h2 : Γ.src f ∈ A
    · rw [ite_eq_left h2, ite_eq_left (h1.1 h2), bitSign_mul_self]
    · rw [ite_eq_right h2, ite_eq_right (mt h1.2 h2), one_mul]

/-- **`W` absorbs the string between two neighbouring positions.** Let `ε` obey the Gauss law for
`k`. The product of the parities over the positions in the interval of the edge `f` is the change of
`W` if `f` is added to `ε`, times signs of edges that have a common end with `f`. -/
theorem edgeSign_mul_edgeSign {w : P → (S → α) → ℂ} {ε : F → Bool} {k : S → α}
    (h : IsSolution Γ w ε k) (f : F) :
    ∏ x ∈ Γ.interval f, w x k = edgeSign Γ (addBits ε (oneBit f)) * edgeSign Γ ε *
      ∏ g ∈ Γ.dressing f, bitSign (ε g) := by
  rw [← Finset.prod_congr rfl fun x _ ↦ h x, prod_vertexSign_eq_crossing,
    ← Lattice.dressing_union_interlaced, Finset.prod_union (Lattice.disjoint_dressing_interlaced f),
    edgeSign_addBits_oneBit]
  linear_combination -(∏ g ∈ Γ.dressing f, bitSign (ε g)) *
    (∏ g ∈ Γ.interlaced f, bitSign (ε g)) * edgeSign_mul_self (Γ := Γ) ε

end PositionParity

end LGT

end
