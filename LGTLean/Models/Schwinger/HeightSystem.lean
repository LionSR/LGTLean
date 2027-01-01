/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Schwinger.HeightExchange
import LGTLean.Models.Schwinger.WalkEnergy

/-!
# Energies of height configurations and the exchange inequality

A height configuration of the staggered chain is an integer function `L` on `M + 1` columns whose
step into the column `j` lies in `{0, 1}` for odd `j` and in `{-1, 0}` for even `j`, with given
values on a set of columns. Its potential is `J Σ u_j L_j² + m Σ |step|`, and a hop changes one
height by one.

`LGT.HeightSystem.energy_add_le` compares the lowest energies of two pairs of such systems. By
`LGT.HeightExchange` it suffices to check the fixed values and the electric energy for one pair
of configurations and its exchange.
-/

open Finset

noncomputable section

namespace LGT

namespace HeightSystem

open HeightExchange WalkEnergy

variable {M : ℕ}

/-- The lower one of the two allowed steps into the column `j`: `0` for odd `j`, `-1` for even
`j`. The step into the column `j` belongs to the site `j - 1`. -/
def lower (j : Fin (M + 1)) : ℤ := if (j : ℕ) % 2 = 1 then 0 else -1

/-- The steps of `L` are allowed. -/
def Steps (L : Fin (M + 1) → ℤ) : Prop :=
  ∀ i j : Fin (M + 1), (i : ℕ) + 1 = j → L j - L i = lower j ∨ L j - L i = lower j + 1

/-- The configurations with the values `f` on the columns in `F`. -/
def Conf (F : Fin (M + 1) → Prop) (f : Fin (M + 1) → ℤ) : Type :=
  {L : Fin (M + 1) → ℤ // Steps L ∧ ∀ j, F j → L j = f j}

theorem Steps.abs_sub_le {L : Fin (M + 1) → ℤ} (h : Steps L) (j : Fin (M + 1)) :
    |L j - L 0| ≤ j := by
  obtain ⟨j, hj⟩ := j
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 := h ⟨j, by omega⟩ ⟨j + 1, hj⟩ rfl
    simp only [lower] at h2
    rw [abs_le] at h1 ⊢
    push_cast at h1 ⊢
    split_ifs at h2 <;> omega

/-- The configurations with a given value on the first column are finitely many. -/
theorem finite_conf {F : Fin (M + 1) → Prop} (f : Fin (M + 1) → ℤ) (h0 : F 0) :
    Finite (Conf F f) := by
  refine Finite.of_injective
    (β := Fin (M + 1) → Set.Icc (f 0 - M : ℤ) (f 0 + M)) (fun L j ↦ ⟨L.1 j, ?_⟩) ?_
  · have h1 := abs_le.mp (L.2.1.abs_sub_le j)
    rw [L.2.2 0 h0] at h1
    have h2 := j.isLt
    constructor <;> omega
  · intro L L' h
    exact Subtype.ext (funext fun j ↦ congrArg Subtype.val (congrFun h j))

/-- One height changes by one. -/
def Hop (a b : Fin (M + 1) → ℤ) : Prop := ∃ j, (∀ i, i ≠ j → b i = a i) ∧ |b j - a j| = 1

/-- The number of nonzero steps. -/
def particles (L : Fin (M + 1) → ℤ) : ℤ := ∑ i : Fin M, |L i.succ - L i.castSucc|

/-- The potential `J Σ u_j L_j² + m Σ |step|`. -/
def potential (J m : ℝ) (u : Fin (M + 1) → ℤ) (L : Fin (M + 1) → ℤ) : ℝ :=
  J * ((∑ j, u j * L j ^ 2 : ℤ) : ℝ) + m * (particles L : ℝ)

/-- The system of the configurations with the values `f` on `F` and electric weights `u`. -/
def system (J m : ℝ) (F : Fin (M + 1) → Prop) (f u : Fin (M + 1) → ℤ) :
    System (Conf F f) where
  hop a b := Hop a.1 b.1
  symm := by
    rintro a b ⟨j, h1, h2⟩
    exact ⟨j, fun i hi ↦ (h1 i hi).symm, by rw [abs_sub_comm]; exact h2⟩
  irrefl := by
    rintro a ⟨j, -, h⟩
    simp at h
  V a := potential J m u a.1

/-- A pair `(P', Q')` obtained from `(P, Q)` by the exchange with shift `s` on the columns
`c`. The columns in `b` with `P - Q - s > 0` belong to `c`, and `c` contains the neighbours of its
members at which
`P - Q - s > 0`. -/
structure Slice (b : Fin (M + 1) → Prop) (s : ℤ) (P Q P' Q' : Fin (M + 1) → ℤ)
    (c : Fin (M + 1) → Prop) : Prop where
  steps₁ : Steps P
  steps₂ : Steps Q
  mem : ∀ j, b j → 0 < P j - Q j - s → c j
  pos : ∀ j, c j → 0 < P j - Q j - s
  near : ∀ i j, c i → Near i j → 0 < P j - Q j - s → c j
  on : ∀ j, c j → P' j = P j - s ∧ Q' j = Q j + s
  off : ∀ j, ¬ c j → P' j = Q j ∧ Q' j = P j

theorem particles_add {a a' : Fin (M + 1) → ℤ × ℤ}
    (h : ∀ i : Fin M,
      ((a' i.succ).1 - (a' i.castSucc).1 = (a i.succ).1 - (a i.castSucc).1 ∧
        (a' i.succ).2 - (a' i.castSucc).2 = (a i.succ).2 - (a i.castSucc).2) ∨
      ((a' i.succ).1 - (a' i.castSucc).1 = (a i.succ).2 - (a i.castSucc).2 ∧
        (a' i.succ).2 - (a' i.castSucc).2 = (a i.succ).1 - (a i.castSucc).1)) :
    particles (fun j ↦ (a' j).1) + particles (fun j ↦ (a' j).2) =
      particles (fun j ↦ (a j).1) + particles fun j ↦ (a j).2 := by
  simp only [particles, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rcases h i with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, add_comm]

/-- **The exchange inequality.** If for every pair of configurations of the systems `1` and `2`
the exchange with shift `s` on a set of columns containing `b` gives configurations of the
systems `3` and `4`, with electric energy lower by at least `g`, then the sum of the lowest
energies of the systems `3` and `4` is lower than that of the systems `1` and `2` by at
least `J g`. -/
theorem energy_add_le {J m w : ℝ} (hJ : 0 ≤ J) (hw : 0 ≤ w)
    {F₁ F₂ F₃ F₄ : Fin (M + 1) → Prop} {f₁ f₂ f₃ f₄ u₁ u₂ u₃ u₄ : Fin (M + 1) → ℤ}
    [Fintype (Conf F₁ f₁)] [Fintype (Conf F₂ f₂)] [Fintype (Conf F₃ f₃)] [Fintype (Conf F₄ f₄)]
    [Nonempty (Conf F₁ f₁)] [Nonempty (Conf F₂ f₂)] [Nonempty (Conf F₃ f₃)]
    [Nonempty (Conf F₄ f₄)] (b : Fin (M + 1) → Prop) (s g : ℤ)
    (hb : ∀ P Q : Fin (M + 1) → ℤ, Steps P → Steps Q → (∀ j, F₁ j → P j = f₁ j) →
      (∀ j, F₂ j → Q j = f₂ j) →
      ∀ j, b j → 0 ≤ P j - Q j - s)
    (hout : ∀ P Q P' Q' c, (∀ j, F₁ j → P j = f₁ j) → (∀ j, F₂ j → Q j = f₂ j) →
      Slice b s P Q P' Q' c →
      (∀ j, F₃ j → P' j = f₃ j) ∧ (∀ j, F₄ j → Q' j = f₄ j) ∧
        ∑ j, u₃ j * P' j ^ 2 + ∑ j, u₄ j * Q' j ^ 2 + g ≤
          ∑ j, u₁ j * P j ^ 2 + ∑ j, u₂ j * Q j ^ 2) :
    (system J m F₃ f₃ u₃).energy w + (system J m F₄ f₄ u₄).energy w + J * g ≤
      (system J m F₁ f₁ u₁).energy w + (system J m F₂ f₂ u₂).energy w := by
  classical
  refine energy_add_le_of_form fun ψ φ hψ hφ ↦ energy_add_le_form hw (fun k ↦ ?_) hψ hφ
  -- the pair of height functions on space and time
  let Z : (Fin (k + 1) → Conf F₁ f₁ × Conf F₂ f₂) → Fin (k + 1) × Fin (M + 1) → ℤ × ℤ :=
    fun z x ↦ ((z x.1).1.1 x.2, (z x.1).2.1 x.2)
  let B : Set (Fin (k + 1) × Fin (M + 1)) := {x | b x.2}
  let E := fun z ↦ exch B s (Z z)
  let W : Set (Fin (k + 1) → Conf F₁ f₁ × Conf F₂ f₂) := {z | ∀ t : Fin k,
    z t.castSucc = z t.succ ∨ PairHop (system J m F₁ f₁ u₁) (system J m F₂ f₂ u₂)
      (z t.castSucc) (z t.succ)}
  have hhop : ∀ p q : Conf F₁ f₁ × Conf F₂ f₂,
      PairHop (system J m F₁ f₁ u₁) (system J m F₂ f₂ u₂) p q →
        HeightExchange.PairHop (fun j ↦ (p.1.1 j, p.2.1 j)) fun j ↦ (q.1.1 j, q.2.1 j) := by
    rintro ⟨p₁, p₂⟩ ⟨q₁, q₂⟩ (⟨⟨j, h1, h2⟩, h3⟩ | ⟨h3, ⟨j, h1, h2⟩⟩)
    · simp only at h3
      subst h3
      exact ⟨j, fun i hi ↦ Prod.ext (h1 i hi) rfl, .inl ⟨h2, rfl⟩⟩
    · simp only at h3
      subst h3
      exact ⟨j, fun i hi ↦ Prod.ext rfl (h1 i hi), .inr ⟨rfl, h2⟩⟩
  have hwalk : ∀ z ∈ W, IsWalk lower (Z z) := by
    intro z hz
    refine ⟨fun t i j hij ↦ ⟨(z t).1.2.1 i j hij, (z t).2.2.1 i j hij⟩, fun t t' ht ↦ ?_⟩
    have h1 := hz ⟨t, by omega⟩
    have h2 : (⟨t, by omega⟩ : Fin k).castSucc = t := rfl
    have h3 : (⟨t, by omega⟩ : Fin k).succ = t' := Fin.ext ht
    rw [h2, h3] at h1
    rcases h1 with h1 | h1
    · left
      simp only [Z, h1]
    · exact .inr (hhop _ _ h1)
  have hB : ∀ z, ∀ x ∈ B, 0 ≤ excess s (Z z) x := fun z x hx ↦
    hb _ _ (z x.1).1.2.1 (z x.1).2.2.1 (z x.1).1.2.2 (z x.1).2.2.2 x.2 hx
  -- the slices of the exchange
  have hslice : ∀ z ∈ W, ∀ t, Slice b s (z t).1.1 (z t).2.1 (fun j ↦ (E z (t, j)).1)
      (fun j ↦ (E z (t, j)).2) fun j ↦ (t, j) ∈ cluster Edge B (excess s (Z z)) := by
    intro z hz t
    refine ⟨(z t).1.2.1, (z t).2.2.1, fun j hj hj' ↦ mem_cluster_of_mem hj hj',
      fun j hj ↦ (pos_of_mem_cluster hj : 0 < excess s (Z z) (t, j)), fun i j hi hij hj ↦
        mem_cluster_of_step hi (.inl ⟨rfl, hij⟩) hj, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · exact ⟨congrArg Prod.fst (exchange_of_mem hj), congrArg Prod.snd (exchange_of_mem hj)⟩
    · exact ⟨congrArg Prod.fst (exchange_of_notMem hj),
        congrArg Prod.snd (exchange_of_notMem hj)⟩
  have hgood : ∀ z ∈ W, ∀ t,
      (Steps (fun j ↦ (E z (t, j)).1) ∧ ∀ j, F₃ j → (E z (t, j)).1 = f₃ j) ∧
        (Steps (fun j ↦ (E z (t, j)).2) ∧ ∀ j, F₄ j → (E z (t, j)).2 = f₄ j) := by
    intro z hz t
    have h1 := hout _ _ _ _ _ (z t).1.2.2 (z t).2.2.2 (hslice z hz t)
    have h2 := (hwalk z hz).exch (B := B) (s := s) |>.allowed t
    exact ⟨⟨fun i j hij ↦ (h2 i j hij).1, h1.1⟩, ⟨fun i j hij ↦ (h2 i j hij).2, h1.2.1⟩⟩
  let Φ : (Fin (k + 1) → Conf F₁ f₁ × Conf F₂ f₂) → Fin (k + 1) → Conf F₃ f₃ × Conf F₄ f₄ :=
    fun z t ↦ if h : z ∈ W then (⟨_, (hgood z h t).1⟩, ⟨_, (hgood z h t).2⟩) else
      (Classical.arbitrary _, Classical.arbitrary _)
  have hΦ : ∀ z ∈ W, ∀ t j, ((Φ z t).1.1 j, (Φ z t).2.1 j) = E z (t, j) := by
    intro z hz t j
    simp only [Φ, hz, dite_true]
  refine ⟨Φ, fun z hz z' hz' hzz ↦ ?_, fun z hz t ↦ ⟨fun hs ↦ ⟨?_, ?_⟩, fun hh ↦ ?_⟩⟩
  · -- injectivity
    have h1 : E z = E z' := by
      funext ⟨t, j⟩
      rw [← hΦ z hz, ← hΦ z' hz', hzz]
    have h2 := (hwalk z hz).exch_injective (hwalk z' hz') (hB z) (hB z') h1
    funext t
    refine Prod.ext (Subtype.ext (funext fun j ↦ ?_)) (Subtype.ext (funext fun j ↦ ?_))
    · exact congrArg Prod.fst (congrFun h2 (t, j))
    · exact congrArg Prod.snd (congrFun h2 (t, j))
  · -- a step without a hop
    have h1 := ((hwalk z hz).step_exch (B := B) (s := s) (t := t.castSucc) (t' := t.succ)
      rfl).1 (by simp only [Z, hs])
    refine Prod.ext (Subtype.ext (funext fun j ↦ ?_)) (Subtype.ext (funext fun j ↦ ?_))
    · have h2 := congrArg Prod.fst (congrFun h1 j)
      exact (congrArg Prod.fst (hΦ z hz t.castSucc j)).trans
        (h2.symm.trans (congrArg Prod.fst (hΦ z hz t.succ j)).symm)
    · have h2 := congrArg Prod.snd (congrFun h1 j)
      exact (congrArg Prod.snd (hΦ z hz t.castSucc j)).trans
        (h2.symm.trans (congrArg Prod.snd (hΦ z hz t.succ j)).symm)
  · -- the potential
    have h1 := (hout _ _ _ _ _ (z t.castSucc).1.2.2 (z t.castSucc).2.2.2
      (hslice z hz t.castSucc)).2.2
    have h2 := particles_add (a := fun j ↦ Z z (t.castSucc, j))
      (a' := fun j ↦ E z (t.castSucc, j)) fun i ↦
        (hwalk z hz).increments (B := B) (s := s) (x := (t.castSucc, i.castSucc))
          (y := (t.castSucc, i.succ)) (.inl ⟨rfl, .inl rfl⟩)
    have h3 : (Φ z t.castSucc).1.1 = fun j ↦ (E z (t.castSucc, j)).1 :=
      funext fun j ↦ congrArg Prod.fst (hΦ z hz _ j)
    have h4 : (Φ z t.castSucc).2.1 = fun j ↦ (E z (t.castSucc, j)).2 :=
      funext fun j ↦ congrArg Prod.snd (hΦ z hz _ j)
    simp only [system, potential, h3, h4]
    have h5 : (particles (fun j ↦ (E z (t.castSucc, j)).1) : ℝ) +
        particles (fun j ↦ (E z (t.castSucc, j)).2) =
          particles (z t.castSucc).1.1 + particles (z t.castSucc).2.1 := by exact_mod_cast h2
    have h6 : ((∑ j, u₃ j * (E z (t.castSucc, j)).1 ^ 2 : ℤ) : ℝ) +
        ((∑ j, u₄ j * (E z (t.castSucc, j)).2 ^ 2 : ℤ) : ℝ) + g ≤
          ((∑ j, u₁ j * (z t.castSucc).1.1 j ^ 2 : ℤ) : ℝ) +
            ((∑ j, u₂ j * (z t.castSucc).2.1 j ^ 2 : ℤ) : ℝ) := by exact_mod_cast h1
    have h7 := mul_le_mul_of_nonneg_left h6 hJ
    have h8 := congrArg (m * ·) h5
    simp only [mul_add] at h7 h8
    linarith
  · -- a hop
    have h1 := ((hwalk z hz).step_exch (B := B) (s := s) (t := t.castSucc) (t' := t.succ)
      rfl).2 (hhop _ _ hh)
    obtain ⟨j, h2, h3⟩ := h1
    have e : ∀ t j, (Φ z t).1.1 j = (E z (t, j)).1 ∧ (Φ z t).2.1 j = (E z (t, j)).2 :=
      fun t j ↦ ⟨congrArg Prod.fst (hΦ z hz t j), congrArg Prod.snd (hΦ z hz t j)⟩
    have h4 : ∀ i, i ≠ j → (Φ z t.succ).1.1 i = (Φ z t.castSucc).1.1 i ∧
        (Φ z t.succ).2.1 i = (Φ z t.castSucc).2.1 i := by
      intro i hi
      rw [(e _ _).1, (e _ _).1, (e _ _).2, (e _ _).2]
      exact ⟨congrArg Prod.fst (h2 i hi), congrArg Prod.snd (h2 i hi)⟩
    rcases h3 with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · refine .inl ⟨⟨j, fun i hi ↦ (h4 i hi).1, ?_⟩, Subtype.ext (funext fun i ↦ ?_)⟩
      · rw [(e _ _).1, (e _ _).1]
        exact h5
      · by_cases hi : i = j
        · subst hi
          rw [(e _ _).2, (e _ _).2]
          exact h6.symm
        · exact (h4 i hi).2.symm
    · refine .inr ⟨Subtype.ext (funext fun i ↦ ?_), ⟨j, fun i hi ↦ (h4 i hi).2, ?_⟩⟩
      · by_cases hi : i = j
        · subst hi
          rw [(e _ _).1, (e _ _).1]
          exact h5.symm
        · exact (h4 i hi).1.symm
      · rw [(e _ _).2, (e _ _).2]
        exact h6

end HeightSystem

end LGT

end
