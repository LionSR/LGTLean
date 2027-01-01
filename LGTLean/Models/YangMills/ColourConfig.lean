/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.PartialRotationSchur
import LGTLean.Reduction.ConfigClusteringOn
import LGTLean.Reduction.ReferenceColours
import LGTLean.Reduction.SelectedHeights

/-!
# The configurations of a string of flux inside a set of sites

On a finite lattice let a string of flux in the irreducible representation `A` lie on a path with
the links `s_0, …, s_{r-1}` and the vertices `p_0, …, p_r`, all different
(`LGT.YangMills.MatterSites.IsStringPath`). For a set `X` of sites
`LGT.YangMills.MatterSites.IsRefOn` describes the configurations that have in `X` the representation
`A` on the links of the string, no flux on the other links, and the matter in the reference state.
If the colours of consecutive links of the string agree, such a configuration is given by colours of
the vertices of the path (`LGT.YangMills.MatterSites.colourConfig`). The file describes what
changes with the colour of one vertex.
-/

open Matrix ManyBody Module LGT.CompactGroup LGT.ProductVacuum LGT.FluxTail
open scoped TensorProduct lp InnerProductSpace

noncomputable section

namespace LGT

/-- The restriction to a set of configurations commutes with an operator that preserves the set. -/
theorem commute_cut_of_apply_ne_zero {Z : Type*} {U : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)} {B : Set Z}
    (h : ∀ x y, U (ketL2 y) x ≠ 0 → (x ∈ B ↔ y ∈ B)) : Commute (cut B) U := by
  refine ext_ketL2_apply fun x y ↦ ?_
  change cut B (U (ketL2 y)) x = U (cut B (ketL2 y)) x
  by_cases h0 : U (ketL2 y) x = 0
  · have h1 : cut B (U (ketL2 y)) x = 0 := by
      by_cases hx : x ∈ B
      · rw [cut_apply_of_mem hx, h0]
      · rw [cut_apply_of_notMem hx]
    rw [h1]
    by_cases hy : y ∈ B
    · rw [LocalCutoff.cut_ketL2_of_mem hy, h0]
    · rw [LocalCutoff.cut_ketL2_of_notMem hy, map_zero]
      rfl
  · by_cases hx : x ∈ B
    · rw [cut_apply_of_mem hx, LocalCutoff.cut_ketL2_of_mem ((h x y h0).1 hx)]
    · rw [cut_apply_of_notMem hx, LocalCutoff.cut_ketL2_of_notMem fun hy ↦ hx ((h x y h0).2 hy),
        map_zero]
      rfl

/-- A value of `T ψ` that is not zero comes from a configuration in `ψ`. -/
theorem exists_ne_zero_of_apply_ne_zero {Z : Type*} {T : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)} {ψ : ℓ²(Z, ℂ)}
    {x : Z} (h : T ψ x ≠ 0) : ∃ y, ψ y ≠ 0 ∧ T (ketL2 y) x ≠ 0 := by
  by_contra! h0
  have h1 := ((hasSum_smul_ketL2 ψ).mapL T).mapL (lp.evalCLM ℂ (fun _ : Z ↦ ℂ) 2 x)
  have h2 : HasSum (fun y ↦ (lp.evalCLM ℂ (fun _ : Z ↦ ℂ) 2 x) (T (ψ y • ketL2 y))) (0 : ℂ) := by
    refine hasSum_zero.congr_fun fun y ↦ ?_
    rw [map_smul, map_smul]
    change ψ y * T (ketL2 y) x = 0
    by_cases hy : ψ y = 0
    · rw [hy, zero_mul]
    · rw [h0 y hy, mul_zero]
  exact h (h1.unique h2)

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

/-- **A path without self-intersections** with the links `s` and the vertices `p`. -/
structure IsStringPath {V E : Type*} (Λ : Lattice V E) {r : ℕ} (s : Fin r → E)
    (p : Fin (r + 1) → V) : Prop where
  injective : Function.Injective p
  src : ∀ k, Λ.src (s k) = p k.castSucc
  dst : ∀ k, Λ.dst (s k) = p k.succ

theorem IsStringPath.link_injective {V E : Type*} {Λ : Lattice V E} {r : ℕ} {s : Fin r → E}
    {p : Fin (r + 1) → V} (h : IsStringPath Λ s p) : Function.Injective s := fun k l hkl ↦
  Fin.castSucc_injective _ (h.injective (by rw [← h.src, ← h.src, hkl]))

section Config

variable {ι : Type*} {d : ι → Type*} {m V E : Type*} {r : ℕ} {o : Σ J, d J × d J} {μ₀ : m}
  {μ : V → m} {A : ι} {s : Fin r → E} {X : Finset (E ⊕ V)}
  {x y : E ⊕ V → (Σ J, d J × d J) × m}

variable (o μ₀ μ s) in
/-- **In `X` the only flux is on the links of the string**, the matter is in the reference state,
and the idle factors are in their idle states. -/
structure IsQuietOn (X : Finset (E ⊕ V)) (x : E ⊕ V → (Σ J, d J × d J) × m) : Prop where
  off : ∀ e, .inl e ∈ X → (∀ k, s k ≠ e) → (x (.inl e)).1.1 = o.1
  idle : ∀ e, .inl e ∈ X → (x (.inl e)).2 = μ₀
  site : ∀ v, .inr v ∈ X → x (.inr v) = (o, μ v)

variable (o μ₀ μ A s) in
/-- **The labels of the reference in `X`**: moreover the links of the string carry `A`. -/
structure IsRefOn (X : Finset (E ⊕ V)) (x : E ⊕ V → (Σ J, d J × d J) × m) : Prop extends
    IsQuietOn o μ₀ μ s X x where
  on : ∀ k, .inl (s k) ∈ X → (x (.inl (s k))).1.1 = A

theorem IsRefOn.congr (h : IsRefOn o μ₀ μ A s X x) (hxy : ∀ t ∈ X, x t = y t) :
    IsRefOn o μ₀ μ A s X y where
  off e he h' := by rw [← hxy _ he]; exact h.off e he h'
  idle e he := by rw [← hxy _ he]; exact h.idle e he
  site v hv := by rw [← hxy _ hv]; exact h.site v hv
  on k hk := by rw [← hxy _ hk]; exact h.on k hk

theorem IsRefOn.mono {X' : Finset (E ⊕ V)} (h : IsRefOn o μ₀ μ A s X x) (hX : X' ⊆ X) :
    IsRefOn o μ₀ μ A s X' x where
  off e he h' := h.off e (hX he) h'
  idle e he := h.idle e (hX he)
  site v hv := h.site v (hX hv)
  on k hk := h.on k (hX hk)

theorem IsRefOn.of_sameSector {δ : V → m → ℝ} (hμ : ∀ v ν, δ v ν = δ v (μ v) → ν = μ v)
    (h : IsRefOn o μ₀ μ A s X y) (hxy : SameSector δ x y) : IsRefOn o μ₀ μ A s X x where
  off e he h' := by rw [hxy.link]; exact h.off e he h'
  idle e he := by rw [hxy.idle]; exact h.idle e he
  site v hv := by
    have h1 := h.site v hv
    refine Prod.ext ?_ (hμ v _ ?_)
    · rw [hxy.site, h1]
    · rw [hxy.matter, h1]
  on k hk := by rw [hxy.link]; exact h.on k hk

open Classical in
variable (μ₀ s) in
/-- **The string with the colours `c` of the vertices** in `X`, and the configuration `y` on the
other sites. -/
def colourConfig (X : Finset (E ⊕ V)) (y : E ⊕ V → (Σ J, d J × d J) × m) (c : Fin (r + 1) → d A) :
    E ⊕ V → (Σ J, d J × d J) × m
  | .inl e => if h : ∃ k, s k = e ∧ .inl e ∈ X then
      (⟨A, c h.choose.castSucc, c h.choose.succ⟩, μ₀) else y (.inl e)
  | .inr v => y (.inr v)

theorem colourConfig_on (hs : Function.Injective s) (c : Fin (r + 1) → d A) {k : Fin r}
    (hk : .inl (s k) ∈ X) :
    colourConfig μ₀ s X y c (.inl (s k)) = (⟨A, c k.castSucc, c k.succ⟩, μ₀) := by
  have h : ∃ l, s l = s k ∧ .inl (s k) ∈ X := ⟨k, rfl, hk⟩
  have h1 : h.choose = k := hs h.choose_spec.1
  refine (dite_eq_left h).trans ?_
  rw [h1]

theorem colourConfig_off (c : Fin (r + 1) → d A) {t : E ⊕ V}
    (ht : ∀ k, .inl (s k) ∈ X → t ≠ .inl (s k)) : colourConfig μ₀ s X y c t = y t := by
  rcases t with e | v
  · refine dite_eq_right ?_
    rintro ⟨k, rfl, hk⟩
    exact ht k hk rfl
  · rfl

theorem colourConfig_of_notMem (c : Fin (r + 1) → d A) {t : E ⊕ V} (ht : t ∉ X) :
    colourConfig μ₀ s X y c t = y t :=
  colourConfig_off c fun _ hk h ↦ ht (h ▸ hk)

theorem isRefOn_colourConfig (hs : Function.Injective s) (h : IsRefOn o μ₀ μ A s X y)
    (c : Fin (r + 1) → d A) : IsRefOn o μ₀ μ A s X (colourConfig μ₀ s X y c) where
  off e he h' := by
    rw [colourConfig_off c fun k _ h1 ↦ h' k (Sum.inl_injective h1).symm]
    exact h.off e he h'
  idle e he := by
    by_cases h1 : ∃ k, s k = e
    · obtain ⟨k, rfl⟩ := h1
      rw [colourConfig_on hs c he]
    · push Not at h1
      rw [colourConfig_off c fun k _ h2 ↦ h1 k (Sum.inl_injective h2).symm]
      exact h.idle e he
  site v hv := h.site v hv
  on k hk := by rw [colourConfig_on hs c hk]

/-- Changing the colour of the vertex after a link and before the next one. -/
theorem colourConfig_update_pair [DecidableEq E] [DecidableEq V] (hs : Function.Injective s)
    (c : Fin (r + 1) → d A) {k l : Fin r} (hkl : k.succ = l.castSucc) (hk : .inl (s k) ∈ X)
    (hl : .inl (s l) ∈ X) (t : d A) :
    colourConfig μ₀ s X y (Function.update c k.succ t) =
      Function.update (Function.update (colourConfig μ₀ s X y c) (.inl (s l))
        (⟨A, t, c l.succ⟩, μ₀)) (.inl (s k)) (⟨A, c k.castSucc, t⟩, μ₀) := by
  have hkl' : l ≠ k := fun h ↦ by
    subst h
    exact absurd hkl (Fin.castSucc_lt_succ (i := l)).ne'
  funext z
  by_cases h1 : z = .inl (s k)
  · subst h1
    rw [Function.update_self, colourConfig_on hs _ hk, Function.update_self,
      Function.update_of_ne (Fin.castSucc_lt_succ (i := k)).ne]
  rw [Function.update_of_ne h1]
  by_cases h2 : z = .inl (s l)
  · subst h2
    rw [Function.update_self, colourConfig_on hs _ hl, ← hkl, Function.update_self,
      Function.update_of_ne fun h ↦ hkl' (Fin.succ_injective _ h)]
  rw [Function.update_of_ne h2]
  by_cases h3 : ∃ j, .inl (s j) ∈ X ∧ z = .inl (s j)
  · obtain ⟨j, hj, rfl⟩ := h3
    rw [colourConfig_on hs _ hj, colourConfig_on hs _ hj, Function.update_of_ne,
      Function.update_of_ne]
    · exact fun h ↦ h1 (by rw [Fin.succ_injective _ h])
    · rw [hkl]
      exact fun h ↦ h2 (by rw [Fin.castSucc_injective _ h])
  · push Not at h3
    rw [colourConfig_off _ h3, colourConfig_off _ h3]

/-- Changing the colour of a vertex at which only the outgoing link is in `X`. -/
theorem colourConfig_update_out [DecidableEq E] [DecidableEq V] (hs : Function.Injective s)
    (c : Fin (r + 1) → d A) {l : Fin r} (hl : .inl (s l) ∈ X)
    (hin : ∀ k : Fin r, k.succ = l.castSucc → .inl (s k) ∉ X) (t : d A) :
    colourConfig μ₀ s X y (Function.update c l.castSucc t) =
      Function.update (colourConfig μ₀ s X y c) (.inl (s l)) (⟨A, t, c l.succ⟩, μ₀) := by
  funext z
  by_cases h2 : z = .inl (s l)
  · subst h2
    rw [Function.update_self, colourConfig_on hs _ hl, Function.update_self,
      Function.update_of_ne (Fin.castSucc_lt_succ (i := l)).ne']
  rw [Function.update_of_ne h2]
  by_cases h3 : ∃ j, .inl (s j) ∈ X ∧ z = .inl (s j)
  · obtain ⟨j, hj, rfl⟩ := h3
    rw [colourConfig_on hs _ hj, colourConfig_on hs _ hj, Function.update_of_ne,
      Function.update_of_ne]
    · exact fun h ↦ hin j h hj
    · exact fun h ↦ h2 (by rw [Fin.castSucc_injective _ h])
  · push Not at h3
    rw [colourConfig_off _ h3, colourConfig_off _ h3]

/-- Changing the colour of a vertex at which only the incoming link is in `X`. -/
theorem colourConfig_update_in [DecidableEq E] [DecidableEq V] (hs : Function.Injective s)
    (c : Fin (r + 1) → d A) {k : Fin r} (hk : .inl (s k) ∈ X)
    (hout : ∀ l : Fin r, k.succ = l.castSucc → .inl (s l) ∉ X) (t : d A) :
    colourConfig μ₀ s X y (Function.update c k.succ t) =
      Function.update (colourConfig μ₀ s X y c) (.inl (s k)) (⟨A, c k.castSucc, t⟩, μ₀) := by
  funext z
  by_cases h2 : z = .inl (s k)
  · subst h2
    rw [Function.update_self, colourConfig_on hs _ hk, Function.update_self,
      Function.update_of_ne (Fin.castSucc_lt_succ (i := k)).ne]
  rw [Function.update_of_ne h2]
  by_cases h3 : ∃ j, .inl (s j) ∈ X ∧ z = .inl (s j)
  · obtain ⟨j, hj, rfl⟩ := h3
    rw [colourConfig_on hs _ hj, colourConfig_on hs _ hj, Function.update_of_ne,
      Function.update_of_ne]
    · exact fun h ↦ h2 (by rw [Fin.succ_injective _ h])
    · exact fun h ↦ hout j h.symm hj
  · push Not at h3
    rw [colourConfig_off _ h3, colourConfig_off _ h3]

/-- The colour of a vertex without links of the string in `X` does not matter. -/
theorem colourConfig_update_none (hs : Function.Injective s) (c : Fin (r + 1) → d A)
    {i : Fin (r + 1)} (hin : ∀ k : Fin r, k.succ = i → .inl (s k) ∉ X)
    (hout : ∀ l : Fin r, l.castSucc = i → .inl (s l) ∉ X) (t : d A) :
    colourConfig μ₀ s X y (Function.update c i t) = colourConfig μ₀ s X y c := by
  funext z
  by_cases h3 : ∃ j, .inl (s j) ∈ X ∧ z = .inl (s j)
  · obtain ⟨j, hj, rfl⟩ := h3
    rw [colourConfig_on hs _ hj, colourConfig_on hs _ hj, Function.update_of_ne,
      Function.update_of_ne]
    · exact fun h ↦ hin j h hj
    · exact fun h ↦ hout j h hj
  · push Not at h3
    rw [colourConfig_off _ h3, colourConfig_off _ h3]

end Config

end MatterSites

end YangMills

end LGT

end
