/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.QuantumLink.SublatticeScars

/-!
# The triangle relation between the sublattice scars with `O_kin = ±2` and `O_kin = 0`

Let `h = Lx Ly / 4`, half of the number of active plaquettes. Sau, Stornati, Banerjee and Sen,
arXiv:2311.06773v1, lines 718–747, observe on small lattices that a sublattice scar `ψ` with
`O_kin = 2` consists of configurations with `h` or `h ± 1` clockwise active plaquettes, and that
`𝒪 (ψ - 𝒞 ψ)` is a sublattice scar with `O_kin = 0` made of configurations with `h ± 1` clockwise
active plaquettes (`eq:trianglerelation`). Here `𝒞` is the chirality operator, the product of the
signs of the electric fields on one link of every plaquette, and `𝒪` changes the sign of the
configurations with `h + 1` clockwise active plaquettes. They conjecture this relation for all
lattices with `Ly ≥ 4`.

This file proves the relation, for all even dimensions, between the two spaces of scars with the
stated numbers of clockwise plaquettes: `ψ ↦ 𝒪 (ψ - 𝒞 ψ)` is a linear isomorphism
(`LGT.QuantumLink.triangleEquiv`). The mechanism is the action of `SU(2)` on the zero-energy states
of the spin model: the two spaces are the weight spaces `±1` and `0`, for the first axis, of the
multiplets with spin one.

## Main definitions

* `LGT.QuantumLink.numClockwise` — the number of clockwise active plaquettes.
* `LGT.QuantumLink.chiralityX`, `LGT.QuantumLink.chiralityY` — the chirality operators.
* `LGT.QuantumLink.triangleSign` — the operator `𝒪`.
* `LGT.QuantumLink.unequalScars`, `LGT.QuantumLink.nearEqualScars` — the scars with the stated
  numbers of clockwise plaquettes.

## Main results

* `LGT.QuantumLink.chiralityX_apply_of_flippable`, `LGT.QuantumLink.chiralityY_apply_of_flippable`.
* `LGT.QuantumLink.triangleEquiv`, `LGT.QuantumLink.coe_triangleEquiv`.
-/

open Finset ManyBody

noncomputable section

namespace LGT

namespace QuantumLink

variable {M N : ℕ}

/-- The sign of the electric field of a link, `2 E = ±1`. -/
def fieldSign (b : Bool) : ℂ :=
  if b then 1 else -1

@[simp]
theorem fieldSign_not (b : Bool) : fieldSign (!b) = -fieldSign b := by
  cases b <;> simp [fieldSign]

section Defs

variable [NeZero M] [NeZero N]

/-- The number of active plaquettes around which the electric field circulates clockwise. -/
def numClockwise (c : ZMod 2) (s : Link M N → Bool) : ℕ :=
  #(univ.filter fun a : Active M N c ↦ IsClockwise a.val s)

/-- **The chirality operator** `𝒞_x = Π 2 E_{r,x}`, the product over the horizontal links in every
other row; `p` is the parity of these rows. Every plaquette has exactly one of these links. The
source has `E = ±1/2` in place of `2 E`, and uses that `𝒞_x` has the eigenvalues `±1`. Source:
arXiv:2311.06773v1, `eq:chirality`. -/
def chiralityX (p : ZMod 2) : Module.End ℂ (State M N) :=
  diagEnd fun s ↦ ∏ r with (ZMod.cast r.2 : ZMod 2) = p, fieldSign (s (r, false))

/-- **The chirality operator** `𝒞_y = Π 2 E_{r,y}`, the product over the vertical links in every
other column; `p` is the parity of these columns. Source: arXiv:2311.06773v1, `eq:chirality`. -/
def chiralityY (p : ZMod 2) : Module.End ℂ (State M N) :=
  diagEnd fun s ↦ ∏ r with (ZMod.cast r.1 : ZMod 2) = p, fieldSign (s (r, true))

/-- **The operator `𝒪` of the triangle relation**, which changes the sign of the configurations
with `Lx Ly / 4 + 1` clockwise active plaquettes. Source: arXiv:2311.06773v1, lines 733–737. -/
def triangleSign (c : ZMod 2) : Module.End ℂ (State M N) :=
  diagEnd fun s ↦ if numClockwise c s = M * N / 4 + 1 then -1 else 1

variable (M N) in
/-- **The sublattice scars with `O_kin = 0` and unequal numbers** of clockwise and
counterclockwise active plaquettes, `Lx Ly / 4 ± 1` and `Lx Ly / 4 ∓ 1`. Source:
arXiv:2311.06773v1, lines 588–592. -/
def unequalScars (c : ZMod 2) : Submodule ℂ (State M N) :=
  sublatticeScars M N c 0 ⊓ Finsupp.supported ℂ ℂ
    {s | numClockwise c s + 1 = M * N / 4 ∨ numClockwise c s = M * N / 4 + 1}

variable (M N) in
/-- **The sublattice scars with `O_kin = z` in which the number of clockwise active plaquettes is
`Lx Ly / 4` or `Lx Ly / 4 ± 1`.** Source: arXiv:2311.06773v1, lines 721–723. -/
def nearEqualScars (c : ZMod 2) (z : ℂ) : Submodule ℂ (State M N) :=
  sublatticeScars M N c z ⊓ Finsupp.supported ℂ ℂ
    {s | numClockwise c s + 1 = M * N / 4 ∨ numClockwise c s = M * N / 4 ∨
      numClockwise c s = M * N / 4 + 1}

end Defs

variable [NeZero M] [NeZero N] [Fact (2 ∣ M)] [Fact (2 ∣ N)] {c : ZMod 2}

/-- The numbers of clockwise and counterclockwise active plaquettes in `linkConfig σ`. -/
theorem numClockwise_linkConfig (σ : Finset (Active M N c)) :
    numClockwise c (linkConfig σ) + #σ = 2 * (M * N / 4) := by
  rw [numClockwise, ← card_active_eq (M := M) (N := N) c, ← card_compl_add_card σ]
  congr 2
  ext a
  simp [isClockwise_linkConfig]

omit [Fact (2 ∣ M)] [Fact (2 ∣ N)] in
/-- The product over all vertices, two vertices at a time. -/
private theorem prod_eq_prod_active (f : ZMod M × ZMod N → ℂ) (w : ZMod M × ZMod N)
    (hw : ∀ r, color (r + w) = color r + 1) :
    ∏ r, f r = ∏ a : Active M N c, f a.val * f (a.val + w) := by
  have h1 : ∏ r, f r = (∏ r with color r = c, f r) * ∏ r with color r = c, f (r + w) := by
    rw [← prod_filter_mul_prod_filter_not univ (fun r ↦ color r = c)]
    congr 1
    rw [prod_filter, prod_filter,
      ← Equiv.prod_comp (Equiv.addRight w) fun r ↦ if ¬color r = c then f r else 1]
    refine prod_congr rfl fun r _ ↦ ?_
    have h2 : color (r + w) = c ↔ ¬color r = c := by rw [hw, add_one_eq_iff_ne]
    simp [h2]
  rw [h1, ← prod_mul_distrib, prod_filter, ← Fintype.prod_subtype_mul_prod_subtype
    (fun r ↦ color r = c), Fintype.prod_eq_one (α := {r : ZMod M × ZMod N // ¬color r = c}) _
      fun r ↦ ite_eq_right r.property, mul_one]
  exact Fintype.prod_congr _ _ fun a ↦ ite_eq_left a.property

omit [NeZero M] [Fact (2 ∣ N)] in
private theorem cast_add_one (x : ZMod M) :
    (ZMod.cast (x + 1) : ZMod 2) = ZMod.cast x + 1 := by
  rw [ZMod.cast_add (Fact.out : 2 ∣ M), ZMod.cast_one (Fact.out : 2 ∣ M)]

/-- A sign that depends on the parity of the row or of the column: its product over the active
plaquettes. -/
private theorem prod_sign_active (g : ZMod M × ZMod N → ZMod 2) (p : ZMod 2)
    (hg : ∀ x y, g (x + 1, y + 1) = g (x, y) + 1) :
    ∏ a : Active M N c, (if g a.val = p then (1 : ℂ) else -1) = (-1) ^ (M * N / 4) := by
  have h1 : #(univ.filter fun a : Active M N c ↦ g a.val = p) =
      #(univ.filter fun a : Active M N c ↦ ¬g a.val = p) := by
    refine card_equiv ((Equiv.addRight ((1, 1) : ZMod M × ZMod N)).subtypeEquiv fun r ↦ ?_) ?_
    · obtain ⟨x, y⟩ := r
      change _ ↔ color (x + 1, y + 1) = c
      rw [color_add_one_left, color_add_one_right, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · rintro ⟨⟨x, y⟩, h⟩
      have h2 : g (x + 1, y + 1) = p ↔ ¬g (x, y) = p := by rw [hg, add_one_eq_iff_ne]
      simp only [mem_filter, mem_univ, true_and]
      change _ ↔ ¬g (x + 1, y + 1) = p
      rw [h2, not_not]
  have h2 := card_filter_add_card_filter_not (s := univ) fun a : Active M N c ↦ g a.val = p
  rw [card_univ, card_active_eq] at h2
  rw [prod_ite, prod_const_one, one_mul, prod_const, show #(univ.filter
    fun a : Active M N c ↦ ¬g a.val = p) = M * N / 4 by omega]

/-- **The chirality `𝒞_x`** is `(-1)^{n - Lx Ly / 4}` on the configurations in which all active
plaquettes are flippable and `n` of them are clockwise, whichever rows are used. Source:
arXiv:2311.06773v1, lines 726–728. -/
theorem chiralityX_apply_linkConfig (p : ZMod 2) (ψ : State M N) (σ : Finset (Active M N c)) :
    chiralityX p ψ (linkConfig σ) =
      (-1) ^ (numClockwise c (linkConfig σ) + M * N / 4) * ψ (linkConfig σ) := by
  rw [chiralityX, diagEnd_apply]
  congr 1
  rw [prod_filter, prod_eq_prod_active (c := c) _ (0, 1) (by
    rintro ⟨x, y⟩; rw [Prod.mk_add_mk, add_zero]; exact color_add_one_right x y),
    pow_add, ← prod_sign_active (c := c) (fun r ↦ (ZMod.cast r.2 : ZMod 2)) p
      (fun x y ↦ cast_add_one y), numClockwise, ← prod_const, prod_filter, ← prod_mul_distrib]
  refine Fintype.prod_congr _ _ fun ⟨⟨x, y⟩, h⟩ ↦ ?_
  have h1 := isClockwise_linkConfig σ ⟨(x, y), h⟩
  have h2 := isUp_iff (σ := σ) ⟨(x, y), h⟩
  dsimp only at h1 h2 ⊢
  rw [Prod.mk_add_mk, add_zero]
  dsimp only
  have h3 : (ZMod.cast (y + 1) : ZMod 2) = p ↔ ¬(ZMod.cast y : ZMod 2) = p := by
    rw [cast_add_one, add_one_eq_iff_ne]
  rw [linkConfig_top _ _ _ h, linkConfig_bottom _ _ _ h]
  by_cases h4 : (ZMod.cast y : ZMod 2) = p <;> by_cases h5 : IsUp σ (x, y) <;>
    simp_all [fieldSign]

/-- **The chirality `𝒞_y`** agrees with `𝒞_x` on the configurations in which all active plaquettes
are flippable. Source: arXiv:2311.06773v1, lines 312–314. -/
theorem chiralityY_apply_linkConfig (p : ZMod 2) (ψ : State M N) (σ : Finset (Active M N c)) :
    chiralityY p ψ (linkConfig σ) =
      (-1) ^ (numClockwise c (linkConfig σ) + M * N / 4) * ψ (linkConfig σ) := by
  have hpow : (-1 : ℂ) ^ (numClockwise c (linkConfig σ) + M * N / 4) =
      (-1) ^ (#σ + M * N / 4) := by
    have h := numClockwise_linkConfig σ
    have h1 : (-1 : ℂ) ^ numClockwise c (linkConfig σ) * (-1) ^ #σ = 1 := by
      rw [← pow_add, h, pow_mul]
      simp
    have h2 : (-1 : ℂ) ^ #σ * (-1) ^ #σ = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      simp
    have h3 : (-1 : ℂ) ^ numClockwise c (linkConfig σ) = (-1) ^ #σ := by
      linear_combination (-1 : ℂ) ^ #σ * h1 - (-1 : ℂ) ^ numClockwise c (linkConfig σ) * h2
    rw [pow_add, pow_add, h3]
  rw [chiralityY, diagEnd_apply, hpow]
  congr 1
  rw [prod_filter, prod_eq_prod_active (c := c) _ (1, 0) (by
    rintro ⟨x, y⟩; rw [Prod.mk_add_mk, add_zero]; exact color_add_one_left x y),
    pow_add, ← prod_sign_active (c := c) (fun r ↦ (ZMod.cast r.1 : ZMod 2)) p
      (fun x y ↦ cast_add_one x), ← prod_const, ← univ_inter σ, ← filter_mem_eq_inter, prod_filter,
    ← prod_mul_distrib]
  refine Fintype.prod_congr _ _ fun ⟨⟨x, y⟩, h⟩ ↦ ?_
  have h2 := isUp_iff (σ := σ) ⟨(x, y), h⟩
  dsimp only at h2 ⊢
  rw [Prod.mk_add_mk, add_zero]
  dsimp only
  have h3 : (ZMod.cast (x + 1) : ZMod 2) = p ↔ ¬(ZMod.cast x : ZMod 2) = p := by
    rw [cast_add_one, add_one_eq_iff_ne]
  rw [linkConfig_right _ _ _ h, linkConfig_left _ _ _ h]
  by_cases h4 : (ZMod.cast x : ZMod 2) = p <;> by_cases h5 : IsUp σ (x, y) <;>
    simp_all [fieldSign]

/-- The two chirality operators agree on the states in which all active plaquettes are flippable,
in particular on the sublattice scars. -/
theorem chiralityY_eq_chiralityX {z : ℂ} (p p' : ZMod 2) {ψ : State M N}
    (h : ψ ∈ sublatticeScars M N c z) : chiralityY p ψ = chiralityX p' ψ := by
  refine Finsupp.ext fun s ↦ ?_
  by_cases hs : ψ s = 0
  · rw [chiralityX, chiralityY, diagEnd_apply, diagEnd_apply, hs, mul_zero, mul_zero]
  · rw [eq_linkConfig ((mem_sublatticeScars_iff.mp h).1 s hs), chiralityX_apply_linkConfig,
      chiralityY_apply_linkConfig]

/-- **The operation of the triangle relation in the spin model**: `𝒪 (ψ - 𝒞 ψ)` is twice the
difference of the parts of `ψ` with `h + 1` and with `h - 1` counterclockwise plaquettes. -/
theorem triangleSign_sub_apply_linkConfig (p : ZMod 2) (ψ : State M N) {σ : Finset (Active M N c)}
    (hs : ψ (linkConfig σ) ≠ 0 → #σ + 1 = M * N / 4 ∨ #σ = M * N / 4 ∨ #σ = M * N / 4 + 1) :
    triangleSign c (ψ - chiralityX p ψ) (linkConfig σ) =
      2 * triangle (M * N / 4) (fun σ ↦ ψ (linkConfig σ)) σ := by
  have hn := numClockwise_linkConfig σ
  rw [triangleSign, diagEnd_apply, Finsupp.sub_apply, chiralityX_apply_linkConfig (c := c),
    triangle_apply]
  generalize M * N / 4 = h at *
  generalize numClockwise c (linkConfig σ) = n at *
  by_cases h0 : ψ (linkConfig σ) = 0
  · simp [h0]
  have hodd (k : ℕ) : (-1 : ℂ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; simp
  have heven (k : ℕ) : (-1 : ℂ) ^ (2 * k) = 1 := by rw [pow_mul]; simp
  rcases hs h0 with h1 | h1 | h1
  · have h2 : n = h + 1 := by omega
    rw [h2, show h + 1 + h = 2 * h + 1 by ring, hodd, ite_eq_left rfl, ite_eq_right (by omega),
      ite_eq_left h1]
    ring
  · have h2 : n = h := by omega
    rw [h2, show h + h = 2 * h by ring, heven, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    ring
  · have h2 : h = n + 1 := by omega
    rw [h2, show n + (n + 1) = 2 * n + 1 by ring, hodd, ite_eq_right (by omega),
      ite_eq_left (by omega)]
    ring

omit [NeZero M] [NeZero N] [Fact (2 ∣ M)] [Fact (2 ∣ N)] in
private theorem mem_supported {S : Set (Link M N → Bool)} {ψ : State M N} :
    ψ ∈ Finsupp.supported ℂ ℂ S ↔ ∀ s, ψ s ≠ 0 → s ∈ S := by
  rw [Finsupp.mem_supported]
  exact ⟨fun h s hs ↦ h (Finsupp.mem_support_iff.mpr hs),
    fun h s hs ↦ h s (Finsupp.mem_support_iff.mp hs)⟩

/-- The scars with `O_kin = 0` and unequal numbers of clockwise and counterclockwise plaquettes in
the spin model. -/
theorem mem_unequalScars_iff {ψ : State M N} : ψ ∈ unequalScars M N c ↔
    ψ ∈ sublatticeScars M N c 0 ∧ ∀ σ : Finset (Active M N c), ψ (linkConfig σ) ≠ 0 →
      #σ + 1 = M * N / 4 ∨ #σ = M * N / 4 + 1 := by
  rw [unequalScars, Submodule.mem_inf, mem_supported]
  refine and_congr_right fun h ↦ ⟨fun h1 σ hσ ↦ ?_, fun h1 s hs ↦ ?_⟩
  · have h2 := numClockwise_linkConfig σ
    have h3 := h1 _ hσ
    simp only [Set.mem_ofPred_eq] at h3
    omega
  · have h4 := eq_linkConfig ((mem_sublatticeScars_iff.mp h).1 s hs)
    rw [h4] at hs ⊢
    have h2 := numClockwise_linkConfig (univ.filter fun a : Active M N c ↦
      IsCounterclockwise a.val s)
    have h3 := h1 _ hs
    simp only [Set.mem_ofPred_eq]
    omega

/-- The scars with a number of clockwise plaquettes near `h` in the spin model. -/
theorem mem_nearEqualScars_iff {z : ℂ} {ψ : State M N} : ψ ∈ nearEqualScars M N c z ↔
    ψ ∈ sublatticeScars M N c z ∧ ∀ σ : Finset (Active M N c), ψ (linkConfig σ) ≠ 0 →
      #σ + 1 = M * N / 4 ∨ #σ = M * N / 4 ∨ #σ = M * N / 4 + 1 := by
  rw [nearEqualScars, Submodule.mem_inf, mem_supported]
  refine and_congr_right fun h ↦ ⟨fun h1 σ hσ ↦ ?_, fun h1 s hs ↦ ?_⟩
  · have h2 := numClockwise_linkConfig σ
    have h3 := h1 _ hσ
    simp only [Set.mem_ofPred_eq] at h3
    omega
  · have h4 := eq_linkConfig ((mem_sublatticeScars_iff.mp h).1 s hs)
    rw [h4] at hs ⊢
    have h2 := numClockwise_linkConfig (univ.filter fun a : Active M N c ↦
      IsCounterclockwise a.val s)
    have h3 := h1 _ hs
    simp only [Set.mem_ofPred_eq]
    omega

/-- **The triangle relation, from `O_kin = ±2` to `O_kin = 0`.** If `ψ` is a sublattice scar with
`O_kin = 2 ε`, `ε = ±1`, whose configurations have `h` or `h ± 1` clockwise active plaquettes,
`h = Lx Ly / 4`, then `𝒪 (ψ - 𝒞 ψ)` is a sublattice scar with `O_kin = 0` whose configurations have
`h ± 1` clockwise active plaquettes. Source: arXiv:2311.06773v1, `eq:trianglerelation`. -/
theorem triangleSign_sub_mem {ε : ℂ} (hε : ε = 1 ∨ ε = -1) (p : ZMod 2) {ψ : State M N}
    (hψ : ψ ∈ nearEqualScars M N c (2 * ε)) :
    triangleSign c (ψ - chiralityX p ψ) ∈ unequalScars M N c := by
  obtain ⟨h1, h2⟩ := mem_nearEqualScars_iff.mp hψ
  obtain ⟨h3, h4, h5⟩ := mem_sublatticeScars_iff.mp h1
  have h6 : (fun σ : Finset (Active M N c) ↦ triangleSign c (ψ - chiralityX p ψ) (linkConfig σ)) =
      (2 : ℂ) • triangle (M * N / 4) fun σ ↦ ψ (linkConfig σ) :=
    funext fun σ ↦ triangleSign_sub_apply_linkConfig p ψ (h2 σ)
  have hε2 : (-ε) ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  refine mem_unequalScars_iff.mpr ⟨mem_sublatticeScars_iff.mpr ⟨fun s hs ↦ h3 s fun h0 ↦ hs ?_,
    ?_⟩, fun σ hσ ↦ ?_⟩
  · rw [triangleSign, diagEnd_apply, Finsupp.sub_apply, chiralityX, diagEnd_apply, h0]
    ring
  · rw [h6]
    refine Submodule.smul_mem _ _ ⟨?_, h5.triangle _⟩
    rw [flipSum_triangle (card_active_eq c) hε2 (by rw [h4]; congr 1; ring) h2, neg_zero, zero_smul]
  · have h7 := congrFun h6 σ
    rw [h7, Pi.smul_apply, triangle_apply] at hσ
    split_ifs at hσ with h8 h9
    · exact .inr h8
    · exact .inl h9
    · simp at hσ

/-- **The triangle relation is a linear isomorphism** `ψ ↦ 𝒪 (ψ - 𝒞 ψ)` from the sublattice scars
with `O_kin = 2 ε`, `ε = ±1`, whose configurations have `h` or `h ± 1` clockwise active plaquettes,
`h = Lx Ly / 4`, onto the sublattice scars with `O_kin = 0` whose configurations have `h ± 1`
clockwise active plaquettes, on every torus with even dimensions. Source of the relation:
arXiv:2311.06773v1, `eq:trianglerelation`, conjectured there in lines 746–747. -/
def triangleEquiv (M N : ℕ) [NeZero M] [NeZero N] [Fact (2 ∣ M)] [Fact (2 ∣ N)] (c : ZMod 2)
    {ε : ℂ} (hε : ε = 1 ∨ ε = -1) (p : ZMod 2) :
    nearEqualScars M N c (2 * ε) ≃ₗ[ℂ] unequalScars M N c :=
  LinearEquiv.ofBijective
    (((triangleSign c * (1 - chiralityX p)).domRestrict _).codRestrict _
      fun ψ ↦ triangleSign_sub_mem hε p ψ.property) <| by
    have hε2 : (-ε) ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
    constructor
    · refine (injective_iff_map_eq_zero _).mpr fun ψ h ↦ ?_
      obtain ⟨h1, h2⟩ := mem_nearEqualScars_iff.mp ψ.property
      obtain ⟨h3, h4, h5⟩ := mem_sublatticeScars_iff.mp h1
      have h6 : triangle (M * N / 4)
          (fun σ : Finset (Active M N c) ↦ ψ.val (linkConfig σ)) = 0 := by
        funext σ
        have h7 := triangleSign_sub_apply_linkConfig p ψ.val (h2 σ)
        have h8 : triangleSign c (ψ.val - chiralityX p ψ.val) = 0 := congrArg Subtype.val h
        rw [h8, Finsupp.zero_apply] at h7
        simpa using h7.symm
      have h7 := triangle_injective hε2 (by rw [h4]; congr 1; ring) h2 h6
      refine Subtype.ext (Finsupp.ext fun s ↦ ?_)
      by_contra hs
      have h8 := congrFun h7 (univ.filter fun a : Active M N c ↦ IsCounterclockwise a.val s)
      rw [← eq_linkConfig (h3 s hs)] at h8
      exact hs h8
    · intro φ
      obtain ⟨h1, h2⟩ := mem_unequalScars_iff.mp φ.property
      obtain ⟨h3, h4, h5⟩ := mem_sublatticeScars_iff.mp h1
      have h4 : flipSum (fun σ : Finset (Active M N c) ↦ φ.val (linkConfig σ)) = 0 := by
        rw [h4, neg_zero, zero_smul]
      set f := triangleInv (M * N / 4) (-ε) fun σ : Finset (Active M N c) ↦ φ.val (linkConfig σ)
        with hf
      have h6 : f ∈ spinScars M N c (2 * ε) :=
        ⟨by rw [flipSum_triangleInv (card_active_eq c) hε2 h4 h2]; congr 1; ring,
          h5.triangleInv h4 _ _⟩
      obtain ⟨ψ, hψ⟩ := (scarEquiv M N c (2 * ε)).surjective ⟨f, h6⟩
      have h7 (σ : Finset (Active M N c)) : ψ.val (linkConfig σ) = f σ :=
        congrFun (congrArg Subtype.val hψ) σ
      have h8 : ψ.val ∈ nearEqualScars M N c (2 * ε) := by
        refine mem_nearEqualScars_iff.mpr ⟨ψ.property, fun σ hσ ↦ ?_⟩
        rw [h7, hf, triangleInv] at hσ
        split_ifs at hσ with h9
        · exact .inr (.inl h9)
        · rw [triangle_apply] at hσ
          split_ifs at hσ with h10 h11
          · exact .inr (.inr h10)
          · exact .inl h11
          · simp at hσ
      refine ⟨(2 : ℂ)⁻¹ • ⟨ψ.val, h8⟩, ?_⟩
      rw [map_smul]
      refine Subtype.ext (Finsupp.ext fun s ↦ ?_)
      change (2 : ℂ)⁻¹ * triangleSign c (ψ.val - chiralityX p ψ.val) s = φ.val s
      by_cases hs : ∀ a : Active M N c, IsFlippable a.val s
      · rw [eq_linkConfig hs, triangleSign_sub_apply_linkConfig p ψ.val
          ((mem_nearEqualScars_iff.mp h8).2 _), funext h7, hf, triangle_triangleInv _ h2]
        ring
      · have h9 : φ.val s = 0 := by
          by_contra h
          exact hs (h3 s h)
        have h10 : ψ.val s = 0 := by
          by_contra h
          exact hs ((mem_sublatticeScars_iff.mp ψ.property).1 s h)
        rw [triangleSign, diagEnd_apply, Finsupp.sub_apply, chiralityX, diagEnd_apply, h9, h10]
        ring

theorem coe_triangleEquiv {ε : ℂ} (hε : ε = 1 ∨ ε = -1) (p : ZMod 2)
    (ψ : nearEqualScars M N c (2 * ε)) :
    (triangleEquiv M N c hε p ψ).val = triangleSign c (ψ.val - chiralityX p ψ.val) :=
  rfl

/-- **The numbers of scars at the corners of the triangle agree**: the dimensions of the spaces of
scars with `O_kin = 2`, `0` and `-2` in the triangle relation. Source: arXiv:2311.06773v1, lines
711–716. -/
theorem finrank_nearEqualScars {ε : ℂ} (hε : ε = 1 ∨ ε = -1) :
    Module.finrank ℂ (nearEqualScars M N c (2 * ε)) = Module.finrank ℂ (unequalScars M N c) :=
  (triangleEquiv M N c hε 0).finrank_eq

end QuantumLink

end LGT

end
