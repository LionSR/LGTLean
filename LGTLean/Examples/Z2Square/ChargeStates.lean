/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.ChargeMeans
import LGTLean.Examples.Z2Square.PlaneLoops

/-!
# The influence of distant static charges on the lowest states

Consider `H = κ Σ_e (1 - X_e) - 2|β| Σ_p W_p - J Σ_v A_v` on the states of the links of the
`L × L` torus, where `A_v` is the product of the `X_e` at the vertex `v`. The operators `A_v`
commute with `H`, and a distribution `s` of static charges is a choice of the eigenvalues
`A_v = s_v = ±1`. Let the finite criterion for the exponential decay of the correlations of the
dual Ising model hold (`LGT.GroupElement.HasFiniteCriterion`), as it does below the critical point
of the `ℤ₂` gauge theory. Let `ψ` and `ψ'` be normalized states of lowest energy with static charges
`s` and `s'` on two tori that are large, also compared with `m`. If the charges agree in the box
`|x_μ| ≤ m`, the means in `ψ` and `ψ'` of every product `Π_{e ∈ G} Z_e Π_{e ∈ F} X_e` with links in
the box `|x_μ| ≤ r < m` differ by at most

`C (2r + 3)⁴ e^{-c (m - r - 1)}`.

The constants `C` and `c > 0` do not depend on the tori, the charges and their number, the values
of the 't Hooft loops, or `J`.

If some vertex meets an odd number of links of `G`, both means are zero. Otherwise `G` is the
boundary of a set of plaquettes (`LGT.Z2.exists_plaquettes`), and the means are convex
combinations of means in Ising models with signs of the couplings on the dual lattice
(`LGT.Z2.IsLowestChargeEnergy.exists_weights`). The products of these signs around the dual
plaquettes are the charges (`LGT.Z2.plaquetteProduct_dualSigns`), and
`LGT.Ising.exists_two_tori_le` applies.

## Main definitions

* `LGT.Z2.IsLowestChargeState`: a state of lowest energy with given static charges.
* `LGT.Z2.HasSignedMeans`: states whose means are those of Ising models with signs.

## Main results

* `LGT.Z2.exists_inner_sub_le_of_hasSignedMeans`, `LGT.Z2.exists_inner_sub_le`.
-/

open Filter Finset ManyBody Matrix Topology

open scoped InnerProductSpace

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Z2

open GroupElement Ising

local notation "ℤ₂" => Multiplicative (ZMod 2)
local notation "𝔼" => (ℤ × ℤ) × Bool

/-! ### Sets of links in a box -/

/-- The plaquettes in `S₀` as vertices of the box on the dual lattice. -/
def boxDualVertices (m : ℕ) (S₀ : Finset (ℤ × ℤ)) : Finset (BoxVertex m) :=
  univ.filter fun p ↦ (p.1 0, p.1 1) ∈ S₀

/-- The link that crosses a link of the dual lattice. -/
def dualBoxLink {m : ℕ} (e : BoxLink m) : 𝔼 :=
  if e.1.2 = 0 then ((e.1.1.1 0 + 1, e.1.1.1 1), true) else ((e.1.1.1 0, e.1.1.1 1 + 1), false)

/-- The links that cross the links in `F` in the box on the dual lattice. -/
def boxDualLinks (m : ℕ) (F : Finset 𝔼) : Finset (BoxLink m) :=
  univ.filter fun e ↦ dualBoxLink e ∈ F

theorem mem_boxDualLinks {m : ℕ} {F : Finset 𝔼} {e : BoxLink m} :
    e ∈ boxDualLinks m F ↔ dualBoxLink e ∈ F := by
  rw [boxDualLinks, mem_filter, and_iff_right (mem_univ _)]

section Torus

variable {L : ℕ} [NeZero L]

local notation "𝓗" => StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)
local notation "𝒞" => ((ZMod L × ZMod L) × Bool → ℤˣ)

theorem intCast_centred (x : ZMod L) : ((centred L x : ℤ) : ZMod L) = x := ZMod.coe_valMinAbs x

/-- A set of plaquettes in a box of the plane, placed on the dual lattice of a large torus. -/
theorem map_boxDualVertices {m r : ℕ} (hrm : r ≤ m)
    (hι : Function.Injective (boxPoint L : BoxVertex m → _)) {S : Finset (ZMod L × ZMod L)}
    {S₀ : Finset (ℤ × ℤ)} (hS₀ : S₀ ⊆ boxVertices r) (hS : S.map (torusVertex L) = S₀) :
    (boxDualVertices m S₀).map ⟨_, hι⟩ = dualVertices S := by
  ext v
  constructor
  · intro hv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.1 hv
    have h1 := (mem_filter.1 hp).2
    rw [← hS] at h1
    obtain ⟨q, hq, h2⟩ := Finset.mem_map.1 h1
    refine Finset.mem_map.2 ⟨q, hq, funext fun μ ↦ ?_⟩
    have h3 : centred L q.1 = p.1 0 := congrArg Prod.fst h2
    have h4 : centred L q.2 = p.1 1 := congrArg Prod.snd h2
    fin_cases μ
    · exact (intCast_centred q.1).symm.trans (by rw [h3]; rfl)
    · exact (intCast_centred q.2).symm.trans (by rw [h4]; rfl)
  · intro hv
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hv
    have h1 : torusVertex L q ∈ S₀ := hS ▸ mem_map_of_mem _ hq
    have h2 := mem_boxVertices.1 (hS₀ h1)
    refine Finset.mem_map.2 ⟨⟨![centred L q.1, centred L q.2], mem_boxVertex.2 fun μ ↦ ?_⟩,
      mem_filter.2 ⟨mem_univ _, h1⟩, funext fun μ ↦ ?_⟩
    · fin_cases μ
      · exact h2.1.trans hrm
      · exact h2.2.trans hrm
    · fin_cases μ
      · exact intCast_centred q.1
      · exact intCast_centred q.2

/-- The dual link of the vertical link that starts at `(a, b)`. -/
theorem dualLinkEquiv_true (a b : ZMod L) :
    dualLinkEquiv ((a, b), true) = (![a - 1, b], 0) := rfl

/-- The dual link of the horizontal link that starts at `(a, b)`. -/
theorem dualLinkEquiv_false (a b : ZMod L) :
    dualLinkEquiv ((a, b), false) = (![a, b - 1], 1) := rfl

/-- The position on the torus of a link of the box on the dual lattice, in terms of the link that
it crosses. -/
theorem boxLinkPoint_eq {m : ℕ} (e : BoxLink m) :
    (boxLinkPoint L e : (Fin 2 → ZMod L) × Fin 2) = dualLinkEquiv
      ((((dualBoxLink e).1.1 : ZMod L), ((dualBoxLink e).1.2 : ZMod L)), (dualBoxLink e).2) := by
  have hfin : ∀ μ : Fin 2, μ = 0 ∨ μ = 1 := by decide
  obtain ⟨⟨p, μ⟩, hpμ⟩ := e
  obtain rfl | rfl := hfin μ
  · change (boxPoint L p, (0 : Fin 2)) =
      dualLinkEquiv ((((p.1 0 + 1 : ℤ) : ZMod L), ((p.1 1 : ℤ) : ZMod L)), true)
    rw [dualLinkEquiv_true]
    refine Prod.ext (funext fun ν ↦ ?_) rfl
    obtain rfl | rfl := hfin ν
    · change ((p.1 0 : ℤ) : ZMod L) = ((p.1 0 + 1 : ℤ) : ZMod L) - 1
      push_cast; ring
    · rfl
  · change (boxPoint L p, (1 : Fin 2)) =
      dualLinkEquiv ((((p.1 0 : ℤ) : ZMod L), ((p.1 1 + 1 : ℤ) : ZMod L)), false)
    rw [dualLinkEquiv_false]
    refine Prod.ext (funext fun ν ↦ ?_) rfl
    obtain rfl | rfl := hfin ν
    · rfl
    · change ((p.1 1 : ℤ) : ZMod L) = ((p.1 1 + 1 : ℤ) : ZMod L) - 1
      push_cast; ring

/-- Every link that starts in the box of size `r` crosses a link of the box of size `m ≥ r + 1` on
the dual lattice. -/
theorem exists_dualBoxLink_eq {m r : ℕ} (hrm : r + 1 ≤ m) {e : 𝔼} (he : e.1 ∈ boxVertices r) :
    ∃ e' : BoxLink m, dualBoxLink e' = e := by
  have hfin : ∀ μ : Fin 2, μ = 0 ∨ μ = 1 := by decide
  have key : ∀ (a b : ℤ) (μ : Fin 2), a.natAbs ≤ m → b.natAbs ≤ m →
      (a + (Pi.single μ 1 : Fin 2 → ℤ) 0).natAbs ≤ m →
      (b + (Pi.single μ 1 : Fin 2 → ℤ) 1).natAbs ≤ m →
        ∃ e' : BoxLink m, dualBoxLink e' =
          if μ = 0 then ((a + 1, b), true) else ((a, b + 1), false) :=
    fun a b μ h1 h2 h3 h4 ↦ ⟨⟨(⟨![a, b], mem_boxVertex.2 fun ν ↦ by
      obtain rfl | rfl := hfin ν <;> assumption⟩, μ), mem_boxVertex.2 fun ν ↦ by
        obtain rfl | rfl := hfin ν <;> assumption⟩, rfl⟩
  obtain ⟨⟨a, b⟩, i⟩ := e
  have h1 := mem_boxVertices.1 he
  dsimp only at h1
  have e0 : (Pi.single 0 1 : Fin 2 → ℤ) 0 = 1 := rfl
  have e1 : (Pi.single 0 1 : Fin 2 → ℤ) 1 = 0 := rfl
  have e2 : (Pi.single 1 1 : Fin 2 → ℤ) 0 = 0 := rfl
  have e3 : (Pi.single 1 1 : Fin 2 → ℤ) 1 = 1 := rfl
  cases i
  · obtain ⟨e', h⟩ := key a (b - 1) 1 (by omega) (by omega) (by omega) (by omega)
    exact ⟨e', by rw [h, ite_eq_right (by decide), sub_add_cancel]⟩
  · obtain ⟨e', h⟩ := key (a - 1) b 0 (by omega) (by omega) (by omega) (by omega)
    exact ⟨e', by rw [h, ite_eq_left rfl, sub_add_cancel]⟩

theorem mem_dualLinks {F : Finset ((ZMod L × ZMod L) × Bool)} {v : (Fin 2 → ZMod L) × Fin 2} :
    v ∈ dualLinks F ↔ ∃ q ∈ F, dualLinkEquiv q = v := by
  rw [dualLinks, Finset.mem_map]
  exact Iff.rfl

/-- The dual links of a set of links in a box of the plane, placed on the dual lattice of a large
torus. -/
theorem map_boxDualLinks {m r : ℕ} (hrm : r + 1 ≤ m)
    (hφ : Function.Injective (boxLinkPoint L : BoxLink m → _))
    {F : Finset ((ZMod L × ZMod L) × Bool)} {F₀ : Finset 𝔼} (hF₀ : ∀ e ∈ F₀, e.1 ∈ boxVertices r)
    (hF : F.map (torusLink L) = F₀) : (boxDualLinks m F₀).map ⟨_, hφ⟩ = dualLinks F := by
  have hcast : ∀ q : (ZMod L × ZMod L) × Bool, ((((torusLink L q).1.1 : ZMod L),
      ((torusLink L q).1.2 : ZMod L)), (torusLink L q).2) = q := fun q ↦
    Prod.ext (Prod.ext (intCast_centred _) (intCast_centred _)) rfl
  ext v
  constructor
  · intro hv
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 hv
    have h1 : dualBoxLink e ∈ F₀ := mem_boxDualLinks.1 he
    rw [← hF] at h1
    obtain ⟨q, hq, h2⟩ := Finset.mem_map.1 h1
    refine mem_dualLinks.2 ⟨q, hq, ?_⟩
    change dualLinkEquiv q = boxLinkPoint L e
    rw [boxLinkPoint_eq, ← h2, hcast]
  · intro hv
    obtain ⟨q, hq, hqv⟩ := mem_dualLinks.1 hv
    have h1 : torusLink L q ∈ F₀ := by rw [← hF]; exact mem_map_of_mem _ hq
    obtain ⟨e, he⟩ := exists_dualBoxLink_eq hrm (hF₀ _ h1)
    have h2 : e ∈ boxDualLinks m F₀ := mem_boxDualLinks.2 (he ▸ h1)
    have h3 : boxLinkPoint L e = dualLinkEquiv q := by rw [boxLinkPoint_eq, he, hcast]
    exact Finset.mem_map.2 ⟨e, h2, h3.trans hqv⟩

/-- The dual links of links in the box of size `r` have their ends in the box of size `r + 1`. -/
theorem boxDualLinks_near {m r : ℕ} {F₀ : Finset 𝔼} (hF₀ : ∀ e ∈ F₀, e.1 ∈ boxVertices r) :
    ∀ e ∈ boxDualLinks m F₀, ∀ μ,
      ((boxSrc e).1 μ).natAbs ≤ r + 1 ∧ ((boxDst e).1 μ).natAbs ≤ r + 1 := by
  have hfin : ∀ μ : Fin 2, μ = 0 ∨ μ = 1 := by decide
  rintro ⟨⟨p, ν⟩, hpν⟩ he μ
  have h0 := mem_boxDualLinks.1 he
  have h1 := mem_boxVertices.1 (hF₀ _ h0)
  change (p.1 μ).natAbs ≤ r + 1 ∧ (p.1 μ + (Pi.single ν 1 : Fin 2 → ℤ) μ).natAbs ≤ r + 1
  obtain rfl | rfl := hfin ν
  · change (p.1 0 + 1).natAbs ≤ r ∧ (p.1 1).natAbs ≤ r at h1
    obtain rfl | rfl := hfin μ
    · rw [Pi.single_eq_same]; omega
    · rw [Pi.single_eq_of_ne (by decide)]; omega
  · change (p.1 0).natAbs ≤ r ∧ (p.1 1 + 1).natAbs ≤ r at h1
    obtain rfl | rfl := hfin μ
    · rw [Pi.single_eq_of_ne (by decide)]; omega
    · rw [Pi.single_eq_same]; omega

theorem boxDualVertices_near {m r : ℕ} {S₀ : Finset (ℤ × ℤ)} (hS₀ : S₀ ⊆ boxVertices r) :
    ∀ p ∈ boxDualVertices m S₀, ∀ μ, (p.1 μ).natAbs ≤ r + 1 := fun p hp μ ↦ by
  have h1 := mem_boxVertices.1 (hS₀ (mem_filter.1 hp).2)
  have hfin : ∀ μ : Fin 2, μ = 0 ∨ μ = 1 := by decide
  dsimp only at h1
  obtain rfl | rfl := hfin μ <;> omega

/-- **The products of the signs around the plaquettes of the dual lattice are the charges.** -/
theorem plaquetteProduct_dualSigns (j : 𝒞) (x y : ZMod L) :
    plaquetteProduct (dualSigns j) x y = linkCharacter j (starConfig (x + 1, y + 1)) := by
  have h1 : ∀ a b : ZMod L, dualSigns j (![a, b], 0) = j ((a + 1, b), true) := fun a b ↦ by
    rw [dualSigns]
    congr 1
    rw [Equiv.symm_apply_eq, dualLinkEquiv_true, add_sub_cancel_right]
  have h2 : ∀ a b : ZMod L, dualSigns j (![a, b], 1) = j ((a, b + 1), false) := fun a b ↦ by
    rw [dualSigns]
    congr 1
    rw [Equiv.symm_apply_eq, dualLinkEquiv_false, add_sub_cancel_right]
  rw [plaquetteProduct, h1, h1, h2, h2, linkCharacter_starConfig]
  dsimp only
  rw [add_sub_cancel_right, add_sub_cancel_right]
  have h3 : ∀ a b c d : ℤˣ, a * b * c * d = b * c * (d * a) := by decide
  exact h3 _ _ _ _

/-- The product of all static charges is one. -/
theorem prod_eq_one_of_mem_chargeSpace {s : ZMod L × ZMod L → ℤˣ} {φ : 𝓗}
    (hφ : φ ∈ chargeSpace L s) (h0 : φ ≠ 0) : ∏ v, s v = 1 := by
  have h1 : ∀ g : 𝒞, linkFun φ g = (((∏ v, s v : ℤˣ) : ℤ) : ℂ) * linkFun φ g := fun g ↦ by
    have h2 := linkFun_gaugeAct_of_mem_chargeSpace hφ (fun _ ↦ -1) g
    simp only [ite_true] at h2
    rw [← h2, gaugeAct_eq_mul]
    congr 1
    funext e
    rw [Pi.mul_apply, gaugeAct, Pi.one_apply, mul_one, Int.units_inv_eq_self, Int.units_mul_self,
      one_mul]
  refine (Int.units_eq_one_or _).resolve_right fun h ↦ h0 (linkFun_injective (funext fun g ↦ ?_))
  have h2 := h1 g
  rw [h] at h2
  push_cast at h2
  have h3 : linkFun φ g = 0 := by linear_combination h2 / 2
  exact h3.trans (congrFun (map_zero linkFunHom) g).symm

variable (L) in
/-- **A lowest state with the static charges `s`**, of norm one. -/
structure IsLowestChargeState (κ b J : ℝ) (s : ZMod L × ZMod L → ℤˣ) (ψ : 𝓗) : Prop where
  /-- The charges. -/
  mem : ψ ∈ chargeSpace L s
  /-- The norm. -/
  norm_eq : ‖torusState L ψ‖ = 1
  /-- The energy. -/
  energy : ∃ E : ℝ, IsLowestChargeEnergy L κ b J s E ∧
    twoFieldHamiltonian L κ b J (0 : ℝ) ψ = (E : ℂ) • ψ

theorem IsLowestChargeState.ne_zero {κ b J : ℝ} {s : ZMod L × ZMod L → ℤˣ} {ψ : 𝓗}
    (h : IsLowestChargeState L κ b J s ψ) : ψ ≠ 0 := fun h0 ↦ by
  have h1 := h.norm_eq
  rw [h0, torusState, show linkFun (0 : 𝓗) = 0 from map_zero linkFunHom, map_zero, norm_zero] at h1
  exact zero_ne_one h1

/-- The links of the plane in a box, as links of a large torus. -/
theorem exists_map_torusLink {r : ℕ} (hL : 2 * r < L) {F₀ : Finset 𝔼}
    (hF₀ : ∀ e ∈ F₀, e.1 ∈ boxVertices r) :
    ∃ F : Finset ((ZMod L × ZMod L) × Bool), F.map (torusLink L) = F₀ := by
  obtain ⟨F, -, hF⟩ := subset_map_iff.1 (show F₀ ⊆ univ.map (torusLink L) from fun e he ↦ by
    have h1 := mem_boxVertices.1 (hF₀ e he)
    exact mem_torusWindow L (by omega) (by omega))
  exact ⟨F, hF.symm⟩

/-- The vertices of the plane in a box are vertices of every large torus. -/
theorem exists_map_torusVertex {r : ℕ} (hL : 2 * r < L) {S₀ : Finset (ℤ × ℤ)}
    (hS₀ : S₀ ⊆ boxVertices r) :
    ∃ S : Finset (ZMod L × ZMod L), S.map (torusVertex L) = S₀ := by
  obtain ⟨S, -, hS⟩ := subset_map_iff.1 (show S₀ ⊆ univ.map (torusVertex L) from fun p hp ↦ by
    have h1 := mem_boxVertices.1 (hS₀ hp)
    exact Finset.mem_map.2 ⟨((p.1 : ZMod L), (p.2 : ZMod L)), mem_univ _,
      Prod.ext (centred_intCast L (by omega)) (centred_intCast L (by omega))⟩)
  exact ⟨S, hS.symm⟩

variable (L) in
/-- **States whose means are those of Ising models with signs**: `ψ` has the charges `s` and the
norm one, and the means of the products of plaquettes and of `X_e` are convex combinations of those
in ground states of the dual Ising model, with signs that have the products `s` around the dual
plaquettes. For `b > 0` the lowest states with the charges `s` are of this kind, and the lowest
states in each of the four classes. -/
structure HasSignedMeans (κ b : ℝ) (s : ZMod L × ZMod L → ℤˣ) (ψ : 𝓗) : Prop where
  /-- The charges. -/
  mem : ψ ∈ chargeSpace L s
  /-- The norm. -/
  norm_eq : ‖torusState L ψ‖ = 1
  /-- The means. -/
  means : ∃ (j : ℤˣ × ℤˣ → 𝒞) (p : ℤˣ × ℤˣ → ℝ),
    (∀ w v, linkCharacter (j w) (starConfig v) = s v) ∧ (∀ w, 0 ≤ p w) ∧ ∑ w, p w = 1 ∧
    ∀ (G F : Finset ((ZMod L × ZMod L) × Bool)) (S : Finset (ZMod L × ZMod L)),
      (∀ g : 𝒞, ∏ e ∈ G, g e = ∏ p ∈ S, plaquetteSign g p) →
        stateInner L ψ (localProduct G F ψ) = ∑ w, (p w : ℂ) *
          signedLoopMean torusSrc torusDst (dualSigns (j w)) κ b (dualVertices S) (dualLinks F)

/-- The states of lowest energy with given static charges have means given by Ising models with
signs. -/
theorem IsLowestChargeState.hasSignedMeans {κ b J : ℝ} (hb : 0 < b) {s : ZMod L × ZMod L → ℤˣ}
    {ψ : 𝓗} (h : IsLowestChargeState L κ b J s ψ) : HasSignedMeans L κ b s ψ := by
  obtain ⟨E, hE, hψE⟩ := h.energy
  obtain ⟨j, p, hj, hp, hp1, H⟩ := hE.exists_weights hb
    (prod_eq_one_of_mem_chargeSpace h.mem h.ne_zero) h.mem hψE
  refine ⟨h.mem, h.norm_eq, j, p, hj, hp, ?_, H⟩
  rw [← inner_torusState, inner_self_eq_norm_sq_to_K, h.norm_eq] at hp1
  have h1 : ((∑ w, p w : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by rw [hp1]; simp
  exact Complex.ofReal_injective h1

/-- **The means on the torus** of the products of local operators. -/
theorem HasSignedMeans.exists_weights {κ b : ℝ} {s : ZMod L × ZMod L → ℤˣ}
    {ψ : 𝓗} (h : HasSignedMeans L κ b s ψ) :
    ∃ (j : ℤˣ × ℤˣ → 𝒞) (p : ℤˣ × ℤˣ → ℝ), (∀ w v, linkCharacter (j w) (starConfig v) = s v) ∧
      (∀ w, 0 ≤ p w) ∧ ∑ w, p w = 1 ∧
      ∀ {m r : ℕ}, 2 * r + 6 < L → r + 1 ≤ m →
        ∀ (hι : Function.Injective (boxPoint L : BoxVertex m → _))
          (hφ : Function.Injective (boxLinkPoint L : BoxLink m → _))
          {G F : Finset 𝔼} {S₀ : Finset (ℤ × ℤ)}, (∀ e ∈ G, e.1 ∈ boxVertices r) →
          (∀ e ∈ F, e.1 ∈ boxVertices r) → S₀ ⊆ boxVertices r → (∀ x y : ℤ,
            Matrix.signOn G ((x, y), true) =
              Matrix.signOn S₀ (x - 1, y) * Matrix.signOn S₀ (x, y) ∧
            Matrix.signOn G ((x, y), false) =
              Matrix.signOn S₀ (x, y - 1) * Matrix.signOn S₀ (x, y)) →
          ⟪torusState L ψ, signFlip G F (torusState L ψ)⟫_ℂ = ∑ w, (p w : ℂ) *
            signedLoopMean torusSrc torusDst (dualSigns (j w)) κ b
              ((boxDualVertices m S₀).map ⟨_, hι⟩) ((boxDualLinks m F).map ⟨_, hφ⟩) := by
  obtain ⟨j, p, hj, hp, hp1, H⟩ := h.means
  refine ⟨j, p, hj, hp, hp1, ?_⟩
  intro m r hL hrm hι hφ G F S₀ hG hF hS₀ hGS
  obtain ⟨G', rfl⟩ := exists_map_torusLink (L := L) (by omega) hG
  obtain ⟨F', hF'⟩ := exists_map_torusLink (L := L) (by omega) hF
  obtain ⟨S, hS⟩ := exists_map_torusVertex (L := L) (by omega) hS₀
  rw [map_boxDualVertices (by omega) hι hS₀ hS, map_boxDualLinks hrm hφ hF hF', ← hF',
    signFlip_torusState, inner_torusState]
  exact H G' F' S (prod_eq_prod_plaquetteSign hL hS₀ hS hGS)

end Torus

/-! ### Two tori -/

/-- Two convex combinations of numbers that are close to each other. -/
theorem norm_sum_sub_sum_le {ι ι' : Type*} [Fintype ι] [Fintype ι'] {p : ι → ℝ} {p' : ι' → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, 0 ≤ p' i) (h1 : ∑ i, p i = 1) (h1' : ∑ i, p' i = 1)
    {z : ι → ℂ} {z' : ι' → ℂ} {ε : ℝ} (h : ∀ i i', ‖z i - z' i'‖ ≤ ε) :
    ‖∑ i, (p i : ℂ) * z i - ∑ i, (p' i : ℂ) * z' i‖ ≤ ε := by
  have h2 : ∑ i, (p i : ℂ) * z i - ∑ i, (p' i : ℂ) * z' i =
      ∑ i, ∑ i', ((p i * p' i' : ℝ) : ℂ) * (z i - z' i') := by
    have h3 : ∑ i, (p i : ℂ) = 1 := by exact_mod_cast h1
    have h3' : ∑ i, (p' i : ℂ) = 1 := by exact_mod_cast h1'
    push_cast
    simp only [mul_sub, sum_sub_distrib]
    congr 1
    · refine sum_congr rfl fun i _ ↦ ?_
      rw [← sum_mul, ← mul_sum, h3', mul_one]
    · rw [sum_comm]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← sum_mul, ← sum_mul, h3, one_mul]
  have h4 : ∑ i, ∑ i', p i * p' i' * ε = ε := by
    simp only [← sum_mul, ← mul_sum, h1', mul_one, h1, one_mul]
  rw [h2, ← h4]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans
    (sum_le_sum fun i' _ ↦ ?_))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (hp i) (hp' i'))]
  exact mul_le_mul_of_nonneg_left (h i i') (mul_nonneg (hp i) (hp' i'))

/-- **The influence of distant charges is exponentially small.** Let `ψ` and `ψ'` be lowest states
with static charges on two tori. If the charges agree in a box, the means of the products of `Z_e`
and `X_e` agree in the middle of the box up to an exponentially small error. The sizes of the tori
and the charges elsewhere, also their number, do not matter. -/
theorem exists_inner_sub_le_of_hasSignedMeans {a β : ℝ} (ha : 0 ≤ a) (hβ : β < 0)
    (h : HasFiniteCriterion a β) :
    ∃ (C κ : ℝ) (L₀ : ℕ), 0 < C ∧ 0 < κ ∧ ∀ (L L' : ℕ) [NeZero L] [NeZero L'], L₀ ≤ L → L₀ ≤ L' →
      ∀ (m r : ℕ), 2 * m + 5 ≤ L → 2 * m + 5 ≤ L' → r + 1 ≤ m → ∀
      (s : ZMod L × ZMod L → ℤˣ) (s' : ZMod L' × ZMod L' → ℤˣ),
      (∀ v ∈ boxVertices m, s ((v.1 : ZMod L), (v.2 : ZMod L)) =
        s' ((v.1 : ZMod L'), (v.2 : ZMod L'))) →
      ∀ ψ ψ', HasSignedMeans L a (-(2 * β)) s ψ → HasSignedMeans L' a (-(2 * β)) s' ψ' →
        ∀ G F : Finset 𝔼, (∀ e ∈ G, e.1 ∈ boxVertices r) → (∀ e ∈ F, e.1 ∈ boxVertices r) →
          ‖⟪torusState L ψ, signFlip G F (torusState L ψ)⟫_ℂ -
            ⟪torusState L' ψ', signFlip G F (torusState L' ψ')⟫_ℂ‖ ≤
              C * (2 * (r + 1 : ℕ) + 1) ^ 4 * Real.exp (-(κ * ((m - (r + 1) : ℕ) : ℝ))) := by
  obtain ⟨C, κ, L₀, hC, hκ, H⟩ := exists_two_tori_le ha hβ h
  refine ⟨C, κ, L₀, hC, hκ, ?_⟩
  intro L L' _ _ hL hL' m r hm hm' hrm s s' hs ψ ψ' hψ hψ' G F hG hF
  by_cases hcl : IsClosedSet G
  · obtain ⟨S₀, hS₀, hGS⟩ := exists_plaquettes hcl hG
    have hι := boxPoint_injective (L := L) (m := m) (by omega)
    have hφ := boxLinkPoint_injective (L := L) (m := m) (by omega)
    have hι' := boxPoint_injective (L := L') (m := m) (by omega)
    have hφ' := boxLinkPoint_injective (L := L') (m := m) (by omega)
    obtain ⟨j, p, hj, hp, hp1, h1⟩ := hψ.exists_weights
    obtain ⟨j', p', hj', hp', hp1', h1'⟩ := hψ'.exists_weights
    rw [h1 (by omega) hrm hι hφ hG hF hS₀ hGS, h1' (by omega) hrm hι' hφ' hG hF hS₀ hGS]
    refine norm_sum_sub_sum_le hp hp' hp1 hp1' fun w w' ↦ ?_
    refine H L L' hL hL' m (r + 1) (by omega) (by omega) _ _ (fun x y hx hx1 hy hy1 ↦ ?_) _ _
      (boxDualVertices_near hS₀) (boxDualLinks_near hF) hι hφ hι' hφ'
    rw [plaquetteProduct_dualSigns, plaquetteProduct_dualSigns, hj, hj']
    have h2 := hs (x + 1, y + 1) (mem_boxVertices.2 (by dsimp only; omega))
    push_cast at h2
    exact h2
  · have h2 : ∀ (M : ℕ) [NeZero M], 2 * m + 5 ≤ M → ∀ (s : ZMod M × ZMod M → ℤˣ) (φ),
        HasSignedMeans M a (-(2 * β)) s φ →
          ⟪torusState M φ, signFlip G F (torusState M φ)⟫_ℂ = 0 := by
      intro M _ hM s φ hφ
      obtain ⟨v, hv, h3⟩ := exists_inner_signFlip_eq_zero hcl hG
      rw [mem_boxVertices] at hv
      exact h3 F _ _ (planeStar_torusState (by omega) (by omega) hφ.mem)
    rw [h2 L hm s ψ hψ, h2 L' hm' s' ψ' hψ', sub_zero, norm_zero]
    positivity

/-- Let the finite criterion hold at `(a, β)`, `a ≥ 0`, `β < 0`. There are `C` and `c > 0` such
that for states of lowest energy with static charges on two large tori, of sides at least `2m + 5`,
whose charges agree in the box of size `m`, the means of every product
`Π_{e ∈ G} Z_e Π_{e ∈ F} X_e` with links in the box of size `r < m` differ by at most
`C (2r + 3)⁴ e^{-c (m - r - 1)}`, for all values of `J`. -/
theorem exists_inner_sub_le {a β : ℝ} (ha : 0 ≤ a) (hβ : β < 0) (h : HasFiniteCriterion a β) :
    ∃ (C κ : ℝ) (L₀ : ℕ), 0 < C ∧ 0 < κ ∧ ∀ (L L' : ℕ) [NeZero L] [NeZero L'], L₀ ≤ L → L₀ ≤ L' →
      ∀ (m r : ℕ), 2 * m + 5 ≤ L → 2 * m + 5 ≤ L' → r + 1 ≤ m → ∀ (J J' : ℝ)
      (s : ZMod L × ZMod L → ℤˣ) (s' : ZMod L' × ZMod L' → ℤˣ),
      (∀ v ∈ boxVertices m, s ((v.1 : ZMod L), (v.2 : ZMod L)) =
        s' ((v.1 : ZMod L'), (v.2 : ZMod L'))) →
      ∀ ψ ψ', IsLowestChargeState L a (-(2 * β)) J s ψ →
        IsLowestChargeState L' a (-(2 * β)) J' s' ψ' →
        ∀ G F : Finset 𝔼, (∀ e ∈ G, e.1 ∈ boxVertices r) → (∀ e ∈ F, e.1 ∈ boxVertices r) →
          ‖⟪torusState L ψ, signFlip G F (torusState L ψ)⟫_ℂ -
            ⟪torusState L' ψ', signFlip G F (torusState L' ψ')⟫_ℂ‖ ≤
              C * (2 * (r + 1 : ℕ) + 1) ^ 4 * Real.exp (-(κ * ((m - (r + 1) : ℕ) : ℝ))) := by
  obtain ⟨C, κ, L₀, hC, hκ, H⟩ := exists_inner_sub_le_of_hasSignedMeans ha hβ h
  exact ⟨C, κ, L₀, hC, hκ, fun L L' _ _ hL hL' m r hm hm' hrm _ _ s s' hs ψ ψ' hψ hψ' ↦
    H L L' hL hL' m r hm hm' hrm s s' hs ψ ψ' (hψ.hasSignedMeans (by linarith))
      (hψ'.hasSignedMeans (by linarith))⟩

end LGT.Z2
