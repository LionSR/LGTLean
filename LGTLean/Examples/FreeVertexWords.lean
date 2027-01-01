/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FillingGapTorus
import LGTLean.Examples.FreeVertices
import LGTLean.Gauge.Lattices.SquareTorusWindings
import LGTLean.Reduction.EffectiveStar

/-!
# Selection rules of the centre for the couplings of a lattice gauge theory

A translation of the links by central elements multiplies the hopping term of a link by the phase of
the link, and a plaquette by the holonomy of the phases. Suppose that every plaquette has at least
four links, all different, and that two plaquettes share at most one link. Then for a coupling `i`
and a set `S` of at most two other couplings there are translations that leave the couplings in `S`
invariant and change `i` by the phase `ω` or `ω⁻¹`
(`LGT.YangMills.MatterSites.exists_exponent`), and among four different couplings there is one for
which this holds with the three others. A state without flux is invariant under all these
translations. So in the fourth order of the effective theory only single couplings and pairs
contribute (`LGT.YangMills.MatterSites.isAveraged_coupling`), if the centre of the gauge group
contains a phase `ω ≠ 1` with a power `1`.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PatternGap LGT.ProductVacuum
open scoped lp TensorProduct InnerProductSpace

noncomputable section

namespace LGT

/-! ### Exponents along a path -/

namespace Lattice.Path

variable {V E : Type*} [DecidableEq E] {Λ : Lattice V E}

/-- The sum of a function of the links along a path, with the signs of the directions. -/
def exponent {x y : V} (p : Λ.Path x y) (m : E → ℤ) : ℤ :=
  Multiplicative.toAdd (p.holonomy fun e ↦ Multiplicative.ofAdd (m e))

omit [DecidableEq E] in
theorem exponent_add {x y : V} (p : Λ.Path x y) (m m' : E → ℤ) :
    p.exponent (m + m') = p.exponent m + p.exponent m' :=
  congrArg Multiplicative.toAdd (holonomy_mul (fun e ↦ Multiplicative.ofAdd (m e))
    (fun e ↦ Multiplicative.ofAdd (m' e)) p)

omit [DecidableEq E] in
theorem exponent_zero : ∀ {x y : V} (p : Λ.Path x y), p.exponent 0 = 0
  | _, _, .nil _ => rfl
  | _, _, .forward e p => by
    have h := exponent_zero p
    change 0 + p.exponent 0 = 0
    rw [h, add_zero]
  | _, _, .backward e p => by
    have h := exponent_zero p
    change -0 + p.exponent 0 = 0
    rw [h, neg_zero, add_zero]

theorem exponent_single_of_notMem (e : E) (c : ℤ) : ∀ {x y : V} (p : Λ.Path x y),
    e ∉ p.links → p.exponent (Pi.single e c) = 0
  | _, _, .nil _, _ => rfl
  | _, _, .forward e' p, h => by
    rw [links, Finset.mem_insert, not_or] at h
    change (Pi.single e c : E → ℤ) e' + p.exponent (Pi.single e c) = 0
    rw [exponent_single_of_notMem e c p h.2, Pi.single_eq_of_ne (Ne.symm h.1), add_zero]
  | _, _, .backward e' p, h => by
    rw [links, Finset.mem_insert, not_or] at h
    change -(Pi.single e c : E → ℤ) e' + p.exponent (Pi.single e c) = 0
    rw [exponent_single_of_notMem e c p h.2, Pi.single_eq_of_ne (Ne.symm h.1), neg_zero, add_zero]

/-- A link of a path that uses no link twice counts with one sign. -/
theorem exists_exponent_single {e : E} : ∀ {x y : V} (p : Λ.Path x y), p.linkList.Nodup →
    e ∈ p.links → ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ c, p.exponent (Pi.single e c) = ε * c
  | _, _, .nil _, _, h => by simp [links] at h
  | _, _, .forward e' p, hp, h => by
    rw [linkList_forward, List.nodup_cons, ← List.mem_toFinset, ← links_eq_toFinset_linkList] at hp
    by_cases he : e = e'
    · subst he
      refine ⟨1, .inl rfl, fun c ↦ ?_⟩
      change (Pi.single e c : E → ℤ) e + p.exponent (Pi.single e c) = 1 * c
      rw [exponent_single_of_notMem e c p hp.1, Pi.single_eq_same, add_zero, one_mul]
    · rw [links, Finset.mem_insert] at h
      obtain ⟨ε, hε, h1⟩ := exists_exponent_single p hp.2 (h.resolve_left he)
      refine ⟨ε, hε, fun c ↦ ?_⟩
      change (Pi.single e c : E → ℤ) e' + p.exponent (Pi.single e c) = ε * c
      rw [h1, Pi.single_eq_of_ne (Ne.symm he), zero_add]
  | _, _, .backward e' p, hp, h => by
    rw [linkList_backward, List.nodup_cons, ← List.mem_toFinset, ← links_eq_toFinset_linkList] at hp
    by_cases he : e = e'
    · subst he
      refine ⟨-1, .inr rfl, fun c ↦ ?_⟩
      change -(Pi.single e c : E → ℤ) e + p.exponent (Pi.single e c) = -1 * c
      rw [exponent_single_of_notMem e c p hp.1, Pi.single_eq_same, add_zero, neg_one_mul]
    · rw [links, Finset.mem_insert] at h
      obtain ⟨ε, hε, h1⟩ := exists_exponent_single p hp.2 (h.resolve_left he)
      refine ⟨ε, hε, fun c ↦ ?_⟩
      change -(Pi.single e c : E → ℤ) e' + p.exponent (Pi.single e c) = ε * c
      rw [h1, Pi.single_eq_of_ne (Ne.symm he), neg_zero, zero_add]

omit [DecidableEq E] in
/-- The holonomy of the powers of one element. -/
theorem holonomy_zpow {A : Type*} [Group A] (w : A) (m : E → ℤ) : ∀ {x y : V} (p : Λ.Path x y),
    p.holonomy (fun e ↦ w ^ m e) = w ^ p.exponent m
  | _, _, .nil _ => (zpow_zero w).symm
  | _, _, .forward e p => by
    change w ^ m e * p.holonomy _ = w ^ (m e + p.exponent m)
    rw [holonomy_zpow w m p, zpow_add]
  | _, _, .backward e p => by
    change (w ^ m e)⁻¹ * p.holonomy _ = w ^ (-m e + p.exponent m)
    rw [holonomy_zpow w m p, zpow_add, zpow_neg]

end Lattice.Path

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

/-! ### The translations that change one coupling -/

section Exponents

variable {V E P : Type*} [DecidableEq E] {Λ : Lattice V E} (plaq : P → Σ x : V, Λ.Path x x)

/-- The exponent of the phase of a coupling. -/
def couplingExponent (i : P ⊕ E) (m : E → ℤ) : ℤ :=
  Sum.elim (fun p ↦ (plaq p).2.exponent m) m i

/-- **The conditions on the plaquettes**: at least four links, all different, and two plaquettes
share at most one link. -/
structure HasSimplePlaquettes : Prop where
  nodup : ∀ p, (plaq p).2.linkList.Nodup
  four_le : ∀ p, 4 ≤ (plaq p).2.links.card
  inter : ∀ p q, p ≠ q → ((plaq p).2.links ∩ (plaq q).2.links).card ≤ 1

variable {plaq}

/-- The links of a coupling. -/
def couplingLinks (plaq : P → Σ x : V, Λ.Path x x) : P ⊕ E → Finset E :=
  Sum.elim (fun p ↦ (plaq p).2.links) fun e ↦ {e}

omit [DecidableEq E] in
theorem couplingExponent_add (i : P ⊕ E) (m m' : E → ℤ) :
    couplingExponent plaq i (m + m') = couplingExponent plaq i m + couplingExponent plaq i m' := by
  rcases i with p | e
  exacts [(plaq p).2.exponent_add m m', rfl]

omit [DecidableEq E] in
theorem couplingExponent_zero (i : P ⊕ E) : couplingExponent plaq i 0 = 0 := by
  rcases i with p | e
  exacts [(plaq p).2.exponent_zero, rfl]

theorem couplingExponent_single_of_notMem {i : P ⊕ E} {e : E} (h : e ∉ couplingLinks plaq i)
    (c : ℤ) : couplingExponent plaq i (Pi.single e c) = 0 := by
  rcases i with p | e'
  · exact (plaq p).2.exponent_single_of_notMem e c h
  · exact Pi.single_eq_of_ne (M := fun _ ↦ ℤ) (fun h1 ↦ h (Finset.mem_singleton.2 h1.symm)) c

variable (hp : HasSimplePlaquettes plaq)

include hp

theorem exists_couplingExponent_single {i : P ⊕ E} {e : E} (h : e ∈ couplingLinks plaq i) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ c, couplingExponent plaq i (Pi.single e c) = ε * c := by
  rcases i with p | e'
  · exact (plaq p).2.exists_exponent_single (hp.nodup p) h
  · obtain rfl := Finset.mem_singleton.1 h
    exact ⟨1, .inl rfl, fun c ↦ by
      change (Pi.single e c : E → ℤ) e = _
      rw [Pi.single_eq_same, one_mul]⟩

/-- A plaquette shares at most one link with another coupling. -/
theorem card_inter_couplingLinks_le {p : P} {j : P ⊕ E} (h : .inl p ≠ j) :
    ((plaq p).2.links ∩ couplingLinks plaq j).card ≤ 1 := by
  rcases j with q | e
  · exact hp.inter p q fun h1 ↦ h (h1 ▸ rfl)
  · exact (Finset.card_le_card Finset.inter_subset_right).trans (Finset.card_singleton e).le

/-- A plaquette has a link outside fewer than four other couplings. -/
theorem exists_link_notMem {p : P} {S : Finset (P ⊕ E)} (hS : .inl p ∉ S) (hS3 : S.card ≤ 3) :
    ∃ e ∈ (plaq p).2.links, ∀ j ∈ S, e ∉ couplingLinks plaq j := by
  classical
  by_contra! h
  have h1 : (plaq p).2.links ⊆ S.biUnion fun j ↦ (plaq p).2.links ∩ couplingLinks plaq j :=
    fun e he ↦ by
      obtain ⟨j, hj, h2⟩ := h e he
      exact Finset.mem_biUnion.2 ⟨j, hj, Finset.mem_inter.2 ⟨he, h2⟩⟩
  have h2 := (Finset.card_le_card h1).trans (Finset.card_biUnion_le_card_mul S _ 1 fun j hj ↦
    card_inter_couplingLinks_le hp fun h3 ↦ hS (h3 ▸ hj))
  have h3 := hp.four_le p
  omega

/-- **The translations that change one coupling and not the others.** -/
theorem exists_exponent {i : P ⊕ E} {S : Finset (P ⊕ E)} (hi : i ∉ S)
    (hS : S.card ≤ 2 ∨ S.card ≤ 3 ∧ ((∃ p, i = .inl p) ∨ ∀ j ∈ S, ∃ e, j = .inr e)) :
    ∃ m : E → ℤ, (couplingExponent plaq i m = 1 ∨ couplingExponent plaq i m = -1) ∧
      ∀ j ∈ S, couplingExponent plaq j m = 0 := by
  classical
  rcases i with p | e
  · obtain ⟨e, he, heS⟩ := exists_link_notMem hp hi (by omega)
    obtain ⟨ε, hε, h1⟩ := exists_couplingExponent_single hp (i := .inl p) he
    refine ⟨Pi.single e 1, ?_, fun j hj ↦ couplingExponent_single_of_notMem (heS j hj) 1⟩
    rwa [h1, mul_one]
  · have he1 : couplingExponent plaq (.inr e : P ⊕ E) (Pi.single e 1) = 1 := Pi.single_eq_same e 1
    by_cases hall : ∀ j ∈ S, ∃ e', j = .inr e'
    · refine ⟨Pi.single e 1, .inl he1, fun j hj ↦ ?_⟩
      obtain ⟨e', rfl⟩ := hall j hj
      exact couplingExponent_single_of_notMem (fun h ↦ hi (by
        rw [Finset.mem_singleton.1 h]; exact hj)) 1
    · have hS2 : S.card ≤ 2 := hS.resolve_right fun h ↦ hall (h.2.resolve_left fun ⟨p, hp'⟩ ↦ by
        simp at hp')
      -- a compensating link for every coupling of `S`
      have key : ∀ j ∈ S, ∃ m : E → ℤ, m e = 0 ∧
          couplingExponent plaq j m = -couplingExponent plaq j (Pi.single e 1) ∧
            ∀ k ∈ S, k ≠ j → couplingExponent plaq k m = 0 := fun j hj ↦ by
        by_cases hje : e ∈ couplingLinks plaq j
        · rcases j with q | e'
          · have h1 : .inl q ∉ insert (.inr e) (S.erase (.inl q)) := by simp
            have h2 : (insert (.inr e) (S.erase (.inl q))).card ≤ 3 :=
              (Finset.card_insert_le _ _).trans (by rw [Finset.card_erase_of_mem hj]; omega)
            obtain ⟨e₁, he₁, h3⟩ := exists_link_notMem hp h1 h2
            obtain ⟨ε, hε, h4⟩ := exists_couplingExponent_single hp (i := .inl q) he₁
            have h5 : e₁ ≠ e := fun h ↦ h3 _ (Finset.mem_insert_self _ _)
              (Finset.mem_singleton.2 h)
            refine ⟨Pi.single e₁ (-(ε * couplingExponent plaq (.inl q) (Pi.single e 1))),
              Pi.single_eq_of_ne (Ne.symm h5) _, ?_, fun k hk hkq ↦
                couplingExponent_single_of_notMem (h3 k (Finset.mem_insert_of_mem
                  (Finset.mem_erase.2 ⟨hkq, hk⟩))) _⟩
            rw [h4]
            rcases hε with rfl | rfl <;> ring
          · exact absurd (Finset.mem_singleton.1 hje ▸ hj) hi
        · refine ⟨0, rfl, ?_, fun k _ _ ↦ couplingExponent_zero k⟩
          rw [couplingExponent_zero, couplingExponent_single_of_notMem hje, neg_zero]
      choose! m hm0 hm1 hm2 using key
      have hsum : ∀ k (T : Finset (P ⊕ E)), couplingExponent plaq k (∑ j ∈ T, m j) =
          ∑ j ∈ T, couplingExponent plaq k (m j) := fun k T ↦ by
        induction T using Finset.induction_on with
        | empty => exact couplingExponent_zero k
        | insert j T hj ih =>
          rw [Finset.sum_insert hj, Finset.sum_insert hj, couplingExponent_add, ih]
      refine ⟨Pi.single e 1 + ∑ j ∈ S, m j, .inl ?_, fun k hk ↦ ?_⟩
      · rw [couplingExponent_add, he1, hsum]
        refine add_eq_left.2 (Finset.sum_eq_zero fun j hj ↦ hm0 j hj)
      · rw [couplingExponent_add, hsum, Finset.sum_eq_single k
          (fun j hj hjk ↦ hm2 j hj k hk (Ne.symm hjk)) (fun h ↦ absurd hk h), hm1 k hk,
          add_neg_cancel]

end Exponents

/-! ### The action on the couplings -/

section Action

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E} {o : κ} {u : Bool → E → κ → ℝ}
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ} {f : κ → ℕ} {Ji m₀ : ℝ}
  {s : V → Bool}

variable (b Λ) in
/-- The twist for the canonical fermions. -/
abbrev fockTwist (z : E → G) (ζ : V → ℂˣ) :
    ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n) :=
  twistL2 (FermionFock.basis n) Finset.card b Λ (fun _ : V ↦ FermionFock.matter D) z ζ

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
/-- A translation that commutes with a function of the states of a link preserves its value. -/
theorem eq_of_repr_leftHom_ne_zero {w : κ → ℝ} {z : G}
    (hw : Commute (diagonalEnd b fun k ↦ (w k : ℂ)) (leftHom D z)) {k l : κ}
    (h : b.repr (leftHom D z (b k)) l ≠ 0) : w l = w k := by
  have h1 := congrArg (fun A : Module.End ℂ (Space D) ↦ b.repr (A (b k)) l) hw.eq
  simp only [mul_apply_eq_comp, diagonalEnd_basis, map_smul, Finsupp.smul_apply,
    smul_eq_mul, repr_diagonalEnd] at h1
  exact_mod_cast mul_right_cancel₀ h h1

variable (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))

include hl

/-- The matrix elements of a twist. -/
theorem fockTwist_ne_zero {z : E → G} {ζ : V → ℂˣ} (hζ : ∀ v, ‖(ζ v : ℂ)‖ = 1)
    {x y : E ⊕ V → κ × Finset n} (h : fockTwist b Λ z ζ (ketL2 y) x ≠ 0) :
    (∀ c, (x c).2 = (y c).2) ∧ (∀ v, (x (.inr v)).1 = (y (.inr v)).1) ∧
      ∀ e, b.repr (leftHom D (z e) (b (y (.inl e)).1)) (x (.inl e)).1 ≠ 0 := by
  rw [fockTwist, twistL2, extendL2_ketL2_apply (isL2Bounded_twist hl hζ)] at h
  exact twist_ne_zero h

/-- **A twist is a symmetry of the energies.** -/
theorem isEnergySymmetry_fockTwist
    (hu : ∀ g e x, Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (leftHom D x))
    {z : E → G} {ζ : V → ℂˣ} (hζ : ∀ v, ‖(ζ v : ℂ)‖ = 1) :
    PatternGap.IsEnergySymmetry (freeEnergy (n := n) o u s m₀ Ji) freeSupport 1 1
      (fockTwist b Λ z ζ) where
  mem_unitary := twistL2_mem_unitary hl hζ
  support i := by ext c; exact (Finset.mem_map' (Function.Embedding.refl _)).symm
  energy i x y hxy := by
    obtain ⟨h1, h2, h3⟩ := fockTwist_ne_zero hl hζ hxy
    rcases i with ⟨e, g⟩ | v | c
    · exact eq_of_repr_leftHom_ne_zero (hu g e _) (h3 e)
    · change (if s v then _ else _) = if s v then _ else _
      rw [h1]
    · change (if idleValue o ∅ c x = 1 then 0 else Ji) = if idleValue o ∅ c y = 1 then 0 else Ji
      have h4 : idleValue o ∅ c x = idleValue o ∅ c y := by
        rcases c with e | v
        · exact congrArg (fun x ↦ @ite ℂ (x = ∅) (Classical.propDecidable _) 1 (-1)) (h1 _)
        · exact congrArg (fun x ↦ @ite ℂ (x = o) (Classical.propDecidable _) 1 (-1)) (h2 _)
      rw [h4]

/-- **A configuration without flux is invariant under a twist**, up to a phase. -/
theorem fockTwist_ketL2 (ho : ∃ c, b o = algebraMap ℂ (Space D) c) {z : E → G} {ζ : V → ℂˣ}
    (hζ : ∀ v, ‖(ζ v : ℂ)‖ = 1) {y : E ⊕ V → κ × Finset n} (hy : ∀ e, (y (.inl e)).1 = o) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ fockTwist b Λ z ζ (ketL2 y) = c • ketL2 y := by
  classical
  have h1 : ∀ x, x ≠ y → fockTwist b Λ z ζ (ketL2 y) x = 0 := fun x hx ↦ by
    by_contra h0
    obtain ⟨h1, h2, h3⟩ := fockTwist_ne_zero hl hζ h0
    refine hx (funext fun c ↦ Prod.ext ?_ (h1 c))
    rcases c with e | v
    · have h4 := h3 e
      obtain ⟨c, hc⟩ := ho
      have h5 : leftHom D (z e) (b o) = b o := by
        rw [hc]
        exact RepFunctions.ext fun x ↦ rfl
      rw [hy, h5, b.repr_self, Finsupp.single_apply] at h4
      rw [hy]
      exact ((ite_ne_right_iff.1 h4).1).symm
    · exact h2 v
  have h2 : fockTwist b Λ z ζ (ketL2 y) = fockTwist b Λ z ζ (ketL2 y) y • ketL2 y := by
    refine lp.ext (funext fun x ↦ ?_)
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ketL2_apply]
    by_cases hx : x = y
    · rw [hx, ite_eq_left rfl, mul_one]
    · rw [h1 x hx, ite_eq_right hx, mul_zero]
  refine ⟨_, ?_, h2⟩
  have h3 : ‖fockTwist b Λ z ζ (ketL2 y)‖ = 1 := by
    have hW := (Unitary.mem_iff.1 (twistL2_mem_unitary (bm := FermionFock.basis n)
      (N := Finset.card) (Λ := Λ) (matter := fun _ : V ↦ FermionFock.matter D) (z := z) hl hζ)).1
    have h4 : ⟪fockTwist b Λ z ζ (ketL2 y), fockTwist b Λ z ζ (ketL2 y)⟫_ℂ =
        ⟪(ketL2 y : ConfigL2 (E ⊕ V) (κ × Finset n)), ketL2 y⟫_ℂ := by
      rw [inner_star_left]
      exact congrArg _ (DFunLike.congr_fun hW (ketL2 y))
    rw [@norm_eq_sqrt_re_inner ℂ, h4, ← @norm_eq_sqrt_re_inner ℂ, norm_ketL2_eq_one]
  rw [h2, norm_smul, norm_ketL2_eq_one, mul_one] at h3
  exact h3

variable (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
  (hUl : IsUnitaryLink b f (linkU D) (linkUrev D)) (r : V ↪ ℕ)

include hU hUl

omit hl in
/-- The two parts of a coupling. -/
theorem quarkTerm_eq_parts (i : P ⊕ E) : quarkTerm b Λ plaq β t r i =
    (Sum.elim β t i : ℂ) • extendL2 (configBasisL2 (E ⊕ V) (κ × Finset n))
        (fermionTerm b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D)
          (fun _ ↦ FermionFock.parity) r plaq i) +
      star (Sum.elim β t i : ℂ) • extendL2 (configBasisL2 (E ⊕ V) (κ × Finset n))
        (fermionTermAdjoint b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D)
          (fun _ ↦ FermionFock.parity) r plaq i) := by
  obtain ⟨h1, h2, -⟩ := (MatterLattice.isFermionMatter_fock_lattice (V := V)
    hU).isL2Bounded_fermionTerm (Λ := Λ) (plaq := plaq) hUl r i
  rw [quarkTerm, fermionCoupling, hermitianTerm, extendL2_add (h1.smul _) (h2.smul _),
    extendL2_smul h1, extendL2_smul h2]

omit hU hUl in
theorem fockTwist_mul_star {z : E → G} {ζ : V → ℂˣ} (hζ : ∀ v, ‖(ζ v : ℂ)‖ = 1) :
    fockTwist (n := n) b Λ z ζ * star (fockTwist b Λ z ζ) = 1 :=
  (Unitary.mem_iff.1 (twistL2_mem_unitary (bm := FermionFock.basis n)
    (N := Finset.card) (Λ := Λ) (matter := fun _ : V ↦ FermionFock.matter D) (z := z) hl hζ)).2

omit hU hUl in
/-- The conjugate of an operator that a twist changes by a phase. -/
theorem fockTwist_conj_extendL2 {z : E → G} {ζ : V → ℂˣ} (hζ : ∀ v, ‖(ζ v : ℂ)‖ = 1) {ω : ℂˣ}
    {F : Module.End ℂ ((E ⊕ V → κ × Finset n) →₀ ℂ)}
    (hF : IsL2Bounded (configBasisL2 (E ⊕ V) (κ × Finset n)) F (Fintype.card n))
    (hp : IsPhased (twist (FermionFock.basis n) Finset.card b Λ
      (fun _ : V ↦ FermionFock.matter D) z ζ).val (ω : ℂ) F) :
    fockTwist b Λ z ζ * extendL2 (configBasisL2 (E ⊕ V) (κ × Finset n)) F *
      star (fockTwist b Λ z ζ) =
        (ω : ℂ) • extendL2 (configBasisL2 (E ⊕ V) (κ × Finset n)) F := by
  have hW := isL2Bounded_twist (bm := FermionFock.basis n) (N := Finset.card) (Λ := Λ)
    (matter := fun _ : V ↦ FermionFock.matter D) (z := z) hl hζ
  have h5 : fockTwist b Λ z ζ * extendL2 (configBasisL2 (E ⊕ V) (κ × Finset n)) F =
      (ω : ℂ) • (extendL2 (configBasisL2 (E ⊕ V) (κ × Finset n)) F * fockTwist b Λ z ζ) := by
    rw [fockTwist, twistL2, ← extendL2_mul zero_le_one hW hF, hp,
      extendL2_smul (hF.mul (Nat.cast_nonneg _) hW), extendL2_mul (Nat.cast_nonneg _) hF hW]
  rw [h5, smul_mul_assoc, mul_assoc, fockTwist_mul_star hl hζ, mul_one]

variable (Λ plaq β t) in
/-- **A twist changes the two parts of a coupling by a phase and its inverse.** -/
theorem exists_fockTwist_conj_quarkTerm (i : P ⊕ E) :
    ∃ F F' : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n),
      quarkTerm b Λ plaq β t r i = F + F' ∧
      ∀ (z : E → G) (ζ : V → ℂˣ) (χ : E → ℂˣ),
        (∀ e, D (z e)⁻¹ = (χ e : ℂ) • (1 : Matrix n n ℂ)) → (∀ v, ‖(ζ v : ℂ)‖ = 1) →
          fockTwist b Λ z ζ * quarkTerm b Λ plaq β t r i * star (fockTwist b Λ z ζ) =
            ((twistPhase Λ plaq ζ χ i : ℂˣ) : ℂ) • F +
              (((twistPhase Λ plaq ζ χ i)⁻¹ : ℂˣ) : ℂ) • F' := by
  have h := MatterLattice.isFermionMatter_fock_lattice (V := V) hU
  obtain ⟨h1, h2, -⟩ := h.isL2Bounded_fermionTerm (Λ := Λ) (plaq := plaq) hUl r i
  refine ⟨_, _, quarkTerm_eq_parts hU hUl r i, fun z ζ χ hz hζ ↦ ?_⟩
  obtain ⟨h3, h4⟩ := h.isPhased_twist (b := b) (plaq := plaq) (ζ := ζ) isNumberedMatter_fock r hz i
  rw [quarkTerm_eq_parts hU hUl r i, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    fockTwist_conj_extendL2 hl hζ h1 h3, mul_smul_comm, smul_mul_assoc,
    fockTwist_conj_extendL2 hl hζ h2 h4, smul_comm, smul_comm (star _)]

/-- **A twist changes the coefficient of a coupling by a phase.** -/
theorem fockTwist_conj_quarkTerm {β' : P → ℂ} {t' : E → ℂ} {z : E → G} {ζ : V → ℂˣ} {χ : E → ℂˣ}
    (hz : ∀ e, D (z e)⁻¹ = (χ e : ℂ) • (1 : Matrix n n ℂ)) (hζ : ∀ v, ‖(ζ v : ℂ)‖ = 1) {i : P ⊕ E}
    (hphase : ‖((twistPhase Λ plaq ζ χ i : ℂˣ) : ℂ)‖ = 1)
    (h' : (Sum.elim β' t' i : ℂ) = ((twistPhase Λ plaq ζ χ i : ℂˣ) : ℂ) * Sum.elim β t i) :
    fockTwist b Λ z ζ * quarkTerm b Λ plaq β t r i * star (fockTwist b Λ z ζ) =
      quarkTerm b Λ plaq β' t' r i := by
  have h := MatterLattice.isFermionMatter_fock_lattice (V := V) hU
  obtain ⟨h1, h2, -⟩ := h.isL2Bounded_fermionTerm (Λ := Λ) (plaq := plaq) hUl r i
  have hW := fockTwist_mul_star (Λ := Λ) (z := z) hl hζ
  obtain ⟨h3, h4⟩ := h.isPhased_twist (b := b) (plaq := plaq) (ζ := ζ) isNumberedMatter_fock r hz i
  have key := fun {ω : ℂˣ} {F : Module.End ℂ ((E ⊕ V → κ × Finset n) →₀ ℂ)}
    (hF : IsL2Bounded (configBasisL2 (E ⊕ V) (κ × Finset n)) F (Fintype.card n)) ↦
      fockTwist_conj_extendL2 (Λ := Λ) (z := z) hl hζ (ω := ω) hF
  rw [quarkTerm_eq_parts hU hUl r i, quarkTerm_eq_parts hU hUl r i, mul_add, add_mul,
    mul_smul_comm, smul_mul_assoc, key h1 h3, mul_smul_comm, smul_mul_assoc, key h2 h4, smul_smul,
    smul_smul, h', star_mul']
  refine congrArg₂ (· + ·) (congrArg (· • _) (mul_comm _ _)) (congrArg (· • _) ?_)
  rw [Units.val_inv_eq_inv_val, Complex.star_def, ← Complex.inv_eq_conj hphase,
    mul_comm]

/-- The expectation in a configuration without flux is invariant under a twist. -/
theorem expectation_conjFamily (ho : ∃ c, b o = algebraMap ℂ (Space D) c) {z : E → G}
    {ζ : V → ℂˣ} (hζ : ∀ v, ‖(ζ v : ℂ)‖ = 1) {y : E ⊕ V → κ × Finset n}
    (hy : ∀ e, (y (.inl e)).1 = o) (T : OpFamily (E ⊕ V) (κ × Finset n)) :
    expectation y (conjFamily 1 (fockTwist b Λ z ζ) T) = expectation y T := by
  have hi : ∀ v, ‖((ζ⁻¹ v : ℂˣ) : ℂ)‖ = 1 := fun v ↦ by
    rw [Pi.inv_apply, Units.val_inv_eq_inv_val, norm_inv, hζ, inv_one]
  obtain ⟨c, hc, h1⟩ := fockTwist_ketL2 (Λ := Λ) (z := z⁻¹) hl ho hi hy
  have h0 : star (fockTwist b Λ z ζ) = fockTwist b Λ z⁻¹ ζ⁻¹ := star_twistL2 hl hζ
  rw [← h0] at h1
  refine Finset.sum_congr rfl fun X _ ↦ congrArg Complex.re ?_
  have h2 : X.map (Equiv.toEmbedding (Equiv.symm 1)) = X := by ext; simp
  change (fockTwist b Λ z ζ * T (X.map (Equiv.toEmbedding (Equiv.symm 1))) *
    star (fockTwist b Λ z ζ)) (ketL2 y) y = T X (ketL2 y) y
  rw [h2, ← inner_ketL2 y, ← inner_ketL2 y]
  change ⟪ketL2 y, fockTwist b Λ z ζ (T X (star (fockTwist b Λ z ζ) (ketL2 y)))⟫_ℂ = _
  have h3 : ⟪ketL2 y, fockTwist b Λ z ζ (T X (star (fockTwist b Λ z ζ) (ketL2 y)))⟫_ℂ =
      ⟪star (fockTwist b Λ z ζ) (ketL2 y), T X (star (fockTwist b Λ z ζ) (ketL2 y))⟫_ℂ := by
    rw [inner_star_left, star_star]
  rw [h3, h1, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul', hc]
  simp

/-- **The selection rule of the centre.** The group has a central element that the representation
maps to a phase `ω ≠ 1` with `ω ^ N₀ = 1`. Then a coupling `i ∉ S` averages to zero over
translations of the links that leave the couplings in `S` invariant, if `S` has at most two
elements, or three and `i` is a plaquette or all couplings are hopping terms. -/
theorem isAveraged_coupling (hp : HasSimplePlaquettes plaq)
    (hu : ∀ g e x, Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (leftHom D x))
    (ho : ∃ c, b o = algebraMap ℂ (Space D) c) {z₀ : G} {ω : ℂˣ}
    (hz₀ : D z₀ = (ω : ℂ) • (1 : Matrix n n ℂ)) {N₀ : ℕ} (hN₀ : N₀ ≠ 0) (hω : ω ^ N₀ = 1)
    (hω1 : ω ≠ 1) {y : E ⊕ V → κ × Finset n} (hy : ∀ e, (y (.inl e)).1 = o) {i : P ⊕ E}
    {S : Finset (P ⊕ E)} (hi : i ∉ S)
    (hS : S.card ≤ 2 ∨ S.card ≤ 3 ∧ ((∃ p, i = .inl p) ∨ ∀ j ∈ S, ∃ e, j = .inr e)) :
    IsAveraged (freeEnergy (n := n) o u s m₀ Ji) freeSupport (expectation y)
      (couplingFamily b Λ plaq β t r) i S := by
  classical
  obtain ⟨m, hm, hmS⟩ := exists_exponent hp hi hS
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN₀
  -- the translations
  let z : ℕ → E → G := fun j e ↦ (z₀ ^ (j * m e))⁻¹
  let χ : ℕ → E → ℂˣ := fun j e ↦ (ω ^ j) ^ m e
  have hzω : ∀ k : ℤ, D (z₀ ^ k) = ((ω ^ k : ℂˣ) : ℂ) • (1 : Matrix n n ℂ) := by
    have h1 : ∀ k : ℕ, D (z₀ ^ k) = ((ω ^ k : ℂˣ) : ℂ) • (1 : Matrix n n ℂ) := fun k ↦ by
      induction k with
      | zero => rw [pow_zero, map_one, pow_zero, Units.val_one, one_smul]
      | succ k ih =>
        rw [pow_succ, map_mul, ih, hz₀, smul_mul_smul_comm, one_mul, pow_succ, Units.val_mul]
    intro k
    rcases k with k | k
    · rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast]; exact h1 k
    · have h2 : D (z₀ ^ (k + 1))⁻¹ * D (z₀ ^ (k + 1)) = 1 := by
        rw [← map_mul, inv_mul_cancel, map_one]
      rw [h1, mul_smul_comm, mul_one] at h2
      rw [zpow_negSucc, zpow_negSucc, Units.val_inv_eq_inv_val, ← h2, smul_smul,
        inv_mul_cancel₀ (Units.ne_zero _), one_smul]
  have hz : ∀ j e, D (z j e)⁻¹ = (χ j e : ℂ) • (1 : Matrix n n ℂ) := fun j e ↦ by
    change D ((z₀ ^ (j * m e))⁻¹)⁻¹ = (((ω ^ j) ^ m e : ℂˣ) : ℂ) • (1 : Matrix n n ℂ)
    rw [inv_inv, hzω, zpow_mul, zpow_natCast]
  have h1ζ : ∀ v : V, ‖(((1 : V → ℂˣ) v : ℂˣ) : ℂ)‖ = 1 := fun v ↦ by simp
  have hphase : ∀ j k, twistPhase Λ plaq 1 (χ j) k = (ω ^ j) ^ couplingExponent plaq k m :=
    fun j k ↦ by
      rcases k with p | e
      · exact (plaq p).2.holonomy_zpow (ω ^ j) m
      · change (1 : V → ℂˣ) _ * ((1 : V → ℂˣ) _)⁻¹ * _ = _
        rw [Pi.one_apply, Pi.one_apply, inv_one, one_mul, one_mul]
        rfl
  have hmap : ∀ X : Finset (E ⊕ V), X.map (Equiv.toEmbedding (Equiv.symm 1)) = X := fun X ↦ by
    ext; simp
  refine ⟨N, fun j ↦ fockTwist b Λ (z j) 1, fun j ↦ isEnergySymmetry_fockTwist hl hu h1ζ,
    fun j T ↦ expectation_conjFamily hl hU hUl ho h1ζ hy T, fun j k hk ↦ funext fun X ↦ ?_,
    funext fun X ↦ ?_⟩
  · obtain ⟨F, F', h2, h3⟩ := exists_fockTwist_conj_quarkTerm Λ plaq β t hl hU hUl r k
    change fockTwist b Λ (z j) 1 * couplingFamily b Λ plaq β t r k
      (X.map (Equiv.toEmbedding (Equiv.symm 1))) * star (fockTwist b Λ (z j) 1) = _
    rw [hmap, couplingFamily]
    split_ifs
    · rw [h3 _ _ _ (hz j) h1ζ, hphase, hmS k hk, zpow_zero, inv_one, Units.val_one, one_smul,
        one_smul, h2]
    · rw [mul_zero, zero_mul]
  · obtain ⟨F, F', h2, h3⟩ := exists_fockTwist_conj_quarkTerm Λ plaq β t hl hU hUl r i
    rw [Finset.sum_apply]
    change ∑ j : Fin (N + 1), fockTwist b Λ (z j) 1 * couplingFamily b Λ plaq β t r i
      (X.map (Equiv.toEmbedding (Equiv.symm 1))) * star (fockTwist b Λ (z j) 1) = 0
    simp only [hmap, couplingFamily]
    split_ifs
    · have h4 : ∀ w : ℂˣ, w ^ (N + 1) = 1 → w ≠ 1 →
        ∑ j : Fin (N + 1), ((w ^ (j : ℕ) : ℂˣ) : ℂ) = 0 :=
        fun w hw hw1 ↦ by
          rw [Fin.sum_univ_eq_sum_range fun j ↦ ((w ^ j : ℂˣ) : ℂ)]
          simp only [Units.val_pow_eq_pow_val]
          have h5 : (w : ℂ) ≠ 1 := fun h ↦ hw1 (Units.ext h)
          rw [geom_sum_eq h5, ← Units.val_pow_eq_pow_val, hw, Units.val_one, sub_self, zero_div]
      have h5 : (ω⁻¹) ^ (N + 1) = 1 := by rw [inv_pow, hω, inv_one]
      have h6 : ω⁻¹ ≠ 1 := inv_ne_one.2 hω1
      simp only [h3 _ _ _ (hz _) h1ζ, hphase, Finset.sum_add_distrib, ← Finset.sum_smul]
      rcases hm with hm | hm
      · simp only [hm, zpow_one, ← inv_pow]
        rw [h4 ω hω hω1, h4 _ h5 h6, zero_smul, zero_smul, add_zero]
      · simp only [hm, zpow_neg_one, inv_inv]
        simp only [← inv_pow]
        rw [h4 ω hω hω1, h4 _ h5 h6, zero_smul, zero_smul, add_zero]
    · simp

end Action

end MatterSites

end YangMills

end LGT

end
