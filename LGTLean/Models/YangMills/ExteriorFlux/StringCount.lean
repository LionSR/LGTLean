/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.ForestTrail
import LGTLean.Models.YangMills.ExteriorFlux.StringBand

/-!
# Multiplicities as path counts

The path itself can serve as an index, since its set of links is
acyclic throughout the specified window. In particular, at unit
weights the ground multiplicity is the number of shortest paths.
This concerns the electric strings of arXiv:1503.02312v2,
lines 1127–1157.
-/

open Matrix LGT.QubitEmbedding LGT.RepFunctions
open scoped TensorProduct

noncomputable section

namespace LGT.YangMills

variable {N : ℕ} [NeZero N] {V E : Type*} [LinearOrder V] [DecidableEq E]
  {Λ : Lattice V E} {x y : V} {a : ZMod N}
  {α : Type*} [Fintype α] [DecidableEq α] {T : α → lieAlgebra (specialUnitaryHom (Fin N))}

local notation "D₀" => specialUnitaryHom (Fin N)
local notation "G₀" => specialUnitaryGroup (Fin N) ℂ

variable [Fintype E]

variable {w : E → ℝ} {I : Set ℝ}

/-- A trail in the low window has acyclic support. -/
theorem isForest_of_stringSupports (ha : a ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) (hw : ∀ e, δ ≤ w e)
    (hI : ∀ t ∈ I, t < centralMinimum Λ w (Lattice.pairCharge x y (-a)) + linkPrice N * δ)
    {s : Finset E} (hs : s ∈ stringSupports Λ a x y w I) :
    (Λ.sublattice s id).IsForest := by
  have hN := two_le_of_residue_ne_zero ha
  obtain ⟨⟨p, hp, rfl⟩, ht⟩ := hs
  have hm : IsFluxMinimum fluxCost (@id (ZMod N)) id :=
    ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ h ↦ (h rfl).elim⟩
  have he := hI _ ht
  rw [← fluxCost_neg a, ← sum_fluxCost_path w _ p hp] at he
  have hf := (hm.forest_of_weighted_lt hN hδ hw
    (J := fun e ↦ p.flow e • (-a)) (p.divergence_smul_eq_pairCharge (-a)) he).2
  rw [support_fluxCost, support_path (neg_ne_zero.mpr ha) p hp] at hf
  exact hf

/-- In a low window the paths without repeated links are in bijection
with the sets of links of the strings. -/
theorem bijective_lowPathSupport [Finite V] (ha : a ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) (hw : ∀ e, δ ≤ w e)
    (hI : ∀ t ∈ I, t < centralMinimum Λ w (Lattice.pairCharge x y (-a)) + linkPrice N * δ) :
    Function.Bijective (fun p :
        {p : Λ.Path x y // p.links.card = p.length ∧ (∑ e ∈ p.links, w e) * fluxCost a ∈ I} ↦
      (⟨p.val.links, ⟨p.val, p.property.1, rfl⟩, p.property.2⟩ :
        stringSupports Λ a x y w I)) := by
  constructor
  · intro p q h
    have he : p.val.links = q.val.links := congrArg Subtype.val h
    have hf := isForest_of_stringSupports ha hδ hw hI
      (s := p.val.links) ⟨⟨p.val, p.property.1, rfl⟩, p.property.2⟩
    exact Subtype.ext (Lattice.Path.eq_of_isForest hf p.property.1 q.property.1
      (Finset.Subset.refl _) (by rw [he]))
  rintro ⟨s, ⟨p, hp, rfl⟩, ht⟩
  exact ⟨⟨p, hp, ht⟩, rfl⟩

variable [Fintype V]

theorem finrank_pairBand_eq_card_paths (ha : a ≠ 0) (hT : IsColourBasis T) (hxy : x ≠ y)
    {δ : ℝ} (hδ : 0 < δ) (hw : ∀ e, δ ≤ w e)
    (hI : ∀ t ∈ I, t < centralMinimum Λ w (Lattice.pairCharge x y (-a)) + linkPrice N * δ) :
    Module.finrank ℂ (pairBand Λ a x y T w I) = Nat.card
      {p : Λ.Path x y // p.links.card = p.length ∧ (∑ e ∈ p.links, w e) * fluxCost a ∈ I} := by
  rw [finrank_pairBand ha hT hxy hδ hw hI]
  exact (Nat.card_congr (Equiv.ofBijective _ (bijective_lowPathSupport ha hδ hw hI))).symm

/-- The ground multiplicity counts minimum-weight paths, with no
further quotient of the set of paths. -/
theorem finrank_exteriorPair_ground_eq_card_paths (ha : a ≠ 0) (hT : IsColourBasis T)
    (hxy : x ≠ y) (hw : ∀ e, 0 < w e) {p : Λ.Path x y} (hp : p.IsMinWeight w) :
    Module.finrank ℂ ↥((system Λ (staticPair D₀ (exteriorHom N a.val) x y)).physical ⊓
      Module.End.eigenspace ((system Λ (staticPair D₀ (exteriorHom N a.val) x y)).electric
        (fun e ↦ (w e : ℂ) • casimir T)) (((∑ e ∈ p.links, w e) * fluxCost a : ℝ) : ℂ)) =
    Nat.card {r : Λ.Path x y // r.IsMinWeight w} := by
  rw [finrank_exteriorPair_ground ha hT hxy hw hp]
  symm
  let f := fun r : {r : Λ.Path x y // r.IsMinWeight w} ↦
    (⟨r.val.links, r.val, r.property, rfl⟩ :
      {s : Finset E | ∃ r : Λ.Path x y, r.IsMinWeight w ∧ r.links = s})
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro r t h
    have he : r.val.links = t.val.links := congrArg Subtype.val h
    have hf := isForest_of_centralMinimum (Λ := Λ) hw (l := fun e ↦ r.val.flow e • a)
      (by rw [r.val.divergence_smul_eq_pairCharge, sum_fluxCost_path w a r.val r.property.1,
        centralMinimum_weighted_pair ha hw r.property])
    rw [support_path ha _ r.property.1] at hf
    exact Subtype.ext (Lattice.Path.eq_of_isForest hf r.property.1 t.property.1
      (Finset.Subset.refl _) (by rw [he]))
  rintro ⟨_, r, hr, rfl⟩
  exact ⟨⟨r, hr⟩, rfl⟩

end LGT.YangMills
