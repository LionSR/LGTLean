/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.ForestTrail
import LGTLean.Models.YangMills.ExteriorFlux.StringBand

/-!
# The multiplicity of the low electric levels of two charges is a number of paths

*Setting.* On a finite lattice with `SU(N)` link variables there are two static charges, in the
`a`-th exterior power of the defining representation at the vertex `x` and its conjugate at `y`
(`staticPair`), for a residue `a ∈ ℤ/N`. The electric energy is `∑_e w_e E_e²`, where `E²` has the
value `fluxCost a = (N + 1) a (N - a) / (2 N)` on the exterior power. For a path `p` from `x` to `y`
that visits no link twice, `exteriorString a p` is the state of the two charges joined by the Wilson
line along `p` in this representation (`String.lean`).

Let `a ≠ 0`, `x ≠ y` and `w_e ≥ δ > 0`, and let `I` be a set of energies below
`E_min + linkPrice N · δ`, where `E_min` is the least electric energy for the central charges
(`centralMinimum`). Then a path without repeated links whose string has an energy in `I` has no
cycle among its links, and it is determined by its set of links. Hence the gauge-invariant states of
the two charges with an energy in `I` (`pairBand`) have as dimension the number of these paths. In
particular the multiplicity of the least energy is the number of paths of minimal weight, and of
shortest paths for unit weights. This concerns the electric strings of arXiv:1503.02312v2,
lines 1127–1157.

## Main results

* `LGT.YangMills.bijective_lowPathSupport`: paths and their sets of links.
* `LGT.YangMills.finrank_pairBand_eq_card_paths`: the dimension of the low levels.
* `LGT.YangMills.finrank_exteriorPair_ground_eq_card_paths`: the multiplicity of the least energy.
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

/-- For energies below `centralMinimum + linkPrice N · δ` the set of links of a path without
repeated links whose string has an energy in `I` contains no cycle. -/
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

/-- For energies below `centralMinimum + linkPrice N · δ` a path without repeated links is
determined by its set of links: the map from these paths to the sets in `stringSupports` is a
bijection. -/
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

/-- Let `a ≠ 0`, `x ≠ y`, `w_e ≥ δ > 0`, and let all energies in `I` be below
`centralMinimum + linkPrice N · δ`. Then the dimension of the space of the gauge-invariant electric
states with energies in `I` is the number of the paths `p` from `x` to `y` without repeated links
with `(∑_{e ∈ p} w_e) · fluxCost a ∈ I`. -/
theorem finrank_pairBand_eq_card_paths (ha : a ≠ 0) (hT : IsColourBasis T) (hxy : x ≠ y)
    {δ : ℝ} (hδ : 0 < δ) (hw : ∀ e, δ ≤ w e)
    (hI : ∀ t ∈ I, t < centralMinimum Λ w (Lattice.pairCharge x y (-a)) + linkPrice N * δ) :
    Module.finrank ℂ (pairBand Λ a x y T w I) = Nat.card
      {p : Λ.Path x y // p.links.card = p.length ∧ (∑ e ∈ p.links, w e) * fluxCost a ∈ I} := by
  rw [finrank_pairBand ha hT hxy hδ hw hI]
  exact (Nat.card_congr (Equiv.ofBijective _ (bijective_lowPathSupport ha hδ hw hI))).symm

/-- **The multiplicity of the least electric energy** of two charges `a ≠ 0` at `x ≠ y`, for
positive link weights, is the number of paths of minimal weight from `x` to `y`. -/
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
