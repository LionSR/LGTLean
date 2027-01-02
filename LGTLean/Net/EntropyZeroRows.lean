/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.EntanglementEntropy

/-!
# Zero rows and columns do not change the entanglement entropy

If the coefficients `M x y` of a vector on two index sets vanish unless `x` and `y` lie in the
ranges of two injective maps `i` and `j`, the entanglement entropy of `M` is that of `M ∘ (i, j)`
(`LGT.SiteEntropy.entanglementEntropy_comp`). In words: states that do not occur may be left out.
-/

open Matrix
open scoped ENNReal

noncomputable section

namespace LGT

namespace SiteEntropy

variable {m m' n n' : Type*} [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m'] [Fintype n]
  [Fintype n']

/-- If all rows of `M` outside of the range of the injective map `f` are zero, leaving them out does
not change the weighted entropy. -/
theorem weightedEntropy_submatrix_left_eq (M : Matrix m n ℂ) {f : m' → m}
    (hf : Function.Injective f) (h : ∀ a, a ∉ Set.range f → ∀ b, M a b = 0) :
    weightedEntropy (M.submatrix f id) = weightedEntropy M := by
  classical
  have h1 : (M.submatrix f id)ᴴ * ((M.submatrix f id)ᴴ)ᴴ = Mᴴ * (Mᴴ)ᴴ := by
    ext b b'
    rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ
      (Finset.univ.image f)) fun a _ ha ↦ by
        rw [conjTranspose_conjTranspose, h a (fun ⟨c, hc⟩ ↦
          ha (Finset.mem_image.2 ⟨c, Finset.mem_univ c, hc⟩)) b', mul_zero],
      Finset.sum_image hf.injOn]
    rfl
  rw [← weightedEntropy_conjTranspose, ← weightedEntropy_conjTranspose M]
  unfold weightedEntropy
  rw [vonNeumannEntropy_congr h1, h1]

/-- If all rows of `M` outside of the range of `f` and all columns outside of the range of `g` are
zero, for injective maps `f` and `g`, leaving them out does not change the weighted entropy. -/
theorem weightedEntropy_submatrix_eq (M : Matrix m n ℂ) {f : m' → m} {g : n' → n}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (h : ∀ a, a ∉ Set.range f → ∀ b, M a b = 0) (h' : ∀ b, b ∉ Set.range g → ∀ a, M a b = 0) :
    weightedEntropy (M.submatrix f g) = weightedEntropy M := by
  classical
  have h1 : M.submatrix f g = (M.submatrix id g).submatrix f id := rfl
  have h2 : (M.submatrix id g)ᴴ = Mᴴ.submatrix g id := rfl
  rw [h1, weightedEntropy_submatrix_left_eq (M.submatrix id g) hf fun a ha b ↦ h a ha _,
    ← weightedEntropy_conjTranspose (M.submatrix id g), h2,
    weightedEntropy_submatrix_left_eq Mᴴ hg fun b hb a ↦ by rw [conjTranspose_apply, h' b hb a,
      star_zero], weightedEntropy_conjTranspose]

/-- **States that do not occur do not change the entanglement entropy.** Let `i` and `j` be
injective and `M x y = 0` unless `x` is in the range of `i` and `y` in the range of `j`. Then the
coefficients `M (i x) (j y)` have the same entanglement entropy as `M`. -/
theorem entanglementEntropy_comp {X Y X' Y' : Type*} (M : X → Y → ℂ) {i : X' → X} {j : Y' → Y}
    (hi : Function.Injective i) (hj : Function.Injective j)
    (h : ∀ x, x ∉ Set.range i → ∀ y, M x y = 0) (h' : ∀ y, y ∉ Set.range j → ∀ x, M x y = 0) :
    entanglementEntropy (fun x y ↦ M (i x) (j y)) = entanglementEntropy M := by
  classical
  refine le_antisymm (entanglementEntropy_le fun k l f g ↦ ?_)
    (entanglementEntropy_le fun k l f g ↦ ?_)
  · exact ofReal_weightedEntropy_le M (hi.comp f.injective) (hj.comp g.injective)
  · let r : {a // f a ∈ Set.range i} → X' := fun a ↦ a.property.choose
    let c : {b // g b ∈ Set.range j} → Y' := fun b ↦ b.property.choose
    have hr (a) : i (r a) = f a := a.property.choose_spec
    have hc (b) : j (c b) = g b := b.property.choose_spec
    have hrinj : Function.Injective r := fun a a' haa ↦ Subtype.ext (f.injective (by
      rw [← hr, ← hr, haa]))
    have hcinj : Function.Injective c := fun b b' hbb ↦ Subtype.ext (g.injective (by
      rw [← hc, ← hc, hbb]))
    have h1 := weightedEntropy_submatrix_eq (Matrix.of fun a b ↦ M (f a) (g b))
      (f := (Subtype.val : {a // f a ∈ Set.range i} → Fin k))
      (g := (Subtype.val : {b // g b ∈ Set.range j} → Fin l)) Subtype.val_injective
      Subtype.val_injective
      (fun a ha b ↦ h _ (fun h2 ↦ ha ⟨⟨a, h2⟩, rfl⟩) _)
      (fun b hb a ↦ h' _ (fun h2 ↦ hb ⟨⟨b, h2⟩, rfl⟩) _)
    have h2 := ofReal_weightedEntropy_le (fun x y ↦ M (i x) (j y)) hrinj hcinj
    simp only [hr, hc] at h2
    rw [← h1]
    exact h2

end SiteEntropy

end LGT

end
