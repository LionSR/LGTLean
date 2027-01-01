/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductTerms.RestrictEntropy
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The entanglement entropy of a vector on two infinite sets

Let `M x y`, `x ∈ X`, `y ∈ Y`, be the coefficients of a vector of `ℓ²(X × Y)`, for example the state
of two infinite-dimensional systems. For finitely many rows and columns let `N` be the finite matrix
of these coefficients and `G(N) = S(N Nᴴ) - η(tr N Nᴴ)`, `η t = -t log t`. This is `p` times the
entropy of the normalized restriction, `p` its weight (`LGT.SiteEntropy.weightedEntropy`). The
number `G(N)` does not decrease when rows and columns are added.

**The entropy of `M` is the supremum of `G(N)` over all finite sets of rows and columns**
(`LGT.SiteEntropy.entanglementEntropy`), a number in `[0, ∞]`. No operator on an
infinite-dimensional space is needed. The supremum is the limit along every family of finite
sections that contains every row and every column at last
(`LGT.SiteEntropy.tendsto_ofReal_weightedEntropy`), so it does not depend on a choice of the
sections.

That this is `-tr ρ log ρ` for the reduced density operator `ρ`, for a vector with a given Schmidt
decomposition, is proved in `LGTLean/Net/SchmidtEntropy.lean`.

The statements mention no gauge theory and belong in QICLean.

## Main definitions

* `LGT.SiteEntropy.entanglementEntropy` — the entropy, with values in `[0, ∞]`.

## Main results

* `LGT.SiteEntropy.weightedEntropy_submatrix_of_bijective` — the names of the rows and columns do
  not matter.
* `LGT.SiteEntropy.tendsto_ofReal_weightedEntropy` — **every exhausting family of finite sections
  gives the entropy**.
-/

open Matrix Filter
open scoped ENNReal Topology

noncomputable section

namespace LGT

namespace SiteEntropy

variable {X Y : Type*} {m n m' n' : Type*} [Fintype m] [DecidableEq m] [Fintype n] [Fintype m']
  [DecidableEq m'] [Fintype n']

/-- The weighted entropy does not depend on the names of the rows and columns. -/
theorem weightedEntropy_submatrix_of_bijective (M : Matrix m n ℂ) {f : m' → m} {g : n' → n}
    (hf : Function.Bijective f) (hg : Function.Bijective g) :
    weightedEntropy (M.submatrix f g) = weightedEntropy M := by
  classical
  refine (entropy_submatrix_le M hf.1 hg.1).antisymm ?_
  have h := entropy_submatrix_le (M.submatrix f g) (Equiv.ofBijective f hf).symm.injective
    (Equiv.ofBijective g hg).symm.injective
  rwa [Matrix.submatrix_submatrix, show f ∘ (Equiv.ofBijective f hf).symm = id from
    funext (Equiv.ofBijective f hf).apply_symm_apply, show g ∘ (Equiv.ofBijective g hg).symm = id
    from funext (Equiv.ofBijective g hg).apply_symm_apply, Matrix.submatrix_id_id] at h

/-- **The entanglement entropy** of a vector with coefficients `M x y`: the supremum of the weighted
entropies of its finite sections. -/
def entanglementEntropy (M : X → Y → ℂ) : ℝ≥0∞ :=
  ⨆ (k : ℕ) (l : ℕ) (f : Fin k ↪ X) (g : Fin l ↪ Y),
    ENNReal.ofReal (weightedEntropy (Matrix.of fun i j ↦ M (f i) (g j)))

/-- Every finite section, with rows and columns named by finite types, is below the entropy. -/
theorem ofReal_weightedEntropy_le (M : X → Y → ℂ) {f : m → X} {g : n → Y}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ENNReal.ofReal (weightedEntropy (Matrix.of fun i j ↦ M (f i) (g j))) ≤
      entanglementEntropy M := by
  classical
  set e := Fintype.equivFin m
  set e' := Fintype.equivFin n
  have h := weightedEntropy_submatrix_of_bijective (Matrix.of fun i j ↦ M (f i) (g j))
    e.symm.bijective e'.symm.bijective
  rw [← h]
  exact le_iSup₂_of_le _ _ (le_iSup₂_of_le ⟨f ∘ e.symm, hf.comp e.symm.injective⟩
    ⟨g ∘ e'.symm, hg.comp e'.symm.injective⟩ le_rfl)

/-- A bound for all finite sections is a bound for the entropy. -/
theorem entanglementEntropy_le {M : X → Y → ℂ} {c : ℝ≥0∞}
    (h : ∀ (k l : ℕ) (f : Fin k ↪ X) (g : Fin l ↪ Y),
      ENNReal.ofReal (weightedEntropy (Matrix.of fun i j ↦ M (f i) (g j))) ≤ c) :
    entanglementEntropy M ≤ c :=
  iSup₂_le fun k l ↦ iSup₂_le fun f g ↦ h k l f g

/-- **Every exhausting family of finite sections gives the entropy.** Let the rows `f_i` and the
columns `g_i` be finite sets without repetition, such that every element of `X` and of `Y` is among
them, eventually. Then the weighted entropies of the sections converge to the entropy. -/
theorem tendsto_ofReal_weightedEntropy (M : X → Y → ℂ) {σ : Type*} {F : Filter σ} {a b : σ → Type*}
    [∀ i, Fintype (a i)] [∀ i, DecidableEq (a i)] [∀ i, Fintype (b i)] {f : ∀ i, a i → X}
    {g : ∀ i, b i → Y} (hf : ∀ i, Function.Injective (f i)) (hg : ∀ i, Function.Injective (g i))
    (hf' : ∀ x, ∀ᶠ i in F, x ∈ Set.range (f i)) (hg' : ∀ y, ∀ᶠ i in F, y ∈ Set.range (g i)) :
    Tendsto (fun i ↦ ENNReal.ofReal (weightedEntropy (Matrix.of fun r s ↦ M (f i r) (g i s)))) F
      (𝓝 (entanglementEntropy M)) := by
  classical
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦
    Eventually.of_forall fun i ↦ (ofReal_weightedEntropy_le M (hf i) (hg i)).trans_lt hc⟩
  simp only [entanglementEntropy, lt_iSup_iff] at hc
  obtain ⟨k, l', f₀, g₀, hc⟩ := hc
  filter_upwards [eventually_all.2 fun j ↦ hf' (f₀ j), eventually_all.2 fun j ↦ hg' (g₀ j)]
    with i h1 h2
  choose u hu using h1
  choose v hv using h2
  have hu' : Function.Injective u := fun j j' h ↦ f₀.injective (by rw [← hu, ← hu, h])
  have hv' : Function.Injective v := fun j j' h ↦ g₀.injective (by rw [← hv, ← hv, h])
  refine hc.trans_le (ENNReal.ofReal_le_ofReal ?_)
  have h3 : (Matrix.of fun r s ↦ M (f₀ r) (g₀ s)) =
      (Matrix.of fun r s ↦ M (f i r) (g i s)).submatrix u v := by
    ext r s
    simp [hu, hv]
  rw [h3]
  exact entropy_submatrix_le _ hu' hv'

end SiteEntropy

end LGT

end
