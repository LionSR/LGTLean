/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingGauge
import LGTLean.Net.IsingWiredFree

/-!
# One sharp deconfinement transition for the `ℤ₂` gauge theory

The pure `ℤ₂` gauge theory with the Gauss law and the electric energy `H = a Σ_e (1 - Θ_e)`,
`a > 0`, without the magnetic term, on the tori `(ℤ/L)^d`, `d ≥ 2`. Let `Z` be the partition
function on the gauge-invariant states and `Z_{xy}` that with static charges at `x ≠ y`. There is
`T_c`, a multiple of `a` by a positive number that depends on `d` only, such that
(`LGT.GroupElement.exists_sharp_transition`)

* for **every** `T < T_c`: `Z_{xy} ≤ C e^{-σ |x-y|} Z`, `σ > 0`, uniformly in `L`;
* for **every** `T > T_c` there is `c > 0` such that for every displacement `δ` and all
  `L ≥ L₀(δ)`: `Z_{xy} ≥ c Z`, `y = x + δ`. `4 ∣ L` is not needed.

*Proof.* `Z_{xy}/Z = ⟨σ_x σ_y⟩` in the Ising model with `tanh K = e^{-2a/T}`
(`LGTLean/Examples/IsingGauge.lean`), so this is the sharpness of its transition.

1. Let `φ` be `tanh K` times the sum of the correlations inside a set `S ∋ x` of a box from `x` to
   the links that leave `S`. If `φ < 1` for one set, the inequality of Simon and Lieb gives the
   exponential decay on every torus (`LGT.Ising.decays_of_exitSum_lt`).
2. If the correlations do not decay at `K₀`, then `φ ≥ 1` for all sets at every `K ≥ K₀`, and for
   `K > K₀` the mean of `σ_x` with the spins `+1` on the hyperplanes `v_i = 0` of the torus is at
   least `c₁ > 0`, for all `L` (`LGT.Ising.le_joined`).
3. At some coupling between two given ones the hyperplanes change the correlations of neighbours by
   `O(1/L)` in the mean over the torus, and so those at a fixed displacement
   (`LGT.Ising.exists_shiftExcess_le`). The torus is invariant under translations, so
   `⟨σ_x σ_{x+δ}⟩ ≥ c₁² - O(1/L)` there, and at larger couplings by the inequality of Griffiths
   (`LGT.Ising.exists_order_of_not_decays`).

## Source

H. Duminil-Copin, V. Tassion, arXiv:1502.03050v3: the criterion with `φ` and Theorem `thm:Ising`,
for the infinite volume with the spins `+1` at infinity; the theorem was first proved by Aizenman,
Barsky and Fernández, as stated there. The proofs here are not those of the source for the Ising
model: sets of links take the place of the backbone, and random clusters that of the random
currents. The bound `⟨σ₀⟩⁺ ≥ √((β² - β_c²)/β²)` of the source is not proved. That the transition of
the gauge theory is one of spins with a global symmetry is standard.

**Scope.** The bound above `T_c` is for every fixed displacement in the limit of large tori, not
uniform for `|x-y|` of the order of `L`; that is known here at high temperature only, for `4 ∣ L`
(`LGT.GroupElement.exists_transition_zmod`). Nothing is said at `T = T_c`, nor on the value of
`T_c`. There is no magnetic term.
-/

open Finset LGT.RandomCluster
open scoped TensorProduct

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Ising

/-! ### The same set of links in two graphs -/

section Transport

variable {V E V' E' : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E'] {src dst : E → V}
  {src' dst' : E' → V'} {S : Finset V} {f : V → V'} {h : E → E'}

/-- The links inside `S` are mapped to the links inside `f(S)`. -/
structure IsCopy (src dst : E → V) (src' dst' : E' → V') (S : Finset V) (f : V → V') (h : E → E') :
    Prop where
  inj : Set.InjOn f S
  inj_link : ∀ e e', Inside src dst S e → Inside src dst S e' → h e = h e' → e = e'
  ends : ∀ e, Inside src dst S e → src' (h e) = f (src e) ∧ dst' (h e) = f (dst e)
  surj : ∀ e', Inside src' dst' (S.image f) e' → ∃ e, Inside src dst S e ∧ h e = e'

/-- The boundary of a set of links in the other graph. -/
def push (S : Finset V) (f : V → V') (α : V → ZMod 2) : V' → ZMod 2 :=
  ∑ v ∈ S, Pi.single (f v) (α v)

theorem push_add (α β : V → ZMod 2) : push S f (α + β) = push S f α + push S f β := by
  simp only [push, Pi.add_apply, Pi.single_add, sum_add_distrib]

theorem push_zero : push S f (0 : V → ZMod 2) = 0 := by simp [push]

theorem push_single {v : V} (hv : v ∈ S) : push S f (Pi.single v 1) = Pi.single (f v) 1 := by
  rw [push, sum_eq_single_of_mem v hv]
  · simp
  · exact fun w _ hw ↦ by simp [Pi.single_eq_of_ne hw]

theorem push_apply (hf : Set.InjOn f S) (α : V → ZMod 2) {v : V} (hv : v ∈ S) :
    push S f α (f v) = α v := by
  rw [push, Finset.sum_apply, sum_eq_single_of_mem v hv]
  · simp
  · exact fun w hw hwv ↦ Pi.single_eq_of_ne (fun h1 ↦ hwv (hf hw hv h1.symm)) _

theorem bdry_image (H : IsCopy src dst src' dst' S f h) {F : Finset E}
    (hF : ∀ e ∈ F, Inside src dst S e) :
    bdry src' dst' (F.image h) = push S f (bdry src dst F) := by
  rw [bdry, sum_image fun e he e' he' ↦ H.inj_link e e' (hF e he) (hF e' he')]
  induction F using Finset.induction_on with
  | empty => simp [bdry, push_zero]
  | insert e F he ih =>
    have h1 := hF e (mem_insert_self e F)
    rw [sum_insert he, ih fun e' he' ↦ hF e' (mem_insert_of_mem he'), bdry, bdry, sum_insert he,
      push_add, Ising.ends, Ising.ends, push_add, push_single h1.1, push_single h1.2,
      (H.ends e h1).1, (H.ends e h1).2]

theorem loopSum_copy (H : IsCopy src dst src' dst' S f h) {t : E → ℝ} {t' : E' → ℝ}
    (ht : ∀ e, Inside src dst S e → t' (h e) = t e) {α : V → ZMod 2} (hα : ∀ v ∉ S, α v = 0) :
    loopSum src dst (inner src dst S t) α =
      loopSum src' dst' (inner src' dst' (S.image f) t') (push S f α) := by
  classical
  rw [loopSum_inner, loopSum_inner]
  have hout : ∀ F : Finset E, (∀ e ∈ F, Inside src dst S e) → ∀ v ∉ S, bdry src dst F v = 0 :=
    fun F hF v hv ↦ by
      rw [bdry, Finset.sum_apply]
      refine sum_eq_zero fun e he ↦ ?_
      obtain ⟨h1, h2⟩ := hF e he
      rw [Ising.ends, Pi.add_apply, Pi.single_eq_of_ne fun h3 ↦ hv (by rw [h3]; exact h1),
        Pi.single_eq_of_ne fun h3 ↦ hv (by rw [h3]; exact h2), add_zero]
  refine sum_bij (fun F _ ↦ F.image h) (fun F hF ↦ ?_) (fun F hF F' hF' hh ↦ ?_) (fun F' hF' ↦ ?_)
    fun F hF ↦ ?_
  · obtain ⟨h1, h2⟩ := (mem_filter.1 hF).2
    refine mem_filter.2 ⟨mem_univ _, by rw [bdry_image H h2, h1], fun e' he' ↦ ?_⟩
    obtain ⟨e, he, rfl⟩ := mem_image.1 he'
    exact ⟨(H.ends e (h2 e he)).1 ▸ mem_image_of_mem f (h2 e he).1,
      (H.ends e (h2 e he)).2 ▸ mem_image_of_mem f (h2 e he).2⟩
  · obtain ⟨-, h2⟩ := (mem_filter.1 hF).2
    obtain ⟨-, h2'⟩ := (mem_filter.1 hF').2
    ext e
    constructor
    · intro he
      obtain ⟨e', he', h3⟩ := mem_image.1 (hh ▸ mem_image_of_mem h he)
      rwa [← H.inj_link e' e (h2' e' he') (h2 e he) h3]
    · intro he
      obtain ⟨e', he', h3⟩ := mem_image.1 (hh.symm ▸ mem_image_of_mem h he)
      rwa [← H.inj_link e' e (h2 e' he') (h2' e he) h3]
  · obtain ⟨h1, h2⟩ := (mem_filter.1 hF').2
    set F : Finset E := univ.filter fun e ↦ Inside src dst S e ∧ h e ∈ F' with hFdef
    have hF : ∀ e ∈ F, Inside src dst S e := fun e he ↦ (mem_filter.1 he).2.1
    have hFi : F.image h = F' := by
      ext e'
      constructor
      · intro he'
        obtain ⟨e, he, rfl⟩ := mem_image.1 he'
        exact (mem_filter.1 he).2.2
      · intro he'
        obtain ⟨e, he, rfl⟩ := H.surj e' (h2 e' he')
        exact mem_image_of_mem h (mem_filter.2 ⟨mem_univ _, he, he'⟩)
    refine ⟨F, mem_filter.2 ⟨mem_univ _, funext fun v ↦ ?_, hF⟩, hFi⟩
    by_cases hv : v ∈ S
    · rw [← push_apply (f := f) H.inj (bdry src dst F) hv, ← bdry_image H hF, hFi, h1,
        push_apply H.inj α hv]
    · rw [hout F hF v hv, hα v hv]
  · obtain ⟨-, h2⟩ := (mem_filter.1 hF).2
    rw [prod_image fun e he e' he' ↦ H.inj_link e e' (h2 e he) (h2 e' he')]
    exact prod_congr rfl fun e he ↦ (ht e (h2 e he)).symm

/-- **The correlations inside a set are the same in two graphs.** -/
theorem mean_copy (H : IsCopy src dst src' dst' S f h) {t : E → ℝ} {t' : E' → ℝ}
    (ht : ∀ e, Inside src dst S e → t' (h e) = t e) {x v : V} (hx : x ∈ S) (hv : v ∈ S) :
    mean src dst (inner src dst S t) (fun σ ↦ spin {x} σ * spin {v} σ) =
      mean src' dst' (inner src' dst' (S.image f) t')
        fun σ ↦ spin {f x} σ * spin {f v} σ := by
  rw [mean_pair, mean_pair, loopSum_copy H ht (α := 0) fun _ _ ↦ rfl, push_zero,
    loopSum_copy H ht fun w hw ↦ ?_, push_add, push_single hx, push_single hv]
  rw [Pi.add_apply, Pi.single_eq_of_ne fun h1 ↦ hw (by rw [h1]; exact hx),
    Pi.single_eq_of_ne fun h1 ↦ hw (by rw [h1]; exact hv), add_zero]

end Transport

/-! ### The torus -/

section Torus

variable {d : ℕ}

/-- The first end of a link of the torus. -/
abbrev tsrc (L d : ℕ) : (Fin d → ZMod L) × Fin d → Fin d → ZMod L := (hypercubicTorus L d).src

/-- The second end of a link of the torus. -/
abbrev tdst (L d : ℕ) : (Fin d → ZMod L) × Fin d → Fin d → ZMod L := (hypercubicTorus L d).dst

/-- The hyperplanes through the origin. -/
def planes (M d : ℕ) [NeZero M] : Finset (Fin d → ZMod M) := univ.filter fun v ↦ ∃ i, v i = 0

/-- The map of a box to another torus. -/
def boxMap (M L : ℕ) (w : Fin d → ZMod L) (v : Fin d → ZMod M) : Fin d → ZMod L :=
  fun i ↦ ((v i).val : ZMod L) + w i

variable {M L : ℕ} [NeZero M] [NeZero L]

theorem natCast_eq_add_one_iff {K p q : ℕ} (hMK : M ≤ K) (hp : 1 ≤ p) (hpM : p < M)
    (hqM : q < M) : (p : ZMod K) = (q : ZMod K) + 1 ↔ p = q + 1 := by
  constructor
  · intro h
    have h1 : (p : ZMod K) = ((q + 1 : ℕ) : ZMod K) := by push_cast; exact h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hpM.trans_le hMK)] at h1
    rcases Nat.lt_or_ge (q + 1) K with h2 | h2
    · rwa [Nat.mod_eq_of_lt h2] at h1
    · have h3 : q + 1 = K := by omega
      rw [h3, Nat.mod_self] at h1
      omega
  · rintro rfl
    push_cast
    rfl

theorem natCast_inj_of_lt {K p q : ℕ} (hMK : M ≤ K) (hpM : p < M) (hqM : q < M)
    (h : (p : ZMod K) = q) : p = q := by
  rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hpM.trans_le hMK),
    Nat.mod_eq_of_lt (hqM.trans_le hMK)] at h

/-- Neighbours in a box remain neighbours, and no new ones appear. -/
theorem boxMap_eq_add_single (hML : M ≤ L) (w : Fin d → ZMod L) {u v : Fin d → ZMod M}
    (hu : u ∉ planes M d) (i : Fin d) :
    boxMap M L w u = boxMap M L w v + Pi.single i 1 ↔ u = v + Pi.single i 1 := by
  have hu0 : ∀ j, 1 ≤ (u j).val := fun j ↦ Nat.one_le_iff_ne_zero.2 fun h ↦
    hu (mem_filter.2 ⟨mem_univ _, j, (ZMod.val_eq_zero _).1 h⟩)
  have key : ∀ j, boxMap M L w u j = (boxMap M L w v + Pi.single i 1 : Fin d → ZMod L) j ↔
      u j = (v + Pi.single i 1 : Fin d → ZMod M) j := fun j ↦ by
    rw [Pi.add_apply, Pi.add_apply]
    unfold boxMap
    by_cases hj : j = i
    · subst hj
      rw [Pi.single_eq_same, Pi.single_eq_same, add_right_comm, add_left_inj,
        natCast_eq_add_one_iff hML (hu0 j) (ZMod.val_lt _) (ZMod.val_lt _),
        ← natCast_eq_add_one_iff le_rfl (hu0 j) (ZMod.val_lt _) (ZMod.val_lt _),
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, add_zero, add_zero, add_left_inj]
      exact ⟨fun h ↦ ZMod.val_injective M (natCast_inj_of_lt hML (ZMod.val_lt _) (ZMod.val_lt _) h),
        fun h ↦ by rw [h]⟩
  exact ⟨fun h ↦ funext fun j ↦ (key j).1 (congrFun h j),
    fun h ↦ funext fun j ↦ (key j).2 (congrFun h j)⟩

theorem boxMap_injective (hML : M ≤ L) (w : Fin d → ZMod L) :
    Function.Injective (boxMap M L w : (Fin d → ZMod M) → _) := fun u v h ↦ funext fun j ↦ by
  have h1 := congrFun h j
  unfold boxMap at h1
  exact ZMod.val_injective M (natCast_inj_of_lt hML (ZMod.val_lt _) (ZMod.val_lt _)
    (add_right_cancel h1))

theorem isCopy_boxMap (hML : M ≤ L) (w : Fin d → ZMod L) {S : Finset (Fin d → ZMod M)}
    (hS : Disjoint S (planes M d)) :
    IsCopy (tsrc M d) (tdst M d) (tsrc L d) (tdst L d) S (boxMap M L w)
      fun e ↦ (boxMap M L w e.1, e.2) where
  inj := (boxMap_injective hML w).injOn
  inj_link := fun ⟨u, i⟩ ⟨v, j⟩ _ _ h ↦ by
    rw [Prod.mk.injEq] at h
    exact Prod.ext (boxMap_injective hML w h.1) h.2
  ends := fun ⟨v, i⟩ he ↦ ⟨rfl, ((boxMap_eq_add_single hML w
    (disjoint_left.1 hS he.2) i).2 rfl).symm⟩
  surj := fun ⟨v', i⟩ ⟨h1, h2⟩ ↦ by
    obtain ⟨v, hv, rfl⟩ := mem_image.1 h1
    obtain ⟨u, hu, h3⟩ := mem_image.1 h2
    have h4 := (boxMap_eq_add_single hML w (disjoint_left.1 hS hu) i).1 h3
    exact ⟨(v, i), ⟨hv, by change v + Pi.single i 1 ∈ S; rw [← h4]; exact hu⟩, rfl⟩

/-- The sum over the links that leave a set, as a sum over its vertices. -/
theorem sum_leaving (S : Finset (Fin d → ZMod L)) (g : (Fin d → ZMod L) → ℝ) :
    ∑ e ∈ leaving (tsrc L d) (tdst L d) S, g (inEnd (tsrc L d) (tdst L d) S e) =
      ∑ v ∈ S, ∑ i, ((if v + Pi.single i 1 ∈ S then 0 else g v) +
        if v - Pi.single i 1 ∈ S then 0 else g v) := by
  classical
  have h1 : ∑ e ∈ leaving (tsrc L d) (tdst L d) S, g (inEnd (tsrc L d) (tdst L d) S e) =
      ∑ i, ∑ v, ((if v ∈ S ∧ v + Pi.single i 1 ∉ S then g v else 0) +
        if v ∉ S ∧ v + Pi.single i 1 ∈ S then g (v + Pi.single i 1) else 0) := by
    rw [sum_comm, ← sum_product', leaving, sum_filter]
    refine sum_congr rfl fun ⟨v, i⟩ _ ↦ ?_
    change (if ¬(v ∈ S ↔ v + Pi.single i 1 ∈ S) then g (if v ∈ S then v else v + Pi.single i 1)
      else 0) = _
    by_cases h1 : v ∈ S <;> by_cases h2 : v + Pi.single i 1 ∈ S <;> simp [h1, h2]
  rw [h1, sum_comm (s := S)]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_add_distrib, sum_add_distrib]
  congr 1
  · rw [← sum_filter_add_sum_filter_not univ (· ∈ S), filter_mem_eq_inter, univ_inter]
    have h2 : ∑ v with v ∉ S, (if v ∈ S ∧ v + Pi.single i 1 ∉ S then g v else 0) = 0 :=
      sum_eq_zero fun v hv ↦ ite_eq_right fun h ↦ (mem_filter.1 hv).2 h.1
    rw [h2, add_zero]
    refine sum_congr rfl fun v hv ↦ ?_
    by_cases h3 : v + Pi.single i 1 ∈ S <;> simp [hv, h3]
  · rw [← Equiv.sum_comp (Equiv.subRight (Pi.single i (1 : ZMod L) : Fin d → ZMod L))]
    simp only [Equiv.subRight_apply, sub_add_cancel]
    rw [← sum_filter_add_sum_filter_not univ (· ∈ S), filter_mem_eq_inter, univ_inter]
    have h2 : ∑ v with v ∉ S, (if v - Pi.single i 1 ∉ S ∧ v ∈ S then g v else 0) = 0 :=
      sum_eq_zero fun v hv ↦ ite_eq_right fun h ↦ (mem_filter.1 hv).2 h.2
    rw [h2, add_zero]
    refine sum_congr rfl fun v hv ↦ ?_
    by_cases h3 : v - Pi.single i 1 ∈ S <;> simp [hv, h3]

/-- The sum of the correlations inside `S` from `x` to the links that leave `S`. -/
def exitSum (L d : ℕ) [NeZero L] (t : ℝ) (S : Finset (Fin d → ZMod L)) (x : Fin d → ZMod L) : ℝ :=
  ∑ e ∈ leaving (tsrc L d) (tdst L d) S,
    mean (tsrc L d) (tdst L d) (inner (tsrc L d) (tdst L d) S fun _ ↦ t)
      fun σ ↦ spin {x} σ * spin {inEnd (tsrc L d) (tdst L d) S e} σ

theorem exitSum_copy (hML : M ≤ L) (w : Fin d → ZMod L) {S : Finset (Fin d → ZMod M)}
    (hS : Disjoint S (planes M d)) (t : ℝ) {x : Fin d → ZMod M} (hx : x ∈ S) :
    exitSum L d t (S.image (boxMap M L w)) (boxMap M L w x) = exitSum M d t S x := by
  classical
  have H := isCopy_boxMap hML w hS
  have hmem : ∀ u : Fin d → ZMod L, ∀ v : Fin d → ZMod M, (∀ z ∈ S, u = boxMap M L w z ↔ v = z) →
      (u ∈ S.image (boxMap M L w) ↔ v ∈ S) := fun u v h ↦ by
    rw [mem_image]
    constructor
    · rintro ⟨z, hz, h1⟩
      rwa [(h z hz).1 h1.symm]
    · exact fun hv ↦ ⟨v, hv, ((h v hv).2 rfl).symm⟩
  rw [exitSum, exitSum, sum_leaving _ fun v ↦ mean (tsrc L d) (tdst L d)
      (inner (tsrc L d) (tdst L d) (S.image (boxMap M L w)) fun _ ↦ t)
        fun σ ↦ spin {boxMap M L w x} σ * spin {v} σ,
    sum_leaving _ fun v ↦ mean (tsrc M d) (tdst M d)
      (inner (tsrc M d) (tdst M d) S fun _ ↦ t) fun σ ↦ spin {x} σ * spin {v} σ,
    sum_image fun u _ v _ h ↦ boxMap_injective hML w h]
  refine sum_congr rfl fun v hv ↦ sum_congr rfl fun i _ ↦ ?_
  have h1 : boxMap M L w v + Pi.single i 1 ∈ S.image (boxMap M L w) ↔ v + Pi.single i 1 ∈ S :=
    hmem _ _ fun z hz ↦ by
      rw [eq_comm, boxMap_eq_add_single hML w (disjoint_left.1 hS hz), eq_comm]
  have h2 : boxMap M L w v - Pi.single i 1 ∈ S.image (boxMap M L w) ↔ v - Pi.single i 1 ∈ S :=
    hmem _ _ fun z hz ↦ by
      rw [sub_eq_iff_eq_add, boxMap_eq_add_single hML w (disjoint_left.1 hS hv), sub_eq_iff_eq_add]
  rw [mean_copy H (t' := fun _ ↦ t) (fun _ _ ↦ rfl) hx hv]
  simp only [h1, h2]

end Torus

/-! ### Decay -/

section Decay

open LGT.GroupElement YangMills

variable {d L : ℕ} [NeZero L]

theorem mean_pair_le_one {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] {src dst : E → V}
    {t : E → ℝ} (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e ≤ 1) (x y : V) :
    mean src dst t (fun σ ↦ spin {x} σ * spin {y} σ) ≤ 1 := by
  refine (div_le_one (sum_weight_pos ht ht1)).2 (sum_le_sum fun σ _ ↦ ?_)
  refine mul_le_of_le_one_left (weight_nonneg ht ht1 σ) ((le_abs_self _).trans ?_)
  rw [abs_mul, abs_spin, abs_spin, one_mul]

theorem torusDist_comm (x z : ZMod L) : torusDist x z = torusDist z x := by
  have key : ∀ a : ZMod L, (-a).valMinAbs.natAbs ≤ a.valMinAbs.natAbs := fun a ↦ by
    have h1 := natAbs_valMinAbs_intCast_le (L := L) (-a.valMinAbs)
    rwa [Int.cast_neg, ZMod.coe_valMinAbs, Int.natAbs_neg] at h1
  unfold torusDist
  refine le_antisymm ?_ ?_
  · have h := key (x - z); rwa [neg_sub] at h
  · have h := key (z - x); rwa [neg_sub] at h

theorem torusDist_triangle (x y z : ZMod L) : torusDist x z ≤ torusDist x y + torusDist y z := by
  unfold torusDist
  have h1 := natAbs_valMinAbs_intCast_le (L := L) ((y - x).valMinAbs + (z - y).valMinAbs)
  rw [Int.cast_add, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs, sub_add_sub_cancel'] at h1
  exact h1.trans (Int.natAbs_add_le _ _)

theorem latticeDist_comm (x z : Fin d → ZMod L) : latticeDist x z = latticeDist z x :=
  sum_congr rfl fun _ _ ↦ torusDist_comm _ _

theorem latticeDist_triangle (x y z : Fin d → ZMod L) :
    latticeDist x z ≤ latticeDist x y + latticeDist y z := by
  rw [latticeDist, latticeDist, latticeDist, ← sum_add_distrib]
  exact sum_le_sum fun _ _ ↦ torusDist_triangle _ _ _

/-- The diameter of a box. -/
theorem latticeDist_boxMap_le {M : ℕ} [NeZero M] (w : Fin d → ZMod L) (u v : Fin d → ZMod M) :
    latticeDist (boxMap M L w u) (boxMap M L w v) ≤ d * M := by
  have h1 : ∀ i, torusDist (boxMap M L w u i) (boxMap M L w v i) ≤ M := fun i ↦ by
    unfold torusDist boxMap
    have h2 := natAbs_valMinAbs_intCast_le (L := L) (((v i).val : ℤ) - (u i).val)
    push_cast at h2
    rw [add_sub_add_right_eq_sub]
    have h3 := ZMod.val_lt (v i)
    have h4 := ZMod.val_lt (u i)
    omega
  refine (sum_le_sum fun i _ ↦ h1 i).trans ?_
  simp

theorem latticeDist_outEnd_le {S : Finset (Fin d → ZMod L)} (x : Fin d → ZMod L)
    (e : (Fin d → ZMod L) × Fin d) :
    latticeDist x (outEnd (tsrc L d) (tdst L d) S e) ≤
      latticeDist x (inEnd (tsrc L d) (tdst L d) S e) + 1 := by
  have h1 := latticeDist_link x e
  unfold outEnd inEnd
  split_ifs
  · exact h1.2
  · exact h1.1

/-- **The finite criterion for exponential decay.** If in one box the correlations inside a set `S`
from a vertex `x₀ ∈ S` to the links that leave `S` have a sum less than `1/t`, the correlations
decay exponentially, uniformly in the size of the torus. -/
theorem decays_of_exitSum_lt {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) {M : ℕ} [NeZero M]
    {S : Finset (Fin d → ZMod M)} (hS : Disjoint S (planes M d)) {x₀ : Fin d → ZMod M}
    (hx₀ : x₀ ∈ S) (h : t * exitSum M d t S x₀ < 1) : Decays d t := by
  set q : ℝ := max (t * exitSum M d t S x₀) (1 / 2) with hq
  have hq0 : 0 < q := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hq1 : q < 1 := max_lt h (by norm_num)
  set R : ℕ := d * M + 1 with hR
  have hR0 : (0 : ℝ) < R := by rw [hR]; positivity
  -- the iteration on a large torus
  have key : ∀ (L : ℕ) [NeZero L], M ≤ L → ∀ (n : ℕ) (x z : Fin d → ZMod L),
      n * R ≤ latticeDist x z → torusCorrelation d L t x z ≤ q ^ n := by
    intro L _ hML n
    induction n with
    | zero =>
      intro x z _
      rw [pow_zero]
      exact mean_pair_le_one (fun _ ↦ ht) (fun _ ↦ ht1.le) x z
    | succ n ih =>
      intro x z hxz
      set w : Fin d → ZMod L := fun i ↦ x i - ((x₀ i).val : ZMod L) with hw
      have hwx : boxMap M L w x₀ = x := funext fun i ↦ by rw [boxMap, hw]; ring
      set S' := S.image (boxMap M L w) with hS'
      have hx : x ∈ S' := by rw [← hwx]; exact mem_image_of_mem _ hx₀
      have hdiam : ∀ v ∈ S', latticeDist x v ≤ d * M := fun v hv ↦ by
        obtain ⟨u, -, rfl⟩ := mem_image.1 hv
        rw [← hwx]
        exact latticeDist_boxMap_le w x₀ u
      have hz : z ∉ S' := fun hz ↦ by
        have h1 := hdiam z hz
        have h2 : R ≤ (n + 1) * R := Nat.le_mul_of_pos_left R (Nat.succ_pos n)
        omega
      have hSL := simon_lieb (src := tsrc L d) (dst := tdst L d) (t := fun _ ↦ t) (fun _ ↦ ht) hx hz
      refine hSL.trans ?_
      have ht' : ∀ e, 0 ≤ inner (tsrc L d) (tdst L d) S' (fun _ ↦ t) e ∧
          inner (tsrc L d) (tdst L d) S' (fun _ ↦ t) e ≤ 1 := fun e ↦ by
        unfold inner
        split_ifs
        · exact ⟨ht, ht1.le⟩
        · exact ⟨le_rfl, zero_le_one⟩
      have h3 : ∀ e ∈ leaving (tsrc L d) (tdst L d) S',
          t * (mean (tsrc L d) (tdst L d) (inner (tsrc L d) (tdst L d) S' fun _ ↦ t)
              (fun σ ↦ spin {x} σ * spin {inEnd (tsrc L d) (tdst L d) S' e} σ) *
            mean (tsrc L d) (tdst L d) (fun _ ↦ t)
              fun σ ↦ spin {outEnd (tsrc L d) (tdst L d) S' e} σ * spin {z} σ) ≤
          t * mean (tsrc L d) (tdst L d) (inner (tsrc L d) (tdst L d) S' fun _ ↦ t)
              (fun σ ↦ spin {x} σ * spin {inEnd (tsrc L d) (tdst L d) S' e} σ) * q ^ n := by
        intro e he
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ ?_) ht
        · refine ih _ z ?_
          have hin : inEnd (tsrc L d) (tdst L d) S' e ∈ S' := by
            have h4 := (mem_filter.1 he).2
            unfold inEnd
            split_ifs with h5
            · exact h5
            · by_contra h6
              exact h4 ⟨fun h7 ↦ (h5 h7).elim, fun h7 ↦ (h6 h7).elim⟩
          have h4 := hdiam _ hin
          have h5 := latticeDist_outEnd_le (S := S') x e
          have h6 := latticeDist_triangle x (outEnd (tsrc L d) (tdst L d) S' e) z
          have h7 : (n + 1) * R = n * R + R := by ring
          omega
        · exact mean_nonneg (fun e ↦ (ht' e).1) (fun e ↦ (ht' e).2)
            ((isPositive_spin _).mul (isPositive_spin _))
      refine (sum_le_sum h3).trans ?_
      rw [← sum_mul, ← mul_sum, pow_succ, mul_comm (q ^ n)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h8 := exitSum_copy hML w hS t hx₀
      rw [hwx] at h8
      change t * exitSum L d t S' x ≤ q
      rw [h8]
      exact le_max_left _ _
  -- the constants
  set σ : ℝ := -Real.log q / R with hσ
  have hlog : Real.log q < 0 := Real.log_neg hq0 hq1
  have hσ0 : 0 < σ := div_pos (neg_pos.2 hlog) hR0
  refine ⟨max q⁻¹ (Real.exp (σ * (d * M))), σ, lt_max_of_lt_left (inv_pos.2 hq0), hσ0,
    fun L _ x y _ ↦ ?_⟩
  rw [latticeDist_comm y x]
  set D := latticeDist x y with hD
  rcases le_or_gt M L with hML | hLM
  · have h1 := key L hML (D / R) x y (Nat.div_mul_le_self D R)
    refine h1.trans ?_
    have h2 : q ^ (D / R) ≤ q⁻¹ * Real.exp (-(σ * D)) := by
      have h3 : (D : ℝ) / R - 1 ≤ (D / R : ℕ) := by
        have h4 : D < (D / R + 1) * R := by
          have := Nat.lt_div_mul_add (a := D) (b := R) (by omega)
          linarith
        have h5 : (D : ℝ) < ((D / R : ℕ) + 1) * R := by exact_mod_cast h4
        rw [sub_le_iff_le_add, div_le_iff₀ hR0]
        exact h5.le
      have h6 : q ^ (D / R) = Real.exp ((D / R : ℕ) * Real.log q) := by
        rw [Real.exp_mul, ← Real.rpow_natCast, Real.rpow_def_of_pos hq0, ← Real.exp_mul, mul_comm]
      have h7 : q⁻¹ = Real.exp (-Real.log q) := by rw [Real.exp_neg, Real.exp_log hq0]
      rw [h6, h7, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h8 : -(σ * D) = D / R * Real.log q := by rw [hσ]; ring
      rw [h8]
      nlinarith
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · refine (mean_pair_le_one (fun _ ↦ ht) (fun _ ↦ ht1.le) x y).trans ?_
    have h1 : (D : ℝ) ≤ d * M := by
      have h2 : D ≤ d * M := by
        have h3 : ∀ i, torusDist (x i) (y i) ≤ M := fun i ↦ by
          have h4 := natAbs_valMinAbs_intCast_le (L := L) (((y i).val : ℤ) - (x i).val)
          push_cast at h4
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h4
          have h5 := ZMod.val_lt (y i)
          have h6 := ZMod.val_lt (x i)
          unfold torusDist
          omega
        refine (sum_le_sum fun i _ ↦ h3 i).trans ?_
        simp
      exact_mod_cast h2
    calc (1 : ℝ) ≤ Real.exp (σ * (d * M)) * Real.exp (-(σ * D)) := by
          rw [← Real.exp_add]
          exact Real.one_le_exp (by nlinarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

end Decay

/-! ### Order -/

section Order

open LGT.GroupElement YangMills

variable {d M : ℕ} [NeZero M]

/-- The coupling `e^{2K} - 1` for `tanh K = t`. -/
def clusterCoupling (t : ℝ) : ℝ := 2 * t / (1 - t)

theorem torusCorrelation_eq {t : ℝ} (ht1 : t < 1) (x y : Fin d → ZMod M) :
    torusCorrelation d M t x y = clusterMean (tsrc M d) (tdst M d) (fun _ ↦ clusterCoupling t) ⊤
      (at' x * at' y) :=
  mean_pair_eq_clusterMean (fun _ ↦ ht1) (fun _ ↦ by
    rw [clusterCoupling, div_mul_cancel₀ _ (sub_pos.2 ht1).ne']) x y

theorem exitSum_eq {t : ℝ} (ht1 : t < 1) (S : Finset (Fin d → ZMod M)) (x : Fin d → ZMod M) :
    exitSum M d t S x = ∑ e ∈ leaving (tsrc M d) (tdst M d) S,
      clusterMean (tsrc M d) (tdst M d) (inner (tsrc M d) (tdst M d) S fun _ ↦ clusterCoupling t) ⊤
        (at' x * at' (inEnd (tsrc M d) (tdst M d) S e)) := by
  refine sum_congr rfl fun e _ ↦ mean_pair_eq_clusterMean (fun e ↦ ?_) (fun e ↦ ?_) _ _
  · unfold inner
    split_ifs
    exacts [ht1, zero_lt_one]
  · unfold inner
    split_ifs
    · rw [clusterCoupling, div_mul_cancel₀ _ (sub_pos.2 ht1).ne']
    · ring

/-- The sum over the torus of the effect of the planes on the correlations of `u` and `u + δ`. -/
def shiftExcess (M d : ℕ) [NeZero M] (s : ℝ) (δ : Fin d → ZMod M) : ℝ :=
  ∑ u, excess (tsrc M d) (tdst M d) (fun _ ↦ s) (plus (planes M d)) ⊤ (at' u * at' (u + δ))

/-- The effect of the planes on the links. -/
def linkExcess (M d : ℕ) [NeZero M] (s : ℝ) : ℝ :=
  ∑ e, excess (tsrc M d) (tdst M d) (fun _ ↦ s) (plus (planes M d)) ⊤
    (bondHom (tsrc M d) (tdst M d) e)

theorem at'_mul_self {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    (at' v * at' v : (V → ℤˣ) →* ℤˣ) = 1 :=
  MonoidHom.ext fun _ ↦ Int.units_mul_self _

theorem sum_excess_shift_le {s : ℝ} (hs : 0 < s) (i : Fin d) (δ : Fin d → ZMod M) :
    ∑ u, excess (tsrc M d) (tdst M d) (fun _ ↦ s) (plus (planes M d)) ⊤
      (bondHom (tsrc M d) (tdst M d) (u + δ, i)) ≤ linkExcess M d s := by
  classical
  rw [linkExcess, ← sum_image (s := univ) (g := fun u : Fin d → ZMod M ↦ (u + δ, i))
    (f := fun e ↦ excess (tsrc M d) (tdst M d) (fun _ ↦ s) (plus (planes M d)) ⊤
      (bondHom (tsrc M d) (tdst M d) e)) fun u _ v _ h ↦ add_right_cancel (Prod.mk.injEq .. ▸ h).1]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ ↦
    excess_nonneg (fun _ ↦ hs.le) le_top _

theorem shiftExcess_add_le {s : ℝ} (hs : 0 < s) (δ : Fin d → ZMod M) (i : Fin d) :
    shiftExcess M d s (δ + Pi.single i 1) ≤ (2 + s) / s * shiftExcess M d s δ +
      linkExcess M d s := by
  have h1 : ∀ u : Fin d → ZMod M, (at' u * at' (u + (δ + Pi.single i 1)) :
      ((Fin d → ZMod M) → ℤˣ) →* ℤˣ) =
        at' u * at' (u + δ) * bondHom (tsrc M d) (tdst M d) (u + δ, i) := fun u ↦ by
    change _ = at' u * at' (u + δ) * (at' (u + δ) * at' (u + δ + Pi.single i 1))
    rw [mul_assoc, ← mul_assoc (at' (u + δ)), at'_mul_self, one_mul, add_assoc]
  unfold shiftExcess
  rw [mul_sum]
  refine le_trans ?_ (add_le_add le_rfl (sum_excess_shift_le hs i δ))
  rw [← sum_add_distrib]
  exact sum_le_sum fun u _ ↦ by
    rw [h1]
    exact excess_le (u + δ, i) (fun _ ↦ hs.le) hs le_top _

theorem shiftExcess_sub_le {s : ℝ} (hs : 0 < s) (δ : Fin d → ZMod M) (i : Fin d) :
    shiftExcess M d s (δ - Pi.single i 1) ≤ (2 + s) / s * shiftExcess M d s δ +
      linkExcess M d s := by
  have h1 : ∀ u : Fin d → ZMod M, (at' u * at' (u + (δ - Pi.single i 1)) :
      ((Fin d → ZMod M) → ℤˣ) →* ℤˣ) =
        at' u * at' (u + δ) * bondHom (tsrc M d) (tdst M d) (u + (δ - Pi.single i 1), i) :=
    fun u ↦ by
      have h2 : u + (δ - Pi.single i 1) + Pi.single i 1 = u + δ := by abel
      change _ = at' u * at' (u + δ) * (at' (u + (δ - Pi.single i 1)) *
        at' (u + (δ - Pi.single i 1) + Pi.single i 1))
      rw [h2, mul_comm (at' (u + (δ - Pi.single i 1))), mul_assoc, ← mul_assoc (at' (u + δ)),
        at'_mul_self, one_mul]
  unfold shiftExcess
  rw [mul_sum]
  refine le_trans ?_ (add_le_add le_rfl (sum_excess_shift_le hs i (δ - Pi.single i 1)))
  rw [← sum_add_distrib]
  exact sum_le_sum fun u _ ↦ by
    rw [h1]
    exact excess_le (u + (δ - Pi.single i 1), i) (fun _ ↦ hs.le) hs le_top _

theorem linkExcess_nonneg {s : ℝ} (hs : 0 < s) : 0 ≤ linkExcess M d s :=
  sum_nonneg fun _ _ ↦ excess_nonneg (fun _ ↦ hs.le) le_top _

theorem shiftExcess_nonneg {s : ℝ} (hs : 0 < s) (δ : Fin d → ZMod M) : 0 ≤ shiftExcess M d s δ :=
  sum_nonneg fun _ _ ↦ excess_nonneg (fun _ ↦ hs.le) le_top _

/-- **The effect of the planes at a fixed distance** is bounded by that on the links, uniformly in
the size of the torus. -/
theorem exists_shiftExcess_le {s₁ : ℝ} (hs₁ : 0 < s₁) (δ : Fin d → ℤ) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ (M : ℕ) [NeZero M] (s : ℝ), s₁ ≤ s →
      shiftExcess M d s (torusDisplacement M δ) ≤ k * linkExcess M d s := by
  set P : (Fin d → ℤ) → Prop := fun δ ↦ ∃ k : ℝ, 0 ≤ k ∧ ∀ (M : ℕ) [NeZero M] (s : ℝ), s₁ ≤ s →
    shiftExcess M d s (torusDisplacement M δ) ≤ k * linkExcess M d s with hP
  have h0 : P 0 := ⟨0, le_rfl, fun M _ s hs ↦ by
    have h1 : torusDisplacement M (0 : Fin d → ℤ) = 0 := funext fun i ↦ Int.cast_zero
    rw [h1, zero_mul, shiftExcess]
    refine (sum_eq_zero fun u _ ↦ ?_).le
    have h3 : ∀ D : Subgroup ((Fin d → ZMod M) → ℤˣ),
        clusterMean (tsrc M d) (tdst M d) (fun _ ↦ s) D 1 = 1 := fun D ↦ by
      have h4 : ∀ H, trivOn (1 : ((Fin d → ZMod M) → ℤˣ) →* ℤˣ) H = 1 :=
        fun H ↦ ite_eq_left fun _ _ ↦ rfl
      simp only [clusterMean, h4, one_mul]
      exact div_self (RandomCluster.sum_weight_pos (fun _ ↦ hs₁.le.trans hs) D).ne'
    rw [add_zero, at'_mul_self, excess, h3, h3, sub_self]⟩
  have hc : ∀ s, s₁ ≤ s → (2 + s) / s ≤ (2 + s₁) / s₁ := fun s hs ↦ by
    rw [div_le_div_iff₀ (hs₁.trans_le hs) hs₁]
    nlinarith
  have hc0 : 0 ≤ (2 + s₁) / s₁ := by positivity
  have hstep : ∀ δ i, P δ → P (δ + Pi.single i 1) ∧ P (δ - Pi.single i 1) := by
    rintro δ i ⟨k, hk, h⟩
    have e1 : ∀ M : ℕ, torusDisplacement M (Pi.single i 1 : Fin d → ℤ) = Pi.single i 1 := fun M ↦
      funext fun j ↦ by
        by_cases hj : j = i
        · subst hj; simp [torusDisplacement]
        · simp [torusDisplacement, Pi.single_eq_of_ne hj]
    have hb : ∀ (M : ℕ) [NeZero M] (s : ℝ), s₁ ≤ s → (2 + s) / s * shiftExcess M d s
        (torusDisplacement M δ) +
        linkExcess M d s ≤ ((2 + s₁) / s₁ * k + 1) * linkExcess M d s := fun M _ s hs ↦ by
      have h1 := mul_le_mul (hc s hs) (h M s hs) (shiftExcess_nonneg (hs₁.trans_le hs) _) hc0
      linarith
    constructor
    · refine ⟨(2 + s₁) / s₁ * k + 1, by positivity, fun M _ s hs ↦ ?_⟩
      have h2 : torusDisplacement M (δ + Pi.single i 1) = torusDisplacement M δ + Pi.single i 1 :=
          by
        rw [← e1]; exact funext fun j ↦ Int.cast_add _ _
      rw [h2]
      exact (shiftExcess_add_le (hs₁.trans_le hs) _ i).trans (hb M s hs)
    · refine ⟨(2 + s₁) / s₁ * k + 1, by positivity, fun M _ s hs ↦ ?_⟩
      have h2 : torusDisplacement M (δ - Pi.single i 1) = torusDisplacement M δ - Pi.single i 1 :=
          by
        rw [← e1]; exact funext fun j ↦ Int.cast_sub _ _
      rw [h2]
      exact (shiftExcess_sub_le (hs₁.trans_le hs) _ i).trans (hb M s hs)
  have hline : ∀ δ i, P δ → ∀ n : ℤ, P (δ + Pi.single i n) := fun δ i hδ n ↦ by
    induction n using Int.induction_on with
    | zero => simpa using hδ
    | succ n ih =>
      have h1 := (hstep _ i ih).1
      rwa [add_assoc, ← Pi.single_add] at h1
    | pred n ih =>
      have h1 := (hstep _ i ih).2
      rwa [add_sub_assoc, ← Pi.single_sub] at h1
  have hall : ∀ T : Finset (Fin d), P (∑ i ∈ T, Pi.single i (δ i)) := fun T ↦ by
    induction T using Finset.induction_on with
    | empty => simpa using h0
    | insert i T hi ih =>
      rw [sum_insert hi, add_comm]
      exact hline _ i ih _
  have h1 := hall univ
  rwa [univ_sum_single] at h1

theorem card_planes_le : #(planes M d) * M ≤ d * M ^ d := by
  classical
  have h1 : planes M d ⊆ univ.biUnion fun i : Fin d ↦
      univ.filter fun v : Fin d → ZMod M ↦ v i = 0 :=
    fun v hv ↦ by
      obtain ⟨i, hi⟩ := (mem_filter.1 hv).2
      exact mem_biUnion.2 ⟨i, mem_univ _, mem_filter.2 ⟨mem_univ _, hi⟩⟩
  have h2 : ∀ i : Fin d, #{v : Fin d → ZMod M | v i = 0} * M ≤ M ^ d := fun i ↦ by
    have h3 : #{v : Fin d → ZMod M | v i = 0} * Fintype.card (ZMod M) =
        #(({v : Fin d → ZMod M | v i = 0} : Finset _) ×ˢ (univ : Finset (ZMod M))) := by
      rw [card_product, card_univ]
    have h4 : Fintype.card (Fin d → ZMod M) = M ^ d := by simp [ZMod.card]
    rw [ZMod.card] at h3
    rw [h3, ← h4, ← card_univ]
    refine card_le_card_of_injOn (fun p ↦ Function.update p.1 i p.2) (fun _ _ ↦ mem_univ _) ?_
    rintro ⟨u, a⟩ hu ⟨v, b⟩ hv h
    have hu0 := (mem_filter.1 (mem_product.1 hu).1).2
    have hv0 := (mem_filter.1 (mem_product.1 hv).1).2
    dsimp only at h hu0 hv0
    refine Prod.ext (funext fun j ↦ ?_) ?_
    · by_cases hj : j = i
      · change u j = v j
        rw [hj, hu0, hv0]
      · have h5 := congrFun h j
        rwa [Function.update_of_ne hj, Function.update_of_ne hj] at h5
    · have h5 := congrFun h i
      rwa [Function.update_self, Function.update_self] at h5
  calc _ ≤ (∑ i : Fin d, #{v : Fin d → ZMod M | v i = 0}) * M :=
        Nat.mul_le_mul_right _ ((card_le_card h1).trans card_biUnion_le)
    _ = ∑ i : Fin d, #{v : Fin d → ZMod M | v i = 0} * M := sum_mul _ _ _
    _ ≤ ∑ _i : Fin d, M ^ d := sum_le_sum fun i _ ↦ h2 i
    _ = _ := by simp

theorem card_touching_le (B : Finset (Fin d → ZMod M)) :
    #(touching (tsrc M d) (tdst M d) B) ≤ 2 * d * #B := by
  classical
  have h1 : touching (tsrc M d) (tdst M d) B ⊆ B ×ˢ univ ∪
      (B ×ˢ univ).image fun p : (Fin d → ZMod M) × Fin d ↦ (p.1 - Pi.single p.2 1, p.2) := by
    rintro ⟨v, i⟩ he
    rcases (mem_filter.1 he).2 with h | h
    · exact mem_union_left _ (mem_product.2 ⟨h, mem_univ _⟩)
    · refine mem_union_right _ (mem_image.2 ⟨(v + Pi.single i 1, i),
        mem_product.2 ⟨h, mem_univ _⟩, ?_⟩)
      simp
  refine (card_le_card h1).trans ((card_union_le _ _).trans ?_)
  have h2 : #(B ×ˢ (univ : Finset (Fin d))) = #B * d := by rw [card_product, card_fin]
  have h3 := card_image_le (s := B ×ˢ (univ : Finset (Fin d)))
    (f := fun p : (Fin d → ZMod M) × Fin d ↦ (p.1 - Pi.single p.2 1, p.2))
  rw [h2] at h3 ⊢
  nlinarith

/-- The correlations are invariant under the translations of the torus. -/
theorem torusCorrelation_add (t : ℝ) (x y w : Fin d → ZMod M) :
    torusCorrelation d M t (x + w) (y + w) = torusCorrelation d M t x y := by
  classical
  have H : IsCopy (tsrc M d) (tdst M d) (tsrc M d) (tdst M d) univ (· + w)
      fun e ↦ (e.1 + w, e.2) :=
    { inj := fun u _ v _ h ↦ add_right_cancel h
      inj_link := fun ⟨u, i⟩ ⟨v, j⟩ _ _ h ↦ by
        rw [Prod.mk.injEq] at h
        exact Prod.ext (add_right_cancel h.1) h.2
      ends := fun ⟨v, i⟩ _ ↦ ⟨rfl, add_right_comm v w _⟩
      surj := fun ⟨v, i⟩ _ ↦ ⟨(v - w, i), ⟨mem_univ _, mem_univ _⟩, by simp⟩ }
  have h1 := mean_copy H (t' := fun _ ↦ t) (fun _ _ ↦ rfl) (mem_univ x) (mem_univ y)
  have h2 : (univ : Finset (Fin d → ZMod M)).image (· + w) = univ :=
    image_univ_of_surjective fun v ↦ ⟨v - w, sub_add_cancel v w⟩
  have h3 : inner (tsrc M d) (tdst M d) univ (fun _ ↦ t) = fun _ ↦ t :=
    funext fun e ↦ ite_eq_left ⟨mem_univ _, mem_univ _⟩
  rw [h2, h3] at h1
  exact h1.symm

/-- **Order if the correlations do not decay.** If at `t₀` the correlations do not decay
exponentially, uniformly in the size of the torus, then at every `t > t₀` there is `c > 0` such that
for every displacement `δ` the correlations of `x` and `x + δ` are at least `c` on all large
tori. -/
theorem exists_order_of_not_decays {t₀ t : ℝ} (ht₀ : 0 < t₀) (htt : t₀ < t) (ht1 : t < 1)
    (h : ¬ Decays d t₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ δ : Fin d → ℤ, ∃ M₀ : ℕ, ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
      ∀ x : Fin d → ZMod M, c ≤ torusCorrelation d M t x (x + torusDisplacement M δ) := by
  -- the couplings of the random clusters
  have hinv : ∀ s : ℝ, 0 < s → ∃ t' : ℝ, 0 < t' ∧ t' < 1 ∧ clusterCoupling t' = s := fun s hs ↦
    ⟨s / (2 + s), by positivity, by rw [div_lt_one (by positivity)]; linarith, by
      rw [clusterCoupling]
      have h1 : (2 + s) ≠ 0 := by positivity
      have h2 : 1 - s / (2 + s) = 2 / (2 + s) := by field_simp; ring
      rw [h2]
      field_simp⟩
  have hmono : ∀ {u v : ℝ}, u < 1 → v < 1 → clusterCoupling u ≤ clusterCoupling v → u ≤ v :=
    fun {u v} hu hv huv ↦ by
      rw [clusterCoupling, clusterCoupling, div_le_div_iff₀ (sub_pos.2 hu) (sub_pos.2 hv)] at huv
      nlinarith
  set s₀ := clusterCoupling t₀ with hs₀
  set s₂ := clusterCoupling t with hs₂
  have hs₀0 : 0 < s₀ := div_pos (by linarith) (by linarith)
  have hs02 : s₀ < s₂ := by
    rw [hs₀, hs₂, clusterCoupling, clusterCoupling,
      div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  set s₁ := (s₀ + s₂) / 2 with hs₁
  have hs01 : s₀ < s₁ := by rw [hs₁]; linarith
  have hs12 : s₁ < s₂ := by rw [hs₁]; linarith
  have hs₁0 : 0 < s₁ := hs₀0.trans hs01
  set c₁ : ℝ := min (1 / 2) (s₀ / (2 + s₀) * (s₁ - s₀) / (2 * s₂)) with hc₁
  have hc₁0 : 0 < c₁ := lt_min (by norm_num)
    (div_pos (mul_pos (by positivity) (by linarith)) (by linarith))
  -- the spins are aligned with the planes
  have hjoin : ∀ (M : ℕ) [NeZero M] (s : ℝ), s ∈ Set.Ioo s₁ s₂ → ∀ x : Fin d → ZMod M,
      c₁ ≤ joined (tsrc M d) (tdst M d) (planes M d) x s := by
    intro M _ s hs x
    refine le_trans ?_ (le_joined x hs₀0 (hs01.le.trans hs.1.le) fun s' hs' S hx hS ↦ ?_)
    · refine min_le_min le_rfl (div_le_div₀ (mul_nonneg (by positivity) ?_)
        (mul_le_mul_of_nonneg_left ?_ (by positivity)) ?_ ?_)
      · linarith [hs.1]
      · linarith [hs.1]
      · linarith [hs.1]
      · linarith [hs.2]
    · obtain ⟨t', ht'0, ht'1, ht's⟩ := hinv s' (hs₀0.trans_le hs'.1)
      have h1 : t₀ ≤ t' := hmono (htt.trans ht1) ht'1 (by rw [ht's]; exact hs'.1)
      have h2 : ¬ Decays d t' := fun h3 ↦ h (h3.mono ht₀.le h1 ht'1)
      have h3 : 1 ≤ t' * exitSum M d t' S x := by
        by_contra! h4
        exact h2 (decays_of_exitSum_lt ht'0.le ht'1 hS hx h4)
      rw [exitSum_eq ht'1, ht's] at h3
      have h5 := pos_of_mul_pos_right (zero_lt_one.trans_le h3) ht'0.le
      nlinarith
  refine ⟨c₁ ^ 2 / 2, by positivity, fun δ ↦ ?_⟩
  obtain ⟨k, hk, hkδ⟩ := exists_shiftExcess_le hs₁0 δ
  set A : ℝ := 2 * (1 + s₂) / (s₂ - s₁) *
    (d * Real.log 2 + 2 * d * d * Real.log (1 + s₂)) with hA
  have hl1 : 0 ≤ Real.log (1 + s₂) := Real.log_nonneg (by linarith)
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hA0 : 0 ≤ A := by
    have := sub_pos.2 hs12
    have : 0 < s₂ := hs₁0.trans hs12
    positivity
  obtain ⟨M₀, hM₀⟩ := exists_nat_ge (2 * (k * A) / c₁ ^ 2)
  refine ⟨M₀, fun M _ hM x ↦ ?_⟩
  obtain ⟨s, hs, hsum⟩ := exists_sum_excess_le (src := tsrc M d) (dst := tdst M d) (planes M d)
    hs₁0 hs12
  have hs0 : 0 < s := hs₁0.trans hs.1
  obtain ⟨t', ht'0, ht'1, ht's⟩ := hinv s hs0
  have htt' : t' ≤ t := hmono ht'1 ht1 (by rw [ht's]; exact hs.2.le)
  refine le_trans ?_ (torusCorrelation_mono ht'0.le htt' ht1 _ _)
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
  -- the effect of the planes on the links
  have hB : (#(planes M d) : ℝ) * M ≤ d * (M : ℝ) ^ d := by exact_mod_cast card_planes_le
  have hE : (#(touching (tsrc M d) (tdst M d) (planes M d)) : ℝ) ≤ 2 * d * #(planes M d) := by
    exact_mod_cast card_touching_le (planes M d)
  have hlink : linkExcess M d s * M ≤ A * (M : ℝ) ^ d := by
    have h1 : (#(planes M d) * Real.log 2 +
        #(touching (tsrc M d) (tdst M d) (planes M d)) * Real.log (1 + s₂)) * M ≤
          (d * Real.log 2 + 2 * d * d * Real.log (1 + s₂)) * (M : ℝ) ^ d := by
      have h2 := mul_le_mul_of_nonneg_right hB hl2
      have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE hMpos.le) hl1
      have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB
        (by positivity : (0 : ℝ) ≤ 2 * d)) hl1
      nlinarith
    have h5 : 0 ≤ 2 * (1 + s₂) / (s₂ - s₁) := div_nonneg (by linarith) (by linarith)
    calc _ ≤ _ := mul_le_mul_of_nonneg_right hsum hMpos.le
      _ = 2 * (1 + s₂) / (s₂ - s₁) * ((#(planes M d) * Real.log 2 +
          #(touching (tsrc M d) (tdst M d) (planes M d)) * Real.log (1 + s₂)) * M) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 h5
      _ = _ := by rw [hA]; ring
  -- the mean over the translations
  have hmean : (M : ℝ) ^ d * torusCorrelation d M t' x (x + torusDisplacement M δ) =
      ∑ u : Fin d → ZMod M, torusCorrelation d M t' u (u + torusDisplacement M δ) := by
    have h1 : ∀ u : Fin d → ZMod M, torusCorrelation d M t' u (u + torusDisplacement M δ) =
        torusCorrelation d M t' x (x + torusDisplacement M δ) := fun u ↦ by
      rw [← torusCorrelation_add t' x (x + torusDisplacement M δ) (u - x)]
      congr 1 <;> abel
    simp only [h1]
    rw [sum_const, card_univ, nsmul_eq_mul]
    simp [ZMod.card]
  have hlow : (M : ℝ) ^ d * c₁ ^ 2 - shiftExcess M d s (torusDisplacement M δ) ≤
      ∑ u : Fin d → ZMod M, torusCorrelation d M t' u (u + torusDisplacement M δ) := by
    have h1 : (M : ℝ) ^ d * c₁ ^ 2 = ∑ _u : Fin d → ZMod M, c₁ ^ 2 := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      simp [ZMod.card]
    rw [h1, shiftExcess, ← sum_sub_distrib]
    refine sum_le_sum fun u _ ↦ ?_
    rw [torusCorrelation_eq ht'1, ht's, excess]
    have h2 := clusterMean_mul_le (src := tsrc M d) (dst := tdst M d) (D := plus (planes M d))
      (a := fun _ ↦ s) (fun _ ↦ hs0.le) (at' u) (at' (u + torusDisplacement M δ))
    have h3 := mul_le_mul (hjoin M s hs u) (hjoin M s hs (u + torusDisplacement M δ)) hc₁0.le
      (hc₁0.le.trans (hjoin M s hs u))
    unfold joined at h3
    linarith
  rw [← hmean] at hlow
  have h4 := hkδ M s hs.1.le
  have hMd : 0 < (M : ℝ) ^ d := pow_pos hMpos d
  have h5 : 2 * (k * A) ≤ c₁ ^ 2 * M := by
    rw [div_le_iff₀ (by positivity)] at hM₀
    have h6 : (M₀ : ℝ) ≤ M := by exact_mod_cast hM
    nlinarith [sq_nonneg c₁]
  have h6 : shiftExcess M d s (torusDisplacement M δ) * M ≤ (c₁ ^ 2 / 2 * (M : ℝ) ^ d) * M := by
    calc _ ≤ k * linkExcess M d s * M := mul_le_mul_of_nonneg_right h4 hMpos.le
      _ = k * (linkExcess M d s * M) := by ring
      _ ≤ k * (A * (M : ℝ) ^ d) := mul_le_mul_of_nonneg_left hlink hk
      _ ≤ _ := by nlinarith
  have h7 := le_of_mul_le_mul_right h6 hMpos
  refine le_of_mul_le_mul_left ?_ hMd
  linarith

end Order

end LGT.Ising

namespace LGT.GroupElement

/-- **The free energy of two static charges stays bounded** at every fixed distance in the limit of
large tori, with one bound for all distances: there is `c > 0` such that for every displacement `δ`
and all large `L`, `Z_{xy} ≥ c Z` for `y = x + δ ≠ x`, for the `ℤ₂` theory
`H = a Σ_e (1 - Θ_e) + β Σ_p (tr U_p + h.c.)` at the temperature `T`. -/
def IsDeconfining (d : ℕ) (a β T : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ δ : Fin d → ℤ, ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
    ∀ {x y : Fin d → ZMod L}, y = x + torusDisplacement L δ → x ≠ y →
    ∀ {J₀ J : Type} [Fintype J₀] [Fintype J]
      {φ₀ : J₀ → (⨂[ℂ] _ : Fin d → ZMod L, ℂ) ⊗[ℂ]
        (⨂[ℂ] _ : (Fin d → ZMod L) × Fin d, (Multiplicative (ZMod 2) →₀ ℂ))}
      {φ : J → (⨂[ℂ] v, ((YangMills.pairColour x y v).Index Unit → ℂ)) ⊗[ℂ]
        (⨂[ℂ] _ : (Fin d → ZMod L) × Fin d, (Multiplicative (ZMod 2) →₀ ℂ))}
      {ω₀ : J₀ → ℝ} {ω : J → ℝ},
      IsTorusEnergies L d (cyclicCharge 2) (cyclicWeight 2) a β φ₀ ω₀ →
      IsTorusPairEnergies L d (cyclicCharge 2) (cyclicWeight 2) a β x y φ ω →
        c * ∑ i, Real.exp (-(T⁻¹ * ω₀ i)) ≤ ∑ j, Real.exp (-(T⁻¹ * ω j))

/-- **One sharp deconfinement transition for the `ℤ₂` gauge theory.** On the tori `(ℤ/L)^d`,
`d ≥ 2`, with the electric energy `H = a Σ_e (1 - Θ_e)`, `a > 0`, and the Gauss law, there is a
number `r > 0`, dependent on `d` only, such that with `T_c = r a`

* for every `0 < T < T_c` the free energy of two static charges grows at least linearly in their
  distance, uniformly in `L`;
* for every `T > T_c` it does not, and stays bounded in the limit of large tori, with one bound for
  all distances. -/
theorem exists_sharp_transition {d : ℕ} (hd : 2 ≤ d) :
    ∃ r : ℝ, 0 < r ∧ ∀ {a T : ℝ}, 0 < a → 0 < T →
      (T < r * a → IsConfining d a 0 T) ∧
        (r * a < T → ¬ IsConfining d a 0 T ∧ IsDeconfining d a 0 T) := by
  obtain ⟨r, hr, h⟩ := exists_criticalTemperature hd
  refine ⟨r, hr, fun {a T} ha hT ↦ ⟨(h ha hT).1, fun hlt ↦ ⟨(h ha hT).2 hlt, ?_⟩⟩⟩
  obtain ⟨T₀, hT₀, hT₀T⟩ := exists_between hlt
  have hT₀0 : 0 < T₀ := (mul_pos hr ha).trans hT₀
  have h1 : ¬ Decays d (Real.exp (-(2 * (T₀⁻¹ * a)))) := fun h2 ↦
    (h ha hT₀0).2 hT₀ ((isConfining_iff ha hT₀0).2 h2)
  have h2 : T⁻¹ * a < T₀⁻¹ * a := mul_lt_mul_of_pos_right (inv_strictAnti₀ hT₀0 hT₀T) ha
  have hs : 0 < T⁻¹ * a := by positivity
  obtain ⟨c, hc, h3⟩ := Ising.exists_order_of_not_decays (Real.exp_pos _)
    (Real.exp_lt_exp.2 (by linarith : -(2 * (T₀⁻¹ * a)) < -(2 * (T⁻¹ * a))))
    (Real.exp_lt_one_iff.2 (by linarith)) h1
  refine ⟨c, hc, fun δ ↦ ?_⟩
  obtain ⟨L₀, h4⟩ := h3 δ
  refine ⟨L₀, fun L _ hL x y hy hxy J₀ J _ _ φ₀ φ ω₀ ω h₀ h₅ ↦ ?_⟩
  obtain ⟨hZ, h6⟩ := IsPairEnergies.sum_exp_eq_mean hs.le hxy (isTorusEnergies_zero.1 h₀)
    (isTorusPairEnergies_zero.1 h₅)
  rw [h6]
  refine mul_le_mul_of_nonneg_right ?_ hZ.le
  have h7 := h4 L hL x
  rw [← hy] at h7
  exact h7

end LGT.GroupElement

end
