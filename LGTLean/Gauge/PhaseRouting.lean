/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.LatticeSum
import LGTLean.Gauge.PhasePatch
import LGTLean.Gauge.SpanningOrder
import LGTLean.Gauge.Sublattice
import LGTLean.Net.HeatBathBarrier

/-!
# Routing auxiliary phase updates through physical paths

Give each auxiliary link a path in the physical lattice. Multiplying
along the path with the signs of its flow preserves the prescribed
divergences. The original link variables are still present, so projection
to the physical lattice also preserves the reference Haar law.

Connected patches project to connected patches, with size controlled by
route length and overlap by congestion. Thus a block entropy inequality
on the larger system can be used on the original one, including for
densities that depend on the full configuration.
-/

noncomputable section

open Finset MeasureTheory

namespace LGT.Lattice

open AngleModel HeatBath

variable {V E F : Type*} {Λ : Lattice V E} {Γ : Lattice V F}
  {x y z : V} {S : Finset V} {T U : Finset E} {B : Finset F}

section Geometry

variable [DecidableEq E]

/-- Path connectedness using only the indicated links. -/
def Linked (Λ : Lattice V E) (T : Finset E) (x y : V) : Prop :=
  ∃ p : Λ.Path x y, p.links ⊆ T

namespace Linked

theorem refl (Λ : Lattice V E) (T : Finset E) (x : V) : Λ.Linked T x x :=
  ⟨.nil _, empty_subset _⟩

theorem symm (h : Λ.Linked T x y) : Λ.Linked T y x := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, by rwa [Path.links_reverse]⟩

theorem trans (h : Λ.Linked T x y) (g : Λ.Linked T y z) : Λ.Linked T x z := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := g
  exact ⟨p.append q, by rw [Path.links_append]; exact union_subset hp hq⟩

theorem mono (h : Λ.Linked T x y) (ht : T ⊆ U) : Λ.Linked U x y :=
  let ⟨p, hp⟩ := h
  ⟨p, hp.trans ht⟩

theorem single (Λ : Lattice V E) {e : E} (he : e ∈ T) : Λ.Linked T (Λ.src e) (Λ.dst e) :=
  ⟨.forward e (.nil _), singleton_subset_iff.mpr he⟩

theorem along (p : Λ.Path x y) (hp : p.links ⊆ T) {e : E} (he : e ∈ p.links) :
    Λ.Linked T x (Λ.src e) ∧ Λ.Linked T x (Λ.dst e) := by
  induction p with
  | nil => exact (notMem_empty e he).elim
  | forward f p ih =>
    have hf := Linked.single Λ (hp (mem_insert_self f _))
    rcases mem_insert.mp he with rfl | h
    · exact ⟨.refl _ _ _, hf⟩
    · obtain ⟨ha, hb⟩ := ih ((subset_insert f _).trans hp) h
      exact ⟨hf.trans ha, hf.trans hb⟩
  | backward f p ih =>
    have hf := (Linked.single Λ (hp (mem_insert_self f _))).symm
    rcases mem_insert.mp he with rfl | h
    · exact ⟨hf, .refl _ _ _⟩
    · obtain ⟨ha, hb⟩ := ih ((subset_insert f _).trans hp) h
      exact ⟨hf.trans ha, hf.trans hb⟩

end Linked

/-- Links used to realize a set of updates. -/
def routed (p : ∀ e, Λ.Path (Γ.src e) (Γ.dst e)) (B : Finset F) : Finset E :=
  B.biUnion fun e ↦ (p e).links

theorem links_subset_routed (p : ∀ e, Λ.Path (Γ.src e) (Γ.dst e)) {f : F} (hf : f ∈ B) :
    (p f).links ⊆ routed p B := fun _ he ↦ mem_biUnion.mpr ⟨f, hf, he⟩

theorem card_routed_le (p : ∀ e, Λ.Path (Γ.src e) (Γ.dst e)) {k : ℕ}
    (hk : ∀ f ∈ B, (p f).length ≤ k) : #(routed p B) ≤ #B * k := by
  refine card_biUnion_le.trans ((sum_le_sum fun f hf ↦
    (p f).card_links_le_length.trans (hk f hf)).trans ?_)
  rw [sum_const, smul_eq_mul]

theorem overlap_routed_le [Fintype F] [DecidableEq F] {ι : Type*}
    (p : ∀ e, Λ.Path (Γ.src e) (Γ.dst e)) {I : Finset ι} {D : ι → Finset F} {k d : ℕ}
    (hp : ∀ e, #{f | e ∈ (p f).links} ≤ k) (hd : ∀ f, #{i ∈ I | f ∈ D i} ≤ d) (e : E) :
    #{i ∈ I | e ∈ routed p (D i)} ≤ k * d := by
  classical
  let A := univ.filter fun f ↦ e ∈ (p f).links
  have hs : {i ∈ I | e ∈ routed p (D i)} ⊆ A.biUnion (fun f ↦ I.filter fun i ↦ f ∈ D i) := by
    intro i hi
    obtain ⟨hi, he⟩ := mem_filter.mp hi
    obtain ⟨f, hf, he⟩ := mem_biUnion.mp he
    exact mem_biUnion.mpr ⟨f, mem_filter.mpr ⟨mem_univ _, he⟩, mem_filter.mpr ⟨hi, hf⟩⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans ((sum_le_sum fun f _ ↦ hd f).trans ?_))
  rw [sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (hp e)

variable [DecidableEq F]

theorem Linked.routed_path (h : Γ.Linked B x y) (p : ∀ e, Λ.Path (Γ.src e) (Γ.dst e)) :
    Λ.Linked (routed p B) x y := by
  obtain ⟨q, hq⟩ := h
  induction q with
  | nil => exact .refl _ _ _
  | forward f q ih =>
    have hf : Λ.Linked (routed p B) (Γ.src f) (Γ.dst f) :=
      ⟨p f, links_subset_routed p (hq (mem_insert_self _ _))⟩
    exact hf.trans (ih ((subset_insert f _).trans hq))
  | backward f q ih =>
    have hf : Λ.Linked (routed p B) (Γ.src f) (Γ.dst f) :=
      ⟨p f, links_subset_routed p (hq (mem_insert_self _ _))⟩
    exact hf.symm.trans (ih ((subset_insert f _).trans hq))

variable [DecidableEq V]

/-- Include any intermediate vertices of the physical paths. -/
theorem Patch.routed_patch (h : Γ.Patch S B) (p : ∀ e, Λ.Path (Γ.src e) (Γ.dst e)) :
    Λ.Patch (S ∪ Λ.endpoints (routed p B)) (routed p B) := by
  let U := routed p B
  have ha (v : V) (hv : v ∈ S ∪ Λ.endpoints U) : ∃ x ∈ S, Λ.Linked U x v := by
    rcases mem_union.mp hv with hv | hv
    · exact ⟨v, hv, .refl _ _ _⟩
    have he (e : E) (he : e ∈ U) :
        ∃ x ∈ S, Λ.Linked U x (Λ.src e) ∧ Λ.Linked U x (Λ.dst e) := by
      obtain ⟨f, hf, hfe⟩ := mem_biUnion.mp he
      exact ⟨Γ.src f, (h.ends f hf).1, Linked.along (p f) (links_subset_routed p hf) hfe⟩
    rcases mem_union.mp hv with hm | hm <;> obtain ⟨e, he', rfl⟩ := mem_image.mp hm <;>
      obtain ⟨x, hx, h₁, h₂⟩ := he e he'
    · exact ⟨x, hx, h₁⟩
    · exact ⟨x, hx, h₂⟩
  constructor
  · intro e he
    exact ⟨mem_union_right _ (mem_union_left _ (mem_image_of_mem _ he)),
      mem_union_right _ (mem_union_right _ (mem_image_of_mem _ he))⟩
  · intro v hv w hw
    obtain ⟨x, hx, h₁⟩ := ha v hv
    obtain ⟨y, hy, h₂⟩ := ha w hw
    exact h₁.symm.trans ((Linked.routed_path (h.connected x hx y hy) p).trans h₂)

end Geometry

section Transport

variable [DecidableEq E] [Fintype F]

/-- Push the link phases forward by the integer flows of the paths. -/
def routePhase (p : ∀ f, Λ.Path (Γ.src f) (Γ.dst f)) : C(F → Circle, E → Circle) where
  toFun x := ∏ f, fun e ↦ x f ^ (p f).flow e
  continuous_toFun := by
    refine continuous_finsetProd _ fun f _ ↦ continuous_pi fun e ↦ ?_
    exact (continuous_apply f).zpow _

theorem routePhase_apply (p : ∀ f, Λ.Path (Γ.src f) (Γ.dst f)) (x : F → Circle) (e : E) :
    routePhase p x e = ∏ f, x f ^ (p f).flow e := by
  simp [routePhase]

theorem routePhase_local (p : ∀ f, Λ.Path (Γ.src f) (Γ.dst f)) (x y : F → Circle)
    (h : ∀ f ∉ B, x f = y f) (e : E) (he : e ∉ routed p B) :
    routePhase p x e = routePhase p y e := by
  rw [routePhase_apply, routePhase_apply]
  refine prod_congr rfl fun f _ ↦ ?_
  by_cases hf : f ∈ B
  · have hp : e ∉ (p f).links := fun g ↦ he (links_subset_routed p hf g)
    rw [(p f).flow_eq_zero_of_notMem_links hp, zpow_zero, zpow_zero]
  · rw [h f hf]

variable [DecidableEq V] [Fintype E]

omit [Fintype F] in
private theorem divergence_path_power (p : Λ.Path x y) (a : Circle) (v : V) :
    Λ.circleDivergence v (fun e ↦ a ^ p.flow e) =
      (if x = v then a else 1) / if y = v then a else 1 := by
  change Additive.toMul (Λ.divergence (fun e ↦ p.flow e • Additive.ofMul a) v) = _
  rw [divergence_zsmul_right, Path.divergence_flow, sub_smul, ite_smul, ite_smul,
    one_smul, zero_smul]
  simp [apply_ite Additive.toMul]

/-- Conservation of all phase observables under routing. -/
theorem phaseField_routePhase (p : ∀ f, Λ.Path (Γ.src f) (Γ.dst f))
    (Q : V → Circle) (x : F → Circle) :
    Λ.phaseField Q (routePhase p x) = Γ.phaseField Q x := by
  ext v : 1
  rw [phaseField, phaseField, Γ.circleDivergence_eq]
  simp only [routePhase, ContinuousMap.coe_mk, map_prod, divergence_path_power, prod_div_distrib]

end Transport

/-- Realize every original link by itself, and each auxiliary link
by the specified physical path. -/
def extendedRoutes (p : ∀ f, Λ.Path (Γ.src f) (Γ.dst f)) :
    ∀ z, Λ.Path ((Λ.sum Γ).src z) ((Λ.sum Γ).dst z)
  | .inl e => .forward e (.nil _)
  | .inr f => p f

section Projection

variable [DecidableEq E] [Fintype E] [Fintype F]
  (p : ∀ f, Λ.Path (Γ.src f) (Γ.dst f))

private def raw : E ↪ E ⊕ F := ⟨Sum.inl, Sum.inl_injective⟩

private theorem routePhase_slice (x : E ⊕ F → Circle) (y : E → Circle) :
    routePhase (extendedRoutes p) (slice raw x y) =
      y * routePhase p (fun f ↦ x (Sum.inr f)) := by
  funext e
  have ha (i : E) : slice raw x y (Sum.inl i) = y i := slice_apply raw x y i
  have hb (f : F) : slice raw x y (Sum.inr f) = x (Sum.inr f) :=
    slice_outside raw x y _ (by simp [raw])
  rw [routePhase_apply, Fintype.prod_sum_type, Pi.mul_apply, routePhase_apply]
  simp only [ha, hb, extendedRoutes, Path.flow, Pi.add_apply, Pi.zero_apply, add_zero]
  rw [prod_eq_single e]
  · simp
  · intro b _ hb'
    simp [Ne.symm hb']
  · simp

variable (ν : Measure Circle) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

/-- The raw links alone provide the full Haar law. -/
theorem mean_routePhase (f : C(E → Circle, ℝ)) :
    mean (fun _ ↦ ν) (f.comp (routePhase (extendedRoutes p))) = mean (fun _ ↦ ν) f := by
  classical
  let A : Finset (E ⊕ F) := univ.image raw
  have he : resample (fun _ ↦ ν) A (f.comp (routePhase (extendedRoutes p))) =
      mean (fun _ ↦ ν) f • (1 : C(E ⊕ F → Circle, ℝ)) := by
    ext x
    rw [show A = univ.image raw from rfl, resample_slice, smul_apply, one_apply,
      smul_eq_mul, mul_one, ← mean_translate ν (routePhase p (fun i ↦ x (Sum.inr i))) f]
    exact congrArg (mean (fun _ ↦ ν)) (ContinuousMap.ext fun y ↦
      congrArg f (routePhase_slice p x y))
  rw [← mean_resample _ A, he, map_smul]
  simp [mean]

/-- Project any entropy factorization from the augmented graph to
physical patches made from the paths of its updated links. -/
theorem blockEntropy_routePhase [DecidableEq V] [Fintype V] [DecidableEq F]
    {ι : Type*} {I : Finset ι} {D : ι → Finset (E ⊕ F)} {K : ℝ}
    {Q : V → Circle} {a : C(Circle, ℝ)} {w : Circle → ℝ} {β B : ℝ}
    {hw : PhaseBounds a w β B} (hK : 0 ≤ K)
    (h : (hw.density (Λ.sum Γ) Q).BlockEntropy (fun _ ↦ ν) I D K) :
    (hw.density Λ Q).BlockEntropy (fun _ ↦ ν) I (fun i ↦ routed (extendedRoutes p) (D i)) K := by
  have he : hw.density (Λ.sum Γ) Q =
      (hw.density Λ Q).precompose (routePhase (extendedRoutes p)) := by
    apply Weight.ext
    ext x
    change (∏ v, w ((Λ.sum Γ).phaseField Q x v)) =
      ∏ v, w (Λ.phaseField Q (routePhase (extendedRoutes p) x) v)
    rw [phaseField_routePhase]
  rw [he] at h
  exact h.transfer hK (mean_routePhase p ν) fun i _ x y ↦
    routePhase_local (extendedRoutes p) x y

end Projection

section Flat

variable [DecidableEq V] [Fintype V] [Fintype F]
  (ν : Measure Circle) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  {a : C(Circle, ℝ)} {w : Circle → ℝ} {β b : ℝ}

/-- The integral depends on the background only through its product. -/
theorem mean_phase_eq (p : ∀ v, Γ.Path v x) (hw : PhaseBounds a w β b)
    {Q R : V → Circle} (h : ∏ v, Q v = ∏ v, R v) :
    mean (fun _ ↦ ν) (hw.density Γ Q).val = mean (fun _ ↦ ν) (hw.density Γ R).val := by
  obtain ⟨y, hy⟩ := exists_phaseField p h
  rw [← mean_translate ν y (hw.density Γ R).val]
  apply congrArg
  ext z
  change (∏ v, w (Γ.phaseField Q z v)) = ∏ v, w (Γ.phaseField R (z * y) v)
  rw [mul_comm z]
  exact prod_congr rfl (fun v _ ↦ by rw [phaseField_mul, hy]; rfl)

variable [DecidableEq E] [Fintype E]

/-- Integrating the links of a connected spanning subgraph removes all
dependence on the remaining links. -/
theorem resample_spanning {j : F ↪ E}
    (h : Λ.Subgraph Γ (Function.Embedding.refl V) j) (p : ∀ v, Γ.Path v x)
    (Q : V → Circle) (hw : PhaseBounds a w β b) (z : E → Circle) :
    resample (fun _ ↦ ν) (univ.image j) (hw.density Λ Q).val z =
      mean (fun _ ↦ ν) (hw.density Γ Q).val := by
  rw [resample_slice, ← mean_phase_eq ν p hw (Λ.prod_phaseField Q (slice j z 1))]
  apply congrArg
  ext y
  change (∏ v, w (Λ.phaseField Q (slice j z y) v)) =
    ∏ v, w (Γ.phaseField (Λ.phaseField Q (slice j z 1)) y v)
  exact prod_congr rfl (fun v _ ↦ congrArg w (h.phaseField Q z y v))

end Flat

namespace SpanningOrder

variable [Fintype V] [DecidableEq E] (O : Λ.SpanningOrder)

/-- The auxiliary chain, with the closing path omitted. -/
def chain : Lattice V (Fin (Fintype.card V - 1)) :=
  ⟨fun i ↦ O.vertex i.val, fun i ↦ O.vertex (i.val + 1)⟩

/-- The augmented lattice keeps every physical link. -/
abbrev augmented := Λ.sum O.chain

private def back : ∀ k : ℕ, k < Fintype.card V → O.chain.Path (O.vertex k) (O.vertex 0)
  | 0, _ => .nil _
  | k + 1, h => .backward (⟨k, by omega⟩ : Fin (Fintype.card V - 1))
      (back k (by omega))

def chainPath (v : V) : O.chain.Path v (O.vertex 0) :=
  (O.back (O.rank v) (O.lt v)).cast (O.vertex_rank v) rfl

/-- The physical realization of every augmented link. -/
def paths : ∀ z, Λ.Path (O.augmented.src z) (O.augmented.dst z) :=
  extendedRoutes (Γ := O.chain) O.step

theorem path_length (z) : (O.paths z).length ≤ 3 := by
  cases z with
  | inl e => exact (by decide : 1 ≤ 3)
  | inr i => exact O.length i

variable [Fintype E]

theorem path_load (e : E) : #{z | e ∈ (O.paths z).links} ≤ 3 := by
  rw [card_filter, Fintype.sum_sum_type]
  have he : (∑ i : E, if e ∈ (O.paths (.inl i)).links then 1 else 0 : ℕ) = 1 := by
    simp [paths, extendedRoutes, Path.links]
  rw [he]
  have h := O.congestion e
  rw [card_filter] at h
  exact (Nat.add_le_add_left h 1).trans (by decide)

variable [DecidableEq V] {a : C(Circle, ℝ)} {w : Circle → ℝ} {β b : ℝ}
  (ν : Measure Circle) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

/-- In the auxiliary system the raw configuration has a flat marginal. -/
theorem flat (Q : V → Circle) (hw : PhaseBounds a w β b)
    (A : Finset (E ⊕ Fin (Fintype.card V - 1))) :
    Off A (resample (fun _ ↦ ν) (univ.image Sum.inr)
      (hw.density O.augmented Q).val) := by
  let j : Fin (Fintype.card V - 1) ↪ E ⊕ Fin (Fintype.card V - 1) :=
    ⟨Sum.inr, Sum.inr_injective⟩
  have h : O.augmented.Subgraph O.chain (Function.Embedding.refl V) j :=
    ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  intro x y _
  exact (resample_spanning ν h O.chainPath Q hw x).trans
    (resample_spanning ν h O.chainPath Q hw y).symm

/-- Project the entire family with simultaneous control of patch size,
connectivity and overlap, independently of the physical graph size. -/
theorem transfer {ι : Type*} {I : Finset ι}
    {D : ι → Finset (E ⊕ Fin (Fintype.card V - 1))} {K : ℝ} {d k N M : ℕ}
    {Q : V → Circle} {hw : PhaseBounds a w β b} (hK : 0 ≤ K)
    (h : (hw.density O.augmented Q).BlockEntropy (fun _ ↦ ν) I D K)
    (hd : ∀ z, #{i ∈ I | z ∈ D i} ≤ d)
    (hp : ∀ i ∈ I, ∃ S, O.augmented.Patch S (D i) ∧ k ≤ #S ∧ #S ≤ N ∧ #(D i) ≤ M) :
    ∃ U : ι → Finset E, (hw.density Λ Q).BlockEntropy (fun _ ↦ ν) I U K ∧
      (∀ e, #{i ∈ I | e ∈ U i} ≤ 3 * d) ∧
      (∀ i ∈ I, ∃ S, Λ.Patch S (U i) ∧ k ≤ #S ∧ #S ≤ N + 6 * M ∧ #(U i) ≤ 3 * M) := by
  refine ⟨_, blockEntropy_routePhase (Γ := O.chain) O.step ν hK h,
    overlap_routed_le O.paths O.path_load hd, fun i hi ↦ ?_⟩
  obtain ⟨S, hs, hk, hn, hm⟩ := hp i hi
  let T := routed O.paths (D i)
  have ht : #T ≤ 3 * M :=
    (card_routed_le O.paths (B := D i) (fun z _ ↦ O.path_length z)).trans (by
      rw [mul_comm]; exact Nat.mul_le_mul_left _ hm)
  refine ⟨_, hs.routed_patch O.paths, hk.trans (card_le_card subset_union_left), ?_, ht⟩
  refine (card_union_le _ _).trans (add_le_add hn ?_)
  change #(T.image Λ.src ∪ T.image Λ.dst) ≤ 6 * M
  exact ((card_union_le _ _).trans (add_le_add card_image_le card_image_le)).trans (by omega)

end SpanningOrder

end LGT.Lattice
