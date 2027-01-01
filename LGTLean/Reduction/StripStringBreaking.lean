/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ColourChainBasis
import LGTLean.Reduction.SpinHalfStringBreaking
import LGTLean.Reduction.StripString

/-!
# The breaking of a string of fermions with any number of colours

The chains of diagrams between two static charges, with the hops of
`LGT.StripPaths.hopMatrix`, are a model of a string that breaks in the sense of
`LGT.StringBreaking.IsModel` (`LGT.StripString.isModel`). So near the resonance, where the energy of
the string is that of two quarks, there is a mass at which the string goes over into the broken
string almost completely (`LGT.StripString.exists_breaking`), and away from the resonance the string
stays for all times (`LGT.StripString.survival_ge`).

The hops are bounded as a form: a hop has the norm at most `N` (`LGT.StripString.HopBound`), and it
vanishes on the chains without quarks at one end of its link. For the fermions the bound follows
from the canonical relations (`LGT.StripString.hopBound`).

The statements mention no gauge theory; the file moves to QICLean.
-/

open Finset ManyBody
open scoped ComplexConjugate ComplexOrder

namespace LGT

namespace StripString

open StripPaths TwoLevel

noncomputable section

variable {N m : ℕ}

/-! ### The norm of a hop -/

/-- The hops between the inner vertices and their transposes have the norm at most `N`. -/
def HopBound (N m : ℕ) : Prop := ∀ v, v + 1 < 2 * m + 4 → ∀ f : Chains N m → ℝ,
  ∑ y, (∑ x, hopMatrix N (2 * m + 4) (m + 2) v y x * f x) ^ 2 ≤ N ^ 2 * ∑ x, f x ^ 2 ∧
  ∑ y, (∑ x, hopMatrix N (2 * m + 4) (m + 2) v x y * f x) ^ 2 ≤ N ^ 2 * ∑ x, f x ^ 2

section Fermions

variable {F V α κ : Type*} [AddCommGroup F] [Module ℂ F] [Fintype α]
  {cd c : V → α → Module.End ℂ F} {Ω : F} {e : ℕ → V} {b : Module.Basis κ ℂ F}

open SpinHalfChain

/-- The square of the norm of a sum of vectors. -/
theorem normSq_sum_le {ι : Type*} (s : Finset ι) (z : ι → F) :
    normSq b (∑ i ∈ s, z i) ≤ #s * ∑ i ∈ s, normSq b (z i) := by
  classical
  have h1 : ∀ i j, 2 * (basisInner b (z i) (z j)).re ≤ normSq b (z i) + normSq b (z j) :=
    fun i j ↦ by
      have := two_mul_re_basisInner_le (b := b) (z i) (z j) one_pos
      rwa [div_one, one_mul] at this
  have h2 : normSq b (∑ i ∈ s, z i) = ∑ i ∈ s, ∑ j ∈ s, (basisInner b (z i) (z j)).re := by
    rw [normSq, map_sum (basisInner b), LinearMap.sum_apply, Complex.re_sum]
    exact sum_congr rfl fun i _ ↦ by rw [map_sum, Complex.re_sum]
  have h3 : ∑ i ∈ s, ∑ j ∈ s, (normSq b (z i) + normSq b (z j)) =
      2 * (#s * ∑ i ∈ s, normSq b (z i)) := by
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    ring
  have h4 := sum_le_sum fun i (_ : i ∈ s) ↦ sum_le_sum fun j (_ : j ∈ s) ↦ h1 i j
  simp only [← mul_sum] at h4
  rw [h3, ← h2] at h4
  linarith

/-- **The norm of a hop of fermions with `N` colours is at most `N`.** -/
theorem normSq_colourHop_le (hb : ∀ v a, IsAdjoint b (c v a) (cd v a)) (h : IsFermion cd c Ω)
    (u v : V) (x : F) :
    normSq b (ColourChain.colourHop cd c u v x) ≤ (Fintype.card α : ℝ) ^ 2 * normSq b x := by
  have h1 : ∀ a, normSq b (cd u a (c v a x)) ≤ normSq b x := fun a ↦ by
    have h2 := normSq_c_add_normSq_cd hb h u a (c v a x)
    have h3 := normSq_c_add_normSq_cd hb h v a x
    linarith [normSq_nonneg (b := b) (c u a (c v a x)), normSq_nonneg (b := b) (cd v a x)]
  rw [ColourChain.colourHop, LinearMap.sum_apply]
  refine (normSq_sum_le _ _).trans ?_
  have h2 : ∑ a, normSq b ((cd u a * c v a) x) ≤ Fintype.card α * normSq b x := by
    refine (sum_le_card_nsmul _ _ _ fun a _ ↦ h1 a).trans (le_of_eq ?_)
    rw [card_univ, nsmul_eq_mul]
  rw [card_univ, sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)

/-- The norm of a real combination of the vectors of a basis of chains of diagrams. -/
theorem normSq_combination {n k : ℕ} {T R num : ℕ → Module.End ℂ F}
    {φ : Chain N n k → F} (hφ : IsChainBasis b T R num φ) (f : Chain N n k → ℝ) :
    normSq b (∑ x, (f x : ℂ) • φ x) = ∑ x, f x ^ 2 := by
  classical
  have h1 : ∀ x, basisInner b (φ x) (∑ z, (f z : ℂ) • φ z) = f x := fun x ↦ by
    rw [map_sum, sum_eq_single x]
    · rw [map_smul, hφ.inner_self, smul_eq_mul, mul_one]
    · intro z _ hz
      rw [map_smul, hφ.inner_ne x z (Ne.symm hz), smul_zero]
    · exact fun h ↦ absurd (mem_univ _) h
  rw [normSq]
  rw [map_sum (basisInner b), LinearMap.sum_apply, Complex.re_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [map_smulₛₗ, LinearMap.smul_apply, h1, Complex.conj_ofReal, smul_eq_mul, ← Complex.ofReal_mul,
    Complex.ofReal_re, sq]

/-- **The bound of the hops from a realization by fermions.** -/
theorem hopBound (hb : ∀ v a, IsAdjoint b (c v a) (cd v a)) (h : IsFermion cd c Ω)
    {num : ℕ → Module.End ℂ F} {φ : Chains (Fintype.card α) m → F}
    (hφ : IsChainBasis b (ColourChain.left cd c e) (ColourChain.right cd c e) num φ) :
    HopBound (Fintype.card α) m := by
  intro v hv f
  have key : ∀ (T : Module.End ℂ F) (E : Matrix (Chains (Fintype.card α) m)
      (Chains (Fintype.card α) m) ℝ), (∀ x, T (φ x) = ∑ y, (E y x : ℂ) • φ y) →
      (∀ x, normSq b (T x) ≤ (Fintype.card α : ℝ) ^ 2 * normSq b x) →
      ∑ y, (∑ x, E y x * f x) ^ 2 ≤ (Fintype.card α : ℝ) ^ 2 * ∑ x, f x ^ 2 := fun T E hT hn ↦ by
    have h1 := hn (∑ x, (f x : ℂ) • φ x)
    have h2 : T (∑ x, (f x : ℂ) • φ x) = ∑ y, ((∑ x, E y x * f x : ℝ) : ℂ) • φ y := by
      rw [map_sum]
      simp only [map_smul, hT, smul_sum, smul_smul]
      rw [sum_comm]
      refine sum_congr rfl fun y _ ↦ ?_
      rw [← sum_smul]
      congr 1
      push_cast
      exact sum_congr rfl fun x _ ↦ mul_comm _ _
    rwa [h2, normSq_combination hφ, normSq_combination hφ] at h1
  exact ⟨key _ _ (hφ.hop v hv) (normSq_colourHop_le hb h _ _),
    key _ (hopMatrix _ _ _ v).transpose (hφ.hop_reverse v hv) (normSq_colourHop_le hb h _ _)⟩

theorem hopBound_of_card (hb : ∀ v a, IsAdjoint b (c v a) (cd v a)) (h : IsFermion cd c Ω)
    (hN : Fintype.card α = N) {num : ℕ → Module.End ℂ F} {φ : Chains N m → F}
    (hφ : IsChainBasis b (ColourChain.left cd c e) (ColourChain.right cd c e) num φ) :
    HopBound N m := by
  subst hN
  exact hopBound hb h hφ

end Fermions

/-! ### The model -/

variable [NeZero N]

instance : Fintype (sector N m) := Fintype.ofFinite _

instance : DecidableEq (sector N m) := Classical.decEq _

/-- The amplitudes of the hops between the chains of the sector, with the absolute values `w v` for
the link from `v` to `v + 1`. -/
def hops (N m : ℕ) [NeZero N] (w : ℕ → ℝ) : Matrix (sector N m) (sector N m) ℝ :=
  Matrix.of fun x y ↦ ∑ v ∈ Ico 1 (2 * m + 2), w v *
    (hopMatrix N (2 * m + 4) (m + 2) v x.val y.val + hopMatrix N (2 * m + 4) (m + 2) v y.val x.val)

theorem hops_apply (w : ℕ → ℝ) (x y : sector N m) : hops N m w x y =
    ∑ v ∈ Ico 1 (2 * m + 2), w v * (hopMatrix N (2 * m + 4) (m + 2) v x.val y.val +
      hopMatrix N (2 * m + 4) (m + 2) v y.val x.val) := rfl

theorem hops_term_nonneg {w : ℕ → ℝ} (hw : ∀ v, 1 ≤ v → v ≤ 2 * m + 1 → 0 ≤ w v)
    (x y : sector N m) : ∀ v ∈ Ico 1 (2 * m + 2),
      0 ≤ w v * (hopMatrix N (2 * m + 4) (m + 2) v x.val y.val +
        hopMatrix N (2 * m + 4) (m + 2) v y.val x.val) := fun v hv ↦ by
  have := mem_Ico.1 hv
  exact mul_nonneg (hw v this.1 (by omega))
    (add_nonneg (hopMatrix_nonneg _ _ _) (hopMatrix_nonneg _ _ _))

omit [NeZero N] in
/-- The hop from `v + 1` to `v` creates or annihilates a pair of quarks. -/
theorem quarks_of_hopMatrix {v : ℕ} {x y : Chains N m}
    (h : hopMatrix N (2 * m + 4) (m + 2) v y x ≠ 0) :
    (v % 2 = 1 → quarks x.val v ≠ 0 ∧ quarks x.val (v + 1) ≠ 0) ∧
      (v % 2 = 0 → quarks y.val v ≠ 0 ∧ quarks y.val (v + 1) ≠ 0) := by
  rw [hopMatrix, Matrix.of_apply] at h
  obtain ⟨r, -, hr⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨h1, h2⟩ := rowHop_ne_zero hr
  have hfull : ∀ (z : ℕ → Finset (Fin N)) (u : ℕ), r ∉ z u → #(z u) < N := fun z u hz ↦ by
    have h4 : z u ⊂ univ := ssubset_univ_iff.2 fun h ↦ hz (by rw [h]; exact mem_univ r)
    have h3 := card_lt_card h4
    rwa [card_univ, Fintype.card_fin] at h3
  have hempty : ∀ (z : ℕ → Finset (Fin N)) (u : ℕ), r ∈ z u → 0 < #(z u) := fun z u hz ↦
    card_pos.2 ⟨r, hz⟩
  constructor
  · intro hv
    have h3 := hfull _ _ h1.2
    have h4 := hempty _ _ h1.1
    rw [quarks, quarks, ite_eq_left hv, ite_eq_right (by omega)]
    omega
  · intro hv
    have h5 := h1.up
    rw [← h2] at h5
    have h3 := hfull _ _ h5.2
    have h4 := hempty _ _ h5.1
    rw [quarks, quarks, ite_eq_right (by omega), ite_eq_left (by omega)]
    omega

/-- **The form of a hop** is bounded by the weight of the chains with quarks at both ends of the
link. -/
theorem two_mul_form_le (hB : HopBound N m) {v : ℕ} (hv : v + 1 < 2 * m + 4) {η : ℝ} (hη : 0 < η)
    (f : Chains N m → ℝ) :
    2 * ∑ y, ∑ x, hopMatrix N (2 * m + 4) (m + 2) v y x * (f y * f x) ≤
      ∑ x, ((if quarks x.val v ≠ 0 ∧ quarks x.val (v + 1) ≠ 0 then (N : ℝ) ^ 2 / η else 0) + η) *
        f x ^ 2 := by
  classical
  set q : Chains N m → Prop := fun x ↦ quarks x.val v ≠ 0 ∧ quarks x.val (v + 1) ≠ 0 with hq
  set g : Chains N m → ℝ := fun x ↦ if q x then f x else 0 with hg
  have hgn : ∑ x, g x ^ 2 = ∑ x, (if q x then 1 else 0) * f x ^ 2 := sum_congr rfl fun x _ ↦ by
    simp only [hg]
    split_ifs <;> simp
  -- the inequality of Cauchy and Schwarz with weights
  have hmain : ∀ E : Matrix (Chains N m) (Chains N m) ℝ,
      ∑ y, (∑ x, E y x * g x) ^ 2 ≤ N ^ 2 * ∑ x, g x ^ 2 →
      2 * ∑ y, f y * ∑ x, E y x * g x ≤
        ∑ x, ((if q x then (N : ℝ) ^ 2 / η else 0) + η) * f x ^ 2 := fun E hE ↦ by
    have h1 : ∀ y, 2 * (f y * ∑ x, E y x * g x) ≤ η * f y ^ 2 + (∑ x, E y x * g x) ^ 2 / η :=
      fun y ↦ by
        have h2 := sq_nonneg (η * f y - ∑ x, E y x * g x)
        rw [← sub_nonneg]
        have h3 : η * f y ^ 2 + (∑ x, E y x * g x) ^ 2 / η - 2 * (f y * ∑ x, E y x * g x) =
            (η * f y - ∑ x, E y x * g x) ^ 2 / η := by
          field_simp
          ring
        rw [h3]
        positivity
    rw [mul_sum]
    refine (sum_le_sum fun y _ ↦ h1 y).trans ?_
    rw [sum_add_distrib, ← sum_div]
    have h2 : (∑ y, (∑ x, E y x * g x) ^ 2) / η ≤ N ^ 2 * (∑ x, g x ^ 2) / η := by gcongr
    refine (add_le_add le_rfl h2).trans (le_of_eq ?_)
    rw [hgn, mul_sum, sum_div, ← sum_add_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    split_ifs
    · field_simp
      ring
    · ring
  rcases Nat.mod_two_eq_zero_or_one v with hv2 | hv2
  · have h1 : ∑ y, ∑ x, hopMatrix N (2 * m + 4) (m + 2) v y x * (f y * f x) =
        ∑ x, f x * ∑ y, (hopMatrix N (2 * m + 4) (m + 2) v).transpose x y * g y := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun y _ ↦ ?_
      rw [Matrix.transpose_apply]
      by_cases h2 : hopMatrix N (2 * m + 4) (m + 2) v y x = 0
      · simp [h2]
      · rw [show g y = f y from ite_eq_left ((quarks_of_hopMatrix h2).2 hv2)]
        ring
    rw [h1]
    exact hmain _ (hB v hv g).2
  · have h1 : ∑ y, ∑ x, hopMatrix N (2 * m + 4) (m + 2) v y x * (f y * f x) =
        ∑ y, f y * ∑ x, hopMatrix N (2 * m + 4) (m + 2) v y x * g x := by
      refine sum_congr rfl fun y _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun x _ ↦ ?_
      by_cases h2 : hopMatrix N (2 * m + 4) (m + 2) v y x = 0
      · simp [h2]
      · rw [show g x = f x from ite_eq_left ((quarks_of_hopMatrix h2).1 hv2)]
        ring
    rw [h1]
    exact hmain _ (hB v hv g).1

/-- The form of a hop on the sector. -/
theorem two_mul_form_sector_le (hB : HopBound N m) {v : ℕ} (hv : v + 1 < 2 * m + 4) {η : ℝ}
    (hη : 0 < η) (f : sector N m → ℝ) :
    ∑ x, ∑ z, (hopMatrix N (2 * m + 4) (m + 2) v x.val z.val +
        hopMatrix N (2 * m + 4) (m + 2) v z.val x.val) * (f x * f z) ≤
      ∑ x : sector N m, ((if quarks x.val.val v ≠ 0 ∧ quarks x.val.val (v + 1) ≠ 0 then
        (N : ℝ) ^ 2 / η else 0) + η) * f x ^ 2 := by
  classical
  set g : Chains N m → ℝ := fun x ↦ if hx : x ∈ sector N m then f ⟨x, hx⟩ else 0 with hg
  have hgx : ∀ x : sector N m, g x.val = f x := fun x ↦ dite_eq_left x.property
  have hsum : ∀ F : Chains N m → ℝ, (∀ x, x ∉ sector N m → F x = 0) →
      ∑ x, F x = ∑ x : sector N m, F x.val := fun F hF ↦ by
    rw [← sum_subset (subset_univ (univ.filter (· ∈ sector N m))) fun x _ hx ↦
      hF x fun h ↦ hx (mem_filter.2 ⟨mem_univ x, h⟩)]
    exact sum_subtype _ (fun x ↦ by simp) F
  have h1 := two_mul_form_le hB hv hη g
  have hg0 : ∀ x, x ∉ sector N m → g x = 0 := fun x hx ↦ dite_eq_right hx
  rw [hsum _ fun x hx ↦ sum_eq_zero fun z _ ↦ by rw [hg0 x hx, zero_mul, mul_zero],
    hsum _ fun x hx ↦ by rw [hg0 x hx, zero_pow two_ne_zero, mul_zero],
    sum_congr rfl fun x _ ↦ hsum (fun z ↦ hopMatrix N (2 * m + 4) (m + 2) v x.val z *
      (g x.val * g z)) fun z hz ↦ by rw [hg0 z hz, mul_zero, mul_zero]] at h1
  simp only [hgx] at h1
  refine le_trans (le_of_eq ?_) h1
  simp only [add_mul, sum_add_distrib]
  refine Eq.trans ?_ (two_mul _).symm
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun x _ ↦ sum_congr rfl fun z _ ↦ by rw [mul_comm (f z)]

/-- **The hops as a form**: they are bounded by the number of the links with quarks at both ends and
a constant. -/
theorem sum_hops_le (hB : HopBound N m) {w : ℕ → ℝ} {θ : ℝ}
    (hw₀ : ∀ v, 1 ≤ v → v ≤ 2 * m + 1 → 0 ≤ w v) (hw : ∀ v, 1 ≤ v → v ≤ 2 * m + 1 → w v ≤ θ) {η : ℝ}
    (hη : 0 < η) (f : sector N m → ℝ) :
    ∑ x, ∑ z, hops N m w x z * (f x * f z) ≤
      ∑ x, (N * θ / η * pairs m x.val.val + N * θ * η * (2 * m + 1 : ℕ)) * f x ^ 2 := by
  classical
  have hθ : 0 ≤ θ := (hw₀ 1 le_rfl (by omega)).trans (hw 1 le_rfl (by omega))
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have h1 : ∑ x, ∑ z, hops N m w x z * (f x * f z) = ∑ v ∈ Ico 1 (2 * m + 2), w v *
      ∑ x, ∑ z, (hopMatrix N (2 * m + 4) (m + 2) v x.val z.val +
        hopMatrix N (2 * m + 4) (m + 2) v z.val x.val) * (f x * f z) := by
    simp only [mul_sum, hops_apply, sum_mul]
    rw [sum_congr rfl fun x _ ↦ sum_comm, sum_comm]
    simp only [mul_assoc]
  have h3 : ∀ v ∈ Ico 1 (2 * m + 2), w v *
      ∑ x, ∑ z, (hopMatrix N (2 * m + 4) (m + 2) v x.val z.val +
        hopMatrix N (2 * m + 4) (m + 2) v z.val x.val) * (f x * f z) ≤
      θ * ∑ x : sector N m, ((if quarks x.val.val v ≠ 0 ∧ quarks x.val.val (v + 1) ≠ 0 then
        (N : ℝ) ^ 2 / (N * η) else 0) + N * η) * f x ^ 2 := fun v hv ↦ by
    have hv := mem_Ico.1 hv
    refine (mul_le_mul_of_nonneg_left (two_mul_form_sector_le hB (by omega)
      (by positivity : 0 < N * η) f) (hw₀ v hv.1 (by omega))).trans
      (mul_le_mul_of_nonneg_right (hw v hv.1 (by omega)) (sum_nonneg fun x _ ↦ ?_))
    split_ifs <;> positivity
  rw [h1]
  refine (sum_le_sum h3).trans (le_of_eq ?_)
  rw [← mul_sum, sum_comm, mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← sum_mul, sum_add_distrib, ← sum_filter, sum_const, sum_const, Nat.card_Ico, nsmul_eq_mul,
    nsmul_eq_mul, ← pairs, show 2 * m + 2 - 1 = 2 * m + 1 by omega]
  field_simp

/-- The chains from the string to the broken string in the sector. -/
def sectorStep (N m : ℕ) [NeZero N] (i : ℕ) : sector N m := ⟨step N m i, step_mem i⟩

theorem sectorStep_injOn : Set.InjOn (sectorStep N m) (Set.Iic (2 * m + 1)) := fun _ hi _ hj h ↦
  step_injOn (N := N) hi hj (congrArg Subtype.val h)

/-- **The chains of diagrams between two static charges are a model of a string that breaks.** The
form bound of the hops has `N` times the amplitude `θ`; `a₀ = a (N² - 1) / (2 N)` is the energy of
the flux of one box on one link. -/
theorem isModel (hN : 2 ≤ N) (hm : 1 ≤ m) (hB : HopBound N m) {a a₀ : ℝ} (ha : 0 ≤ a)
    (ha₀ : a * boxEnergy N = a₀) (ha' : 0 < a₀) {w : ℕ → ℝ} {θ : ℝ}
    (hw₀ : ∀ v, 1 ≤ v → v ≤ 2 * m + 1 → 0 ≤ w v) (hw : ∀ v, 1 ≤ v → v ≤ 2 * m + 1 → w v ≤ θ) :
    StringBreaking.IsModel (fun x : sector N m ↦ electric m a x.val.val)
      (fun x ↦ (quarkNumber m x.val.val : ℝ)) (fun x ↦ (pairs m x.val.val : ℝ))
      (hops N m w) (sectorStep N m 0) (sectorStep N m (2 * m + 1)) (2 * m + 1) a₀ (N * θ) := by
  have hSB : sectorStep N m 0 ≠ sectorStep N m (2 * m + 1) := fun h' ↦ by
    have := sectorStep_injOn (N := N) (m := m) (show 0 ≤ 2 * m + 1 by omega)
      (show 2 * m + 1 ≤ 2 * m + 1 from le_rfl) h'
    omega
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x ↦ ?_, hSB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hops_apply, hops_apply]
    exact sum_congr rfl fun v _ ↦ by rw [add_comm (hopMatrix _ _ _ _ x.val _)]
  · exact sum_nonneg (hops_term_nonneg hw₀ x y)
  · rw [hops_apply]
    refine sum_eq_zero fun v hv ↦ ?_
    have h1 : hopMatrix N (2 * m + 4) (m + 2) v x.val x.val = 0 := by
      by_contra h2
      have h3 := card_of_hopMatrix h2 v
      rw [ite_eq_left rfl, ite_eq_right (by omega)] at h3
      simp at h3
    rw [h1, add_zero, mul_zero]
  · rw [hops_apply]
    refine sum_eq_zero fun v hv ↦ ?_
    have hv := mem_Ico.1 hv
    -- the string and the broken string differ at two vertices that are not neighbours
    have hq : ∀ u, u = 1 ∨ u = 2 * m + 2 →
        #((step N m 0).val u) ≠ #((step N m (2 * m + 1)).val u) := fun u hu h1 ↦ by
      have h2 := quarks_string (N := N) (m := m) (by omega : 1 ≤ u) (by omega)
      have h3 := quarks_step (N := N) (m := m) le_rfl (by omega : 1 ≤ u) (by omega)
      rw [ite_eq_left (by omega)] at h3
      rw [quarks, h1, ← quarks, h3] at h2
      exact one_ne_zero h2
    have h1 : ∀ x y : Chains N m, (∀ u, u = 1 ∨ u = 2 * m + 2 → #(x.val u) ≠ #(y.val u)) →
        hopMatrix N (2 * m + 4) (m + 2) v x y = 0 := fun x y hxy ↦ by
      by_contra h2
      have h3 : ∀ u, u = 1 ∨ u = 2 * m + 2 → u = v ∨ u = v + 1 := fun u hu ↦ by
        by_contra h6
        push Not at h6
        have h4 := card_of_hopMatrix h2 u
        rw [ite_eq_right h6.1, ite_eq_right h6.2, add_zero, sub_zero] at h4
        exact hxy u hu (by exact_mod_cast h4)
      have h6 := h3 1 (.inl rfl)
      have h7 := h3 (2 * m + 2) (.inr rfl)
      omega
    change w v * (hopMatrix N (2 * m + 4) (m + 2) v (step N m 0) (step N m (2 * m + 1)) +
      hopMatrix N (2 * m + 4) (m + 2) v (step N m (2 * m + 1)) (step N m 0)) = 0
    rw [h1 _ _ hq, h1 _ _ fun u hu ↦ (hq u hu).symm, add_zero, mul_zero]
  · exact electric_string.trans (by rw [ha₀])
  · exact Nat.cast_eq_zero.2 quarkNumber_string
  · exact Nat.cast_eq_zero.2 pairs_string
  · exact electric_broken
  · exact congrArg (Nat.cast (R := ℝ)) quarkNumber_broken
  · exact Nat.cast_eq_zero.2 (pairs_broken hm)
  · exact fun {η} hη y ↦ sum_hops_le hB hw₀ hw hη y
  · exact fun {M} hM {x} hx hx' ↦ gap hN hm ha ha₀ ha' hM x.property
      (fun h' ↦ hx (Subtype.ext h')) fun h' ↦ hx' (Subtype.ext h')
  · exact fun {M Δ} hΔ hΔa hM {x} hx ↦ above hN hm ha ha₀ ha' hΔ hΔa hM x.property fun h' ↦
      hx (Subtype.ext h')

/-! ### The matrix of the Hamiltonian in a realization -/

section Realization

variable {F κ : Type*} [AddCommGroup F] [Module ℂ F] {b : Module.Basis κ ℂ F}
  {T R num : ℕ → Module.End ℂ F} {φ : Chains N m → F}

/-- The vectors of the basis with the phases that make the hops negative. -/
def phased (t : ℕ → ℂ) (φ : Chains N m → F) (x : sector N m) : F :=
  conj (chainPhase t x.val) • φ x.val

theorem basisInner_phased (hφ : IsChainBasis b T R num φ) (t : ℕ → ℂ) (x y : sector N m) :
    basisInner b (phased t φ x) (phased t φ y) = if x = y then 1 else 0 := by
  rw [phased, phased, map_smul, map_smulₛₗ (basisInner b), LinearMap.smul_apply, Complex.conj_conj,
    smul_eq_mul, smul_eq_mul, mul_left_comm, ← mul_assoc]
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left rfl, hφ.inner_self, mul_one, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      norm_chainPhase, one_pow, Complex.ofReal_one]
  · rw [ite_eq_right hxy, hφ.inner_ne _ _ fun h ↦ hxy (Subtype.ext h), mul_zero]

/-- **The matrix of the Hamiltonian** in the phased vectors is the one of the model, up to a
constant: the rest `A` of the Hamiltonian has the electric energy and the mass of the quarks as its
eigenvalues. -/
theorem basisInner_ham (hφ : IsChainBasis b T R num φ) {t : ℕ → ℂ}
    (ht0 : ∀ v, v < 1 ∨ 2 * m + 2 ≤ v → t v = 0) {A : Module.End ℂ F} {a M C : ℝ}
    (hA : ∀ x ∈ sector N m, A (φ x) =
      ((electric m a x.val + M * quarkNumber m x.val + C : ℝ) : ℂ) • φ x) (x y : sector N m) :
    basisInner b (phased t φ x) ((A + hopTerms T R (2 * m + 4) t) (phased t φ y)) =
      (StringBreaking.ham (fun x : sector N m ↦ electric m a x.val.val)
        (fun x ↦ (quarkNumber m x.val.val : ℝ)) (hops N m fun v ↦ ‖t v‖) M x y : ℂ) +
          if x = y then (C : ℂ) else 0 := by
  have h1 : A (phased t φ y) =
      ((electric m a y.val.val + M * quarkNumber m y.val.val + C : ℝ) : ℂ) • phased t φ y := by
    rw [phased, map_smul, hA _ y.property, smul_comm]
  have h2 : basisInner b (phased t φ x) (hopTerms T R (2 * m + 4) t (phased t φ y)) =
      -(hops N m (fun v ↦ ‖t v‖) x y : ℂ) := by
    have h3 := hφ.phase_mul_basisInner t y.val x.val
    rw [phased, phased, map_smul (hopTerms T R (2 * m + 4) t), map_smulₛₗ (basisInner b),
      LinearMap.smul_apply, map_smul (basisInner b (φ x.val)), Complex.conj_conj, smul_eq_mul,
      smul_eq_mul, mul_comm (conj _), ← mul_assoc, h3, hops_apply]
    congr 2
    refine (sum_subset (fun v hv ↦ ?_) fun v _ hv ↦ ?_).symm
    · have := mem_Ico.1 hv
      exact mem_range.2 (by omega)
    · rw [mem_Ico] at hv
      rw [ht0 v (by omega), norm_zero, zero_mul]
  rw [LinearMap.add_apply, map_add, h1, h2, map_smul, basisInner_phased hφ]
  by_cases hxy : x = y
  · subst hxy
    simp [StringBreaking.ham]
    ring
  · simp [StringBreaking.ham, hxy]

omit [NeZero N] in
/-- A common eigenvector only contains vectors of the basis with the same eigenvalue. -/
theorem eq_of_basisInner_ne_zero {n k : ℕ} {φ : Chain N n k → F} (hφ : IsChainBasis b T R num φ)
    {A : Module.End ℂ F} {d : Chain N n k → ℂ} (hA : ∀ x, A (φ x) = d x • φ x) {χ : F} {z : ℂ}
    (hχ : χ ∈ Submodule.span ℂ (Set.range φ)) (hz : A χ = z • χ) {x : Chain N n k}
    (hx : basisInner b (φ x) χ ≠ 0) : d x = z := by
  classical
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hχ
  have hin : ∀ c : Chain N n k → ℂ, basisInner b (φ x) (∑ z, c z • φ z) = c x := fun c ↦ by
    rw [map_sum, sum_eq_single x]
    · rw [map_smul, hφ.inner_self, smul_eq_mul, mul_one]
    · intro z _ hz
      rw [map_smul, hφ.inner_ne x z (Ne.symm hz), smul_zero]
    · exact fun h ↦ absurd (mem_univ _) h
  have h1 := congrArg (basisInner b (φ x)) hz
  rw [map_smul, hin, map_sum, sum_congr rfl fun z _ ↦ (by
    rw [map_smul, hA, smul_smul] : A (a z • φ z) = (a z * d z) • φ z), hin, smul_eq_mul,
    mul_comm] at h1
  rw [hin] at hx
  exact mul_right_cancel₀ hx h1

end Realization

/-- The sector as the chains with fixed numbers of boxes at the ends. -/
theorem mem_sector_iff {x : Chains N m} : x ∈ sector N m ↔
    ∀ v, v < 1 ∨ 2 * m + 2 < v → x.val v = (step N m 0).val v := by
  constructor
  · intro hx v hv
    rcases hv with hv | hv
    · obtain rfl : v = 0 := by omega
      rw [hx.1, (step_mem 0).1]
    · rcases (by omega : v = 2 * m + 3 ∨ 2 * m + 4 ≤ v) with rfl | hv
      · rw [hx.2, (step_mem 0).2]
      · rw [x.property.empty v hv, (step N m 0).property.empty v hv]
  · intro hx
    exact ⟨(hx 0 (by omega)).trans (step_mem 0).1, (hx _ (by omega)).trans (step_mem 0).2⟩

/-- **The ground states vanish on no chain.** -/
theorem groundState_pos {w : ℕ → ℝ} (hw : ∀ v, 1 ≤ v → v ≤ 2 * m + 1 → 0 < w v)
    {A n : sector N m → ℝ} {M E : ℝ} {φ : sector N m → ℝ}
    (hφ : IsGroundState (StringBreaking.ham A n (hops N m w) M) E φ)
    (h0 : ∀ x, 0 ≤ φ x) (x : sector N m) : 0 < φ x := by
  by_contra hx
  have hx : φ x = 0 := le_antisymm (not_lt.1 hx) (h0 x)
  have hw₀ : ∀ v, 1 ≤ v → v ≤ 2 * m + 1 → 0 ≤ w v := fun v h1 h2 ↦ (hw v h1 h2).le
  have hhop : ∀ y z, 0 ≤ hops N m w y z := fun y z ↦ sum_nonneg (hops_term_nonneg hw₀ y z)
  -- the neighbours of a zero are zeros
  have hnb : ∀ y z, φ y = 0 → 0 < hops N m w y z → φ z = 0 := fun y z hy hyz ↦ by
    have h1 := congrFun hφ.eigen y
    rw [Pi.smul_apply, hy, smul_zero, Matrix.mulVec, dotProduct] at h1
    have h2 : ∀ u, StringBreaking.ham A n (hops N m w) M y u * φ u = -(hops N m w y u * φ u) :=
      fun u ↦ by
        by_cases hu : y = u
        · rw [← hu, hy, mul_zero, mul_zero, neg_zero]
        · rw [StringBreaking.ham_ne A n _ M hu, neg_mul]
    rw [sum_congr rfl fun u _ ↦ h2 u, sum_neg_distrib, neg_eq_zero,
      sum_eq_zero_iff_of_nonneg fun u _ ↦ mul_nonneg (hhop y u) (h0 u)] at h1
    exact (mul_eq_zero.1 (h1 z (mem_univ z))).resolve_left hyz.ne'
  have hpos : ∀ v, 1 ≤ v → v < 2 * m + 2 → ∀ y z : sector N m,
      hopMatrix N (2 * m + 4) (m + 2) v y.val z.val ≠ 0 ∨
        hopMatrix N (2 * m + 4) (m + 2) v z.val y.val ≠ 0 → 0 < hops N m w y z :=
    fun v hv hv' y z h1 ↦ by
      rw [hops_apply]
      refine sum_pos' (hops_term_nonneg hw₀ y z) ⟨v, mem_Ico.2 (by omega),
        mul_pos (hw v hv (by omega)) ?_⟩
      have g1 := hopMatrix_nonneg (N := N) (n := 2 * m + 4) (k := m + 2) v y.val z.val
      have g2 := hopMatrix_nonneg (N := N) (n := 2 * m + 4) (k := m + 2) v z.val y.val
      rcases h1 with h3 | h3
      · exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne g1 h3.symm) g2
      · exact add_pos_of_nonneg_of_pos g1 (lt_of_le_of_ne g2 h3.symm)
  have hZ := eq_of_closed (l := 1) (r := 2 * m + 2) (by omega : 2 * m + 2 < 2 * m + 4)
    (u := step N m 0) (Z := Subtype.val '' {y : sector N m | φ y = 0}) (by
      rintro _ ⟨y, -, rfl⟩
      exact mem_sector_iff.1 y.property) ⟨_, x, hx, rfl⟩ fun v hv hv' y z hyz hy ↦ by
    have hy' : y ∈ sector N m := mem_sector_iff.2 hy
    have hz' : z ∈ sector N m := by
      refine mem_sector_iff.2 fun u hu ↦ ?_
      rw [← hy u hu]
      rw [hopMatrix, Matrix.of_apply] at hyz
      obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero hyz
      rw [(rowHop_ne_zero hi).2, up_of_ne (by omega) (by omega)]
    constructor
    · rintro ⟨y', h1, rfl⟩
      exact ⟨⟨z, hz'⟩, hnb _ _ h1 (hpos v hv hv' _ ⟨z, hz'⟩ (.inr hyz)), rfl⟩
    · rintro ⟨z', h1, rfl⟩
      exact ⟨⟨y, hy'⟩, hnb _ _ h1 (hpos v hv hv' _ ⟨y, hy'⟩ (.inl hyz)), rfl⟩
  have hall : φ = 0 := funext fun y ↦ by
    have h1 : y.val ∈ Subtype.val '' {y : sector N m | φ y = 0} := by
      rw [hZ]
      exact mem_sector_iff.1 y.property
    obtain ⟨z, hz, hz'⟩ := h1
    rwa [Subtype.ext hz'] at hz
  have h1 := hφ.normalized
  rw [hall, dotProduct_zero] at h1
  exact zero_ne_one h1

/-- **A step from the string to the broken string** has a matrix element of at least `θ₀ / √N`. -/
theorem hops_step_ge {w : ℕ → ℝ} {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    (hw : ∀ v, 1 ≤ v → v ≤ 2 * m + 1 → θ₀ ≤ w v) {i : ℕ} (hi : i < 2 * m + 1) :
    θ₀ / √N ≤ hops N m w (sectorStep N m i) (sectorStep N m (i + 1)) := by
  have hpos : ∀ v, 1 ≤ v → v ≤ 2 * m + 1 → 0 ≤ w v := fun v h1 h2 ↦ hθ₀.le.trans (hw v h1 h2)
  obtain ⟨h1, h2⟩ := canMove_step (N := N) hi
  have hL : 1 ≤ stepLink i ∧ stepLink i ≤ 2 * m + 1 := by
    have := stepLink_cases i
    omega
  have h3 : (√N)⁻¹ ≤ hopMatrix N (2 * m + 4) (m + 2) (stepLink i) (step N m i)
      (step N m (i + 1)) := by
    rw [hopMatrix, Matrix.of_apply]
    refine le_trans ?_ (single_le_sum (f := fun r ↦ rowHop (2 * m + 4) (m + 2) (stepLink i) r
      (step N m i) (step N m (i + 1))) (fun r _ ↦ rowHop_nonneg _ r _ _) (mem_univ 0))
    rw [rowHop_of_up h1 h2, ← Real.sqrt_inv]
    refine Real.sqrt_le_sqrt ?_
    rw [← one_div]
    exact coef_step hi
  rw [hops_apply]
  refine le_trans ?_ (single_le_sum (hops_term_nonneg hpos _ _)
    (mem_Ico.2 (by omega) : stepLink i ∈ Ico 1 (2 * m + 2)))
  rw [div_eq_mul_inv]
  exact mul_le_mul (hw _ hL.1 hL.2) (h3.trans (le_add_of_nonneg_right (hopMatrix_nonneg _ _ _)))
    (by positivity) (hpos _ hL.1 hL.2)

/-- The energies on the way from the string to the broken string. -/
theorem electric_add_le {a a₀ : ℝ} (ha : 0 ≤ a) (ha₀ : a * boxEnergy N = a₀) {M : ℝ} (hM : 0 ≤ M)
    {i : ℕ} (hi : i ≤ 2 * m + 1) : electric m a (sectorStep N m i).val.val +
      M * quarkNumber m (sectorStep N m i).val.val ≤ (2 * m + 1 : ℕ) * a₀ + 4 * M := by
  have g1 := electric_step_le (N := N) ha hi
  rw [ha₀] at g1
  have g2 : (quarkNumber m (step N m i).val : ℝ) ≤ 4 := by exact_mod_cast quarkNumber_step_le hi
  change electric m a (step N m i).val + M * quarkNumber m (step N m i).val ≤ _
  nlinarith

/-- **At resonance the string breaks**, for `N ≥ 2` colours. Let the hopping amplitudes satisfy
`0 < θ₀ ≤ w_v ≤ θ`, `N θ ≤ a₀ / 20`, with `a₀` the energy of the string on one link, and let the
number `k = 2 m + 1` of the links be at least `3`. There are a mass `M` with
`|2 M - k a₀| ≤ 40 N² θ² / a₀` and a time

`0 < t ≤ π k / (θ₁ (θ₁ / (5 M))^{k - 1})`, `θ₁ = θ₀ / √N`,

such that the amplitude of the transition from the string to the broken string is at least
`1 - 228 N² θ² / a₀²`. -/
theorem exists_breaking (hN : 2 ≤ N) (hm : 1 ≤ m) (hB : HopBound N m) {a a₀ : ℝ} (ha : 0 ≤ a)
    (ha₀ : a * boxEnergy N = a₀) (ha' : 0 < a₀) {w : ℕ → ℝ} {θ₀ θ : ℝ} (hθ₀ : 0 < θ₀)
    (hw₀ : ∀ v, 1 ≤ v → v ≤ 2 * m + 1 → θ₀ ≤ w v) (hw : ∀ v, 1 ≤ v → v ≤ 2 * m + 1 → w v ≤ θ)
    (hθ : N * θ ≤ a₀ / 20) :
    ∃ M t : ℝ, |2 * M - (2 * m + 1 : ℕ) * a₀| ≤ 40 * (N * θ) ^ 2 / a₀ ∧ 0 < t ∧
      t ≤ Real.pi * (2 * m + 1 : ℕ) /
        (θ₀ / √N * (θ₀ / √N / (5 * M)) ^ (2 * m + 1 - 1)) ∧
      1 - 228 * (N * θ / a₀) ^ 2 ≤ ‖NormedSpace.exp ((t : ℂ) • (-Complex.I •
        (StringBreaking.ham (fun x : sector N m ↦ electric m a x.val.val)
          (fun x ↦ (quarkNumber m x.val.val : ℝ)) (hops N m w) M).map Complex.ofReal))
            (sectorStep N m (2 * m + 1)) (sectorStep N m 0)‖ := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hθpos : 0 < θ := hθ₀.trans_le ((hw₀ 1 le_rfl (by omega)).trans (hw 1 le_rfl (by omega)))
  have hpos : ∀ v, 1 ≤ v → v ≤ 2 * m + 1 → 0 < w v := fun v h1 h2 ↦ hθ₀.trans_le (hw₀ v h1 h2)
  exact (isModel hN hm hB ha ha₀ ha' (fun v h1 h2 ↦ (hpos v h1 h2).le) hw).exists_breaking
    (by omega) ha' (by positivity) hθ (θ₀ := θ₀ / √N) (by positivity) (p := sectorStep N m)
    sectorStep_injOn rfl rfl
    (fun i hi ↦ hops_step_ge hθ₀ hw₀ hi) (fun {M} hM i hi ↦ electric_add_le ha ha₀ hM hi)
    fun hφ h0 ↦ groundState_pos hpos hφ h0

/-- **Away from the resonance the string stays for all times**, for `N ≥ 2` colours. Let the hopping
amplitudes satisfy `0 ≤ w_v ≤ θ`, `k = 2 m + 1 ≥ 3`, `0 < Δ ≤ a₀ / 4`, and `2 M ≥ k a₀ + Δ` or
`k a₀ - a₀ / 4 ≤ 2 M ≤ k a₀ - Δ`. Then the amplitude to find the string unchanged is at least
`1 - 72 N² θ² / (a₀ Δ)` at every time. -/
theorem survival_ge (hN : 2 ≤ N) (hm : 1 ≤ m) (hB : HopBound N m) {a a₀ : ℝ} (ha : 0 ≤ a)
    (ha₀ : a * boxEnergy N = a₀) (ha' : 0 < a₀) {w : ℕ → ℝ} {θ M Δ : ℝ} (hθ : 0 < θ)
    (hw₀ : ∀ v, 1 ≤ v → v ≤ 2 * m + 1 → 0 ≤ w v) (hw : ∀ v, 1 ≤ v → v ≤ 2 * m + 1 → w v ≤ θ)
    (hΔ : 0 < Δ) (hΔa : Δ ≤ a₀ / 4)
    (hM : (2 * m + 1 : ℕ) * a₀ + Δ ≤ 2 * M ∨
      (2 * m + 1 : ℕ) * a₀ - a₀ / 4 ≤ 2 * M ∧ 2 * M ≤ (2 * m + 1 : ℕ) * a₀ - Δ) (t : ℝ) :
    1 - 72 * ((N * θ) ^ 2 / (a₀ * Δ)) ≤ ‖NormedSpace.exp ((t : ℂ) • (-Complex.I •
      (StringBreaking.ham (fun x : sector N m ↦ electric m a x.val.val)
        (fun x ↦ (quarkNumber m x.val.val : ℝ)) (hops N m w) M).map Complex.ofReal))
          (sectorStep N m 0) (sectorStep N m 0)‖ := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  exact (isModel hN hm hB ha ha₀ ha' hw₀ hw).survival_ge (by omega) ha' (by positivity) hΔ hΔa hM t

end

end StripString

end LGT
