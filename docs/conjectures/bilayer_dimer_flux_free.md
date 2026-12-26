# Strong fragmentation of the bilayer dimer model without flux: argument for checking

**Status: proved in Lean for every even circumference `2r ≥ 4`**, in the form of sections 7 to 9 and without explicit constants. This includes the
circumference 6 of the figure in arXiv:2011.10055.

| Statement (`N_X` the number of states of length `X`; constants depend on `r`) | Theorem in `LGTLean/Models/BilayerDimer/` |
|---|---|
| There are `C` and `ρ < 1` such that every fragment has at most `C ρ^X N_X` states, for every `X` | `exists_card_fragment_le` |
| The sector `W = 0`, `𝒬 = 0` has at least `N_X / (A (X + 1)³)` states | `exists_card_state_le_sector` |
| **Every fragment has at most `C ρ^X` times the number of states of this sector** | `exists_card_fragment_le_sector` |
| **Every fragment has at most `C ρ^X` times the number of states with `W = 0`**, the comparison of the source | `exists_card_fragment_le_flux_zero` |
| The sector is a union of fragments; `𝒬 = Σ_φ φ Q_φ` | `fragment_subset_sector`, `totalCharge_eq_sum` |
| `𝒬` is the sum of the corner charges, `eq:S3.5` of the source, on the cylinder | `cornerSum_eq`, `mem_sector_iff` |

Not in Lean: the explicit constants of sections 3 to 5, and the sectors with other values of `W` and `𝒬`.

**The geometry is that of the source** (`main.tex`): a cylinder with open ends in `x` and a finite circumference `L_y` (line 490; the figure has
`L_x = 100`, `L_y = 6`, line 497), the flips in all elementary plaquettes of the bilayer lattice, between the layers too (`eq:2`, `eq:14`, `eq:15`),
and the parts of the states with a fixed flux `W_y` (line 490). "Strongly fragmented" is used for a largest sector that is exponentially suppressed
(line 506).

**Independent checks.** One session compared the definitions in Lean (states, flips, `W`, `𝒬`, fragments, the sector) with the source at commit 010031d1, when they
were restricted to circumference 4 in part, and found that they agree; it also read sections 7 and 8. Before that, another session checked sections 0 to 5 (circumference 4) by hand and with its own programs and found them correct. It
did not read sections 6 to 9. Sections 7 to 9 are covered by Lean.

Sections 1 to 6 are the first form of the argument, with explicit constants. The model and the literature are in `dynamics_candidates.md`, section on
arXiv:2011.10055.

## Statement

**Claim.** Open cylinder of circumference 4 and length `X ≥ 22`, two layers. Let `N_X(0)` be the number of states with
flux `W = 0`. Every fragment `F` (class of states connected by flips) with `W = 0` satisfies

> `|F| / N_X(0) ≤ 660 (X + 1) e^{-n p / 8}`, with `n = ⌊X / 22⌋` and `p = 1/3727628949871526691279343 > 0`.

So the part of the largest fragment is exponentially small in `X`. The rate obtained is far from the real one. For
circumference 6 the same holds with other constants (last section). arXiv:2011.10055, lines 497 and 503, concludes
from the subcharges `Q_φ` that the model is only weakly fragmented at `W = 0`.

`python3 scripts/bilayer_dimer_constants.py` does all finite checks marked **[C]**, in exact arithmetic.

## 0. Setting

Sites `(x, y, z)`, `0 ≤ x < X`, `y ∈ ℤ/4`, `z ∈ {0, 1}`. A state has one dimer at every site. `b_z(x, y)` is the number of
dimers in the layer `z` on the link from `(x, y)` to `(x, y + 1)`, `h(x, y)` the one between the layers. With
`sgn(x, y) = (-1)^{x+y}`:

- `φ(x, y) = Σ_{x' < x} sgn(x', y) (b_0(x', y) - b_1(x', y))`, the chirality; `W = φ(X, y)` for any `y`
  (`flux_add_one` in Lean).
- A dimer between the layers at `(x, y)` is the letter `a_φ^{ε}` with `φ = φ(x, y)`, `ε = sgn(x, y)`.
- The *word* `w(s)` is the product of all letters in the order of `x`, in the group
  `Γ = ⟨ a_φ, φ ∈ ℤ | a_φ a_ψ = a_ψ a_φ for |φ - ψ| ≤ 1 ⟩`.

**Fact 0** (Lean: `Flip.word_eq`, `Connected.word_eq`, `IsState.abs_chirality_sub_lt`). The order in one column does not
matter, and `w` is constant on every fragment. For the order: from one site of a column to the next, `φ` changes by at most 1, and
it does not change on the step to a site with a dimer between the layers, since no dimer arrives there from the left. So the
letters of two sites at distance 2 differ by at most 1 in `φ`.

The flips are those of two parallel dimers in the plaquettes of the lattice. For circumference 4 the four sites around the cylinder
in one layer and one column form a closed walk of length 4 too. This is not a plaquette: a move there would change `W`.

A *mask* is a set of the 8 sites of a column. For a state let `M_x` be the set of sites `(y, z)` with a dimer from `x` to
`x + 1`, `M_{-1} = M_{X-1} = ∅`. Let `T(m, m')` be the number of ways to fill one column with the mask `m` coming from the
left and `m'` going to the right. `T` is symmetric, since the condition at a site is that the numbers of dimers add up to
1. The number of states is `N_X = (T^X)(∅, ∅)`. Let `R` be the set of masks reachable from `∅`.

**[C]** `|R| = 70`. Every `m ∈ R` has `T²(m, ∅) ≥ 1`. For all `m, m' ∈ R`, `T²(m, m') ≤ T²(m, ∅)`. The sum of all
entries of `T` on `R` is 659. Also `T(∅, ∅) ≥ 1`.

## 1. The pieces

A stretch of columns is *closed* if the masks at its two ends are empty. Then `φ` does not depend on `y` at its
two ends, since `φ(x, y) - φ(x, y + 1) = ± (`dimers arriving at `(x, y + 1)` from the left in layer 0, minus layer 1`)`
(`chirality_sub` in Lean).

*The base piece `P`*, 3 columns, dimers as sets of `y`:

| column | to the right, layer 0 | to the right, layer 1 | `b_0` | `b_1` | `h` |
|---|---|---|---|---|---|
| 0 | 0, 1 | 1, 2 | 2 | 3 | – |
| 1 | 2 | 0 | – | – | 3 |
| 2 | – | – | 3 | 2 | 1 |

`P'` is `P` with the layers exchanged and rotated by `y ↦ y - 1`. Both are closed and have flux 0. If the piece begins at a
column with chirality `φ`, its letters are, in this order **[C]**:

| | begins at even `x` | begins at odd `x` |
|---|---|---|
| `P` | `a_{φ+1} a_φ^{-1} = x` | `a_{φ-1}^{-1} a_φ = y^{-1}` |
| `P'` | `a_{φ+1}^{-1} a_φ = x^{-1}` | `a_{φ-1} a_φ^{-1} = y` |

where `x = x_φ := a_{φ+1} a_φ^{-1}`, `y = y_φ := a_{φ-1} a_φ^{-1}`; the two letters of a piece commute.

*The eight window states.* For `b = (b_1, b_2, b_3) ∈ {±1}³` let `S_b` be the six pieces, 18 columns, beginning at an
even `x`, with the word

> `e_b = α_b β_b`, `α_b = x^{b_1} y^{b_2} x^{b_3}`, `β_b = y^{b_1} x^{b_2} y^{b_3}`.

**Exchange.** Let a state coincide with some `S_b` on the columns `[x_0, x_0 + 18)`, `x_0` even. Replace `S_b` by `S_{b'}`. The
result is a state: the condition of one dimer at every site involves, for sites outside, only dimers outside and the masks at the
ends of the window, which are empty before and after; for sites inside it holds since `S_{b'}` is closed. All
dimers outside are unchanged. Since both pieces have flux 0 at every `y`, the chiralities at all `x ≥ x_0 + 18` are unchanged, and
so are `W` and all letters outside. The chirality `φ` at `x_0` depends only on the columns before `x_0`. So only the
factor `e_b` in the word changes, to `e_{b'}` with the same `φ`.

## 2. One factor `1/√2` for every window

**Lemma 1.** Let `Γ` act on finitely supported `f : Γ → ℝ` by `(g f)(w) = f(g^{-1} w)`, `‖f‖² = Σ f(w)²`. For every `φ` and the
eight elements `e_b` built from `x_φ`, `y_φ`: `‖ (1/8) Σ_b e_b f ‖ ≤ (1/√2) ‖f‖`.

*Proof.* Let `F` be the free group on `x, y`. There is a homomorphism `π : Γ → F` with `a_{φ+1} ↦ x`, `a_{φ-1} ↦ y` and all other
letters `↦ 1`: of all pairs of generators only these two have images that do not commute, and there is no relation between them, since
`(φ+1) - (φ-1) = 2 > 1`. Then `π(x_φ) = x`, `π(y_φ) = y`. Let

- `B_b ⊂ F` be the reduced words that begin with `β_b^{-1}`, and `A_b ⊂ F` those that begin with `α_b`.

The eight `α_b` are different reduced words of length 3, and so are the `β_b^{-1}`. So the `A_b` are pairwise disjoint, and the
`B_b` are pairwise disjoint. If `g ∉ B_b`, then in `β_b g` at most two letters of `β_b` cancel, the first letter `y^{b_1}`
of `β_b` stays, and `α_b β_b g` begins with `α_b`, whose last letter is a power of `x`. So `e_b (F ∖ B_b) ⊂ A_b`.

Write `f_b = f · 1[π(·) ∈ B_b]` and `f = f_b + f_b'`. The functions `e_b f_b'` have supports in the disjoint sets
`π^{-1}(A_b)`, so `‖Σ_b e_b f_b'‖² = Σ_b ‖f_b'‖² ≤ 8 ‖f‖²`. For the others, `‖Σ_b e_b f_b‖ ≤ Σ_b ‖f_b‖ ≤ √8 (Σ_b ‖f_b‖²)^{1/2} ≤ √8 ‖f‖`,
since the `f_b` have disjoint supports. Together `‖Σ_b e_b f‖ ≤ 2 √8 ‖f‖`, and `2 √8 / 8 = 1/√2`. ∎

**Lemma 2.** Let `u_0, …, u_k ∈ Γ` and `φ_1, …, φ_k ∈ ℤ`, and let `b^{(1)}, …, b^{(k)}` be independent and uniform in
`{±1}³`. For every `g ∈ Γ`, the probability of `u_0 e^{(1)} u_1 e^{(2)} ⋯ e^{(k)} u_k = g` is at most `2^{-k/2}`, where
`e^{(i)}` is `e_{b^{(i)}}` built from `x_{φ_i}`, `y_{φ_i}`.

*Proof.* The distribution of the product is `μ = u_0 E_1 u_1 E_2 ⋯ E_k δ_{u_k}` with `E_i` the averages of Lemma 1. The `u_i` keep the
norm, so `‖μ‖ ≤ 2^{-k/2}`, and `μ(g) ≤ ‖μ‖`. ∎

*In Lean:* `PingPong.energy_le` (Lemma 1 for any `n` elements with such sets, with `2 √n`), `productCount_sq_le`,
`pingPong_eightWord` in `LGTLean/Net/PingPongCount.lean`, and `windowCount_sq_le` in
`LGTLean/Models/BilayerDimer/WordCount.lean`: at most `32^{k/2}` of the `8^k` choices give the same element. There the group is
`ℤ → F`, one copy of the free group for every `φ`, instead of `Γ`; the letters satisfy the same relations (`commute_allLetters`), so
Fact 0 applies.

(An earlier version of this step used the average of `x^{±1} y^{±1}` over the four signs, of norm `√(27/32)`, from the free
multiplicative convolution of two arcsine laws. It is not needed.)

## 3. Many windows

Let `n = ⌊X/22⌋` and divide the first `22 n` columns into blocks of length 22. The window of a block consists of its columns 2 to 19;
it begins at an even `x`. The window is *marked* if the state there is one of the eight `S_b`. Let `k(s)` be the
number of marked windows.

**Lemma 3.** Among all `N_X` states, the part with `k(s) ≤ n p / 2` is at most `e^{-n p / 8}`.

*Proof.* Fix the masks at the ends of all blocks and the columns after the last block. The possible fillings of the blocks are then
independent, and all combinations are states. For a block with the masks `m, m' ∈ R` at its ends there are `T^{22}(m, m')` fillings,
and `T²(m, ∅) · 8 · T²(∅, m')` of them are marked. The minimum of the quotient over all `m, m' ∈ R` with a filling is
**[C]** `p = 1/3727628949871526691279343`. So under the uniform distribution of the fillings, the windows are marked
independently with probabilities at least `p`, and the Chernoff bound `P(Bin(n, p) ≤ n p / 2) ≤ e^{-n p / 8}` applies. This holds for
all fixed data, hence for all states. ∎

(The masks at the ends of the blocks are in `R`, because every mask of a state is reached from `∅` at the left end.)

## 4. The condition `W = 0`

**Lemma 4.** `N_X(0) ≥ N_X / (659 (X + 1))` for `X ≥ 4`.

*Proof.* Let `X = 2L`, or `X = 2L + 1`, `L ≥ 2`.

- *Lower bound.* Two states of length `L`, one after the other, give a state of length `2L`, but the signs `sgn` in the second
  half have the factor `(-1)^L`. Let `N_L(W)` be the number of states of length `L` with flux `W`. The exchange of the layers gives
  `N_L(W) = N_L(-W)`, so the factor does not matter, and `N_{2L}(0) ≥ Σ_W N_L(W) N_L(-W) = Σ_W N_L(W)²`. A column adds `-1`, `0` or `1` to
  `φ(·, y)`, so there are at most `2L + 1` values of `W`, and by Cauchy–Schwarz `N_{2L}(0) ≥ N_L² / (2L + 1)`. A further column with
  four dimers between the layers gives `N_{2L+1}(0) ≥ N_{2L}(0)`.
- *Upper bound.* For `m ∈ R`, `T^L(∅, m) = Σ_{m_1} T^{L-2}(∅, m_1) T²(m_1, m) ≤ Σ_{m_1} T^{L-2}(∅, m_1) T²(m_1, ∅) = N_L`. So
  `N_{2L} = Σ_{m ∈ R} T^L(∅, m) T^L(m, ∅) ≤ 70 N_L²` and `N_{2L+1} = Σ_{m, m'} T^L(∅, m) T(m, m') T^L(m', ∅) ≤ 659 N_L²`. ∎

## 5. Conclusion

Let `F` be a fragment with `W = 0`, and `g` the value of the word on it. Then `F` is contained in
`{W = 0, w = g, k > np/2} ∪ {k ≤ np/2}`.

- *First set.* Call two states with `W = 0` equivalent if they have the same marked windows and coincide outside of them.
  By the exchange in section 1 a class with `k` marked windows has exactly `8^k` elements: the windows are disjoint, a window stays marked,
  no other window becomes marked or unmarked, and `W` does not change. In a class the word is
  `u_0 e^{(1)} u_1 ⋯ e^{(k)} u_k` with `u_i` and `φ_i` fixed. By Lemma 2 at most the part `2^{-k/2}` of the class
  has `w = g`. So the first set has at most `2^{-np/4} N_X(0)` states.
- *Second set.* By Lemmas 3 and 4 it has at most `e^{-np/8} N_X ≤ 659 (X + 1) e^{-np/8} N_X(0)` states.

Since `2^{-1/4} < e^{-1/8}`, the sum is at most `660 (X + 1) e^{-np/8} N_X(0)`. ∎

The same proof works at any fixed value of `W`, as long as `N_X(W)` is not exponentially small compared to `N_X`.

## 6. Circumference 6

What changes:

- `a_φ` and `a_ψ` commute for `|φ - ψ| ≤ 2` (Fact 0 with `m = 3`). In Lemma 1 use `x = a_{φ+1} a_φ^{-1}` and
  `y = a_{φ+4} a_{φ+3}^{-1}`, and `π` with `a_{φ+1} ↦ x`, `a_{φ+4} ↦ y`, all others `↦ 1`. This is allowed since `4 - 1 = 3 > 2`.
- The pieces **[C]**: for `x^{±1}` a closed piece of 3 columns with flux 0, beginning at an even `x`; for `y^{±1}` one of 9 columns,
  beginning at an odd `x`: three columns with only dimers around the cylinder, each with flux `+1`, a piece of 3 columns, and
  three columns with flux `-1` each. They are printed by the script, which checks that they are states, closed, of flux 0,
  and have these letters in this order. The windows have 36 columns, the blocks 40.
- **[C]** `|R| = 924`, and every `m ∈ R` has `T²(m, ∅) ≥ 1`.
- The constants `p > 0` and the one in Lemma 4 exist by the same argument, but were not computed. In Lemma 4 use
  `T²(m_1, m) ≤ κ T²(m_1, ∅)` with a finite `κ`.

Other circumferences were not checked. Circumference and length going to infinity together is not covered: `p` depends on the
circumference.

## 7. The sector with the global charge zero

The source has a second global conserved quantity, `𝒬` (`eq:S3.5`), with `𝒬 = Σ_φ φ Q_φ` (line 366). Fragmentation is defined relative
to the sectors of all global symmetries, so the comparison should be with the states with `W = 0` and a given `𝒬`.

**Lemma 5.** `N_X(W = 0, 𝒬 = 0) ≥ N_X / poly(X)`.

*Proof.* A closed stretch of columns has as many sites of one sublattice as of the other in one layer, and every dimer in the layer
covers one of each. So the charges of its dimers between the layers add up to 0. If a closed state `s'` follows a closed
state `s`, all chiralities of `s'` increase by `W(s)`, which changes `𝒬` by `W(s) · 0`. So `W` and `𝒬` are additive (for `s'` counted with the
signs of its position). Let the length `L` of `s` be even. The exchange of the layers changes the sign of `W` and of `𝒬`. So
`N_{2L}(0, 0) ≥ Σ_{W, 𝒬} N_L(W, 𝒬)² ≥ N_L² / K_L`, where `K_L` is the number of values of `(W, 𝒬)`. There are at most 4 charges in a
column, and `|φ| ≤ L`, so `K_L ≤ (2L + 1)(8L² + 1)`. Up to three columns with only dimers between the layers give the other lengths.
The upper bound for `N_X` is as in Lemma 4. ∎

So in the sector `W = 0`, `𝒬 = 0` every fragment has an exponentially small part, too: the bound for `|F| / N_X` below is divided by
the part of the sector.

## 8. A shorter proof of the main bound

This form needs no marked windows and no minimum over 70 × 70 pairs, and is the one in Lean. It bounds `|F| / N_X` for every
fragment, whatever its flux; sections 4 and 7 then give the part of a sector.

Let `H = Γ ⋊ ℤ` with a generator `t`, `t a_φ t^{-1} = a_{φ+1}`. A column with the mask `m` on its left has the element
`h = (Π_y a_{r(y)}^{ε}) t^{d}`, where `r(y) = φ(x, y) - φ(x, 0)` depends only on `m` and the parity of `x`, and `d` is the change of
`φ(·, 0)`. The product of the elements of all columns is `w(s) t^{W}`, which is constant on fragments.

For a mask `m`, let `P_k(m, ·)` be the function on `H` that counts the fillings of the last `k` columns with `m` on the left by their
product, and `N_k(m) = Σ_h P_k(m, h)`. Suppose `‖P_k(m)‖ ≤ c N_k(m)` in `ℓ²(H)` for all `m`.

- `P_{j+k}(m)` is the sum over the fillings `q` of `j` columns of the translates of `P_k(m_q)`, with `m_q` the mask at the end of `q`. So
  `‖P_{j+k}(m)‖ ≤ c N_{j+k}(m)`.
- For `m = ∅`, `j = 18` and an even start, eight of the `q` are the `S_b`. They have flux 0, so their elements `e_b` lie in `Γ` and carry the same power `t^0`. Lemma 1 holds for
  such elements acting on `ℓ²(Γ ⋊ ℤ)`, which is a sum of copies of `ℓ²(Γ)`, one for each power of `t`. So they contribute at most `√32 c N_k(∅)` instead of `8 c N_k(∅)`. So
  `‖P_{18+k}(∅)‖ ≤ c (N_{18+k}(∅) - 2 N_k(∅))`.
- Every `m` that occurs has a filling of two columns that leads to `∅`. So `‖P_{20+k}(m)‖ ≤ c (N_{20+k}(m) - 2 N_k(∅))`.
- `N_{20+k}(m) ≤ D N_k(∅)` with a constant `D`, for `k ≥ 2`.

So `‖P_{20+k}(m)‖ ≤ c (1 - 2/D) N_{20+k}(m)`, and by induction `|F| ≤ ‖P_X(∅)‖ ≤ (1 - 2/D)^{⌊(X-2)/20⌋} N_X`. ∎

## 9. Every even circumference

Let the circumference be `2r ≥ 4`. The letters `a_φ`, `a_ψ` commute for `|φ - ψ| < r`. Section 8 needs only the following.

- *Closing.* Let `m` be a mask that occurs in a state, so that some columns lead from `∅` to `m`. The condition on a column is symmetric under a reflection
  in `x`, so the reflected columns lead from `m` to `∅`. There are finitely many masks, and columns with only dimers between the layers can be added. So one even
  number of columns suffices for all masks. No list of the masks is needed.
- *The piece.* Three columns, with `y = 0, …, 2r - 1`:

| column | to the right, layer 0 | to the right, layer 1 | `b_0` | `b_1` | `h` |
|---|---|---|---|---|---|
| 0 | `0, …, 2r-3` | `1, …, 2r-2` | `2r-2` | `2r-1` | – |
| 1 | `2r-2` | `0` | – | – | `2r-1` |
| 2 | – | – | odd `y ≠ 2r-3` | odd `y < 2r-3`, and `2r-2` | `2r-3` |

  It is closed, has flux 0, and at an even position the word `a_1 a_0^{-1}`. A fourth column with only dimers between the layers makes the length even.
- *The second piece.* `r` winding loops before it and `r` in the other direction after it give `a_{r+1} a_r^{-1}`.
- *The words.* Put all letters except `a_1` and `a_{r+1}` equal to 1; these two do not commute, and `x = a_1 a_0^{-1}`, `y = a_{r+1} a_r^{-1}` become free
  generators. The eight words `w w`, `w` a word of three letters `x` or `y`, satisfy Lemma 1 with the same proof, since no two neighbouring letters are inverse. So
  the pieces with inverse words are not needed.

## 10. Finite flux density: assessment, not in Lean

**Target.** Let `r ≥ 2` and `η > 0`. There are `C` and `ρ < 1` such that for all `X`, all `W` with `|W| ≤ (1 - η) X` and every fragment `F` with flux `W`,
`|F| ≤ C ρ^X N_X(W)`. For `W/X = 0.4` and circumference 6 this is the strong fragmentation that the source finds at finite flux density (lines 497–506); `W = 0` is
section 9. The source argues with sampled distributions of the single `Q_φ` and the assumption that they are independent (line 491).

**Why section 9 is not enough.** It gives `|F| ≤ C ρ^X N_X` with a `ρ` very close to 1. At finite density `N_X(W) / N_X` is exponentially small itself, for circumference 6 and
`W/X = 0.4` about `e^{-0.92 X}`.

**Step 1, a tilt.** Give every state the weight `e^{λW}`, and let `Z_X(λ) = Σ_W N_X(W) e^{λW}`. The windows have flux 0, so all eight have the weight 1, and section 8
goes through with the weights: `|F| e^{λW} ≤ C ρ^X Z_X(λ)`, with the same `C` and `ρ < 1` for all `|λ| ≤ Λ`.

**Step 2, a good `λ`.** Needed: for every `ε > 0`, for `X` large and all `|W| ≤ (1 - η) X`, some `|λ| ≤ Λ(η)` with `N_X(W) e^{λW} ≥ e^{-εX} Z_X(λ)`.

1. Fix an even length `L`. For a target `μ`, `|μ| ≤ 1 - η/2`, choose `λ` such that the mean of the flux of a closed state of length `L` with the weights `e^{λW}` is `μ L`. It exists since
   the mean is continuous in `λ` and comes close to `±L`. For `|λ| ≥ Λ(η)` the mean is outside of the allowed range, for all large `L`, so `|λ| ≤ Λ(η)` does not depend on `L`.
2. Take `n` such states one after the other, independent with these weights. The fluxes add up. By Chebyshev the sum is within `2 L √n` of `n μ L` with a probability of at
   least 3/4.
3. A piece of length `O(√X)` corrects the flux to the exact value `W`: two columns can have any flux from `-2` to `2`. This costs a factor `e^{O(√X)}`; `μ` is chosen with the length of this piece taken into account.
4. So `N_X(W) e^{λW} ≥ e^{-O(√X)} Z_L(λ)^n`. On the other side `Z_{nL}(λ) ≤ (K Z_L(λ))^n`, where `K` does not depend on `L`: the masks at the `n - 1` cuts are closed as in Lemma 4.
   Together the loss is `e^{-X (log K) / L - O(√X)}`. Choose `L` with `(log K) / L < ε`.

With `ε = ½ log(1/ρ)` the target follows. This has not been checked by anyone else.

**Numerics** (`scripts/bilayer_dimer_tilt.py`, floating point): with the best `λ` the part `N_X(W) e^{λW} / Z_X(λ)`, which step 2 bounds below by `e^{-εX}`, decreases only like `1/√X`.

| `Y` | `W/X` | `X = 20` | `X = 40` | `X = 80` | `log(N_X(W)/N_X)/X` at `X = 80` |
|---|---|---|---|---|---|
| 4 | 0.4 | 0.202 | 0.144 | 0.102 | -0.583 |
| 6 | 0.4 | 0.241 | 0.171 | 0.121 | -0.916 |
| 6 | 0.8 | 0.245 | 0.175 | 0.124 | -3.066 |

`N_X(W)` was log-concave in `W` in all these cases. If this were proved, step 2 would be shorter; the argument above does not use it.

**What it would and would not show.** It is the statement on the fragments, which is what "strongly fragmented" refers to. The source also says that every set of states with given values of all
`Q_φ` is exponentially small. Such a set is a union of fragments, so this is stronger and does not follow. The free group is of no use for it, since the `Q_φ` commute; it would need the
different argument that at finite flux the windows are spread over a number of values of `φ` proportional to `X`. The second global charge `𝒬` is not fixed here, as in line 490 of the source.

**Size in Lean**, estimated from sections 7 to 9 (2100 lines): 700 to 1000 lines. Step 1 about 200, by adding weights to `LargestFragment.lean`; the choice of `λ` about 200; independent blocks and
Chebyshev about 250; correction and conclusion about 250. No new finite checks.

## Sampling

The independent check found for the part of the largest class with the same word among samples with `W = 0`, circumference 4:
0.83, 0.63, 0.40, 0.25, 0.135, 0.066, 0.025 for lengths from 10 to 180, close to `e^{-0.02 X}`; a decay like `e^{-c √X}` did not fit. The
proved rate is far smaller: the bound of section 5 is below 1 only for `X` of order `10^{28}`.

## Points where a check is most useful

1. The word in Fact 0 is in the order of `x` and conserved also by the flips in the plaquettes that lie in one layer; there
   the chirality of one site changes, but this site has no dimer between the layers.
2. Lemma 1: `e_b (F ∖ B_b) ⊂ A_b`, and `π` is defined on `Γ`.
3. Section 5: the condition `W = 0` and the marks are the same in a whole class.
4. Whether "weakly fragmented" in the source is meant as the part of the largest sector in the states with `W = 0`. The source
   refers to "the terminology of Ref. [Sala et al.]" (line 503).
