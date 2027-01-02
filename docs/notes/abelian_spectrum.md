# Counting levels of a finite abelian double

Take a finite abelian group of order $q$, a square torus of period $L\ge1$
and $n=L^2$. Work on **all** $q^{2n}$ link states. In the convention of
[the two-field model](../conjectures/abelian_groups_topological_order.md)
set the two fields to zero. Weight the failed flatness and vertex tests by
$b_i$ and $J_i$, respectively, with no sign assumption.

[Tree gauge followed by Fourier transform](../../LGTLean/Examples/AbelianFlow/TreeFourier.lean)
diagonalizes [all the commuting tests](../../LGTLean/Examples/AbelianFlow/JointSpectrum.lean).
Each species has a neutrality constraint. There are also two free winding labels.
For a prescribed support of size $k$ the number of neutral labelings of one
species is $((q-1)^k+(q-1)(-1)^k)/q$. The two denominators cancel the $q^2$
choices of winding labels. Consequently
[`trace_exp_weighted`](../../LGTLean/Examples/AbelianFlow/PartitionFunction.lean)
gives, for complex $t$,

$$
 \mathrm{Tr}\, e^{tH}=F_t(b) F_t(J),\qquad
 F_t(b)=\prod_i (1+(q-1)e^{t b_i})+(q-1)\prod_i(1-e^{t b_i}).
$$

At $t=0$ this gives $q^{2n}$. For constant weights the four products reduce
to four powers. For positive weights the ground space has dimension $q^2$.

## Counting with uniform weights

For $W(k)=\binom{n}{k}((q-1)^k+(q-1)(-1)^k)$,
[`multiplicity`](../../LGTLean/Examples/AbelianFlow/Multiplicity.lean)
sums $W(k)W(l)$ over all pairs with $k b+l J=e$. A direct loop examines
$(n+1)^2$ pairs. Instead, [order the two streams](../../LGTLean/Examples/AbelianFlow/CountAlgorithm.lean)
by increasing and decreasing energy. For a lower cut one step advances either
the first stream or the second, with a running sum of the remaining weights.
Each step shortens one stream. At most $2(n+1)$ comparisons suffice.
Two cuts give an exact level even for negative, zero or equal weights.
These arithmetic counts exclude the bit cost of large integers.

[`CountCertificate.lean`](../../LGTLean/Examples/AbelianFlow/CountCertificate.lean)
identifies the executable results with the dimensions of the corresponding
spectral subspaces. The parameter `n` below is the **area**.

```lean
import LGTLean.Examples.AbelianFlow.CountCertificate
open LGT.AbelianFields.FourierTree

#eval levelCount 2 4 (1 : ℤ) 1 0  -- 4
#eval levelCount 2 4 (1 : ℤ) 1 2  -- 48
#eval cumulative 2 4 (1 : ℚ) 1 (· ≤ 2)  -- 52
#eval levelCount 2 4 (0 : ℤ) 0 0  -- 256
```
