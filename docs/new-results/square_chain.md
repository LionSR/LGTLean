# Magnetic strings on a chain of squares

The electric flux in an antisymmetric representation can move onto a
three-edge detour. The detour lowers the vacuum energy too. Comparing the
two energies *before* estimating the error makes it possible to resolve
the difference between neighboring charges even at large rank.

This note proves a fixed-coupling result on a special graph. The
[general graph bounds](magnetic_strings.md) use a different argument.
The Lean results used here cover the block estimates, the coefficient,
the error comparison and the limits. The gauge reduction and the
verification of the block hypotheses in this note are analytic proofs.

## Result

Join consecutive sites $v_0,\ldots,v_R$ by a direct edge and a second
path of three edges through two new sites. Each pair of paths is one
square. Neighboring squares have just one vertex in common. Fix $R\ge1$,
$N\ge4$, $w>0$ and a real $|t|\le1/20$. With normalized Haar measure,
take the $SU(N)$ Hamiltonian

$$
H=w\left(\sum_e C_e-t\sum_{\square}
 \big(\operatorname{Tr} U_\square+\overline{\operatorname{Tr}U_\square}\big)\right).
$$

Here $C_e$ is the positive link Casimir for generators normalized by
$\operatorname{Tr}(T_iT_j)=\delta_{ij}/2$. In `couplingHamiltonian` the
electric weights are $w$ and the magnetic coefficients are $-wt$.
Let $V_a$ be the physical energy infimum with a static pair in the
exterior power $R_a=\bigwedge^a\mathbb C^N$ and its dual at the ends,
minus the physical vacuum infimum. Use the representative-function core
throughout. Write

$$
 C_a=\frac{N+1}{2N}a(N-a),\qquad
 D=4C_1=2(N^2-1)/N,\qquad
 \ell_a=1-\frac{V_a}{w R C_a}\quad(1\le a<N).
$$

**Theorem.** Both energy infima are exactly $R$ times their single-cell
values. For every nontrivial charge the following bound holds, with
$e_4(N,a)$ defined below.

$$
 -\frac{50t^4}{(N-1)^2}
 \ \le\ 8N^4\ell_a+t^2 e_4(N,a)
 \ \le\ \frac{302t^4}{(N-1)^2}.                                      \tag{1}
$$

For $t\ne0$ the relative losses satisfy
$1>\ell_1>\ell_2>\cdots>\ell_{\lfloor N/2\rfloor}>0$ and
$\ell_a=\ell_{N-a}$. Thus $V_b/V_a>C_b/C_a$ for $1\le a<b\le N/2$.
In particular the deviation from electric Casimir scaling has a
definite sign at nonzero coupling. The energy itself is still strictly
concave in the integer charge on $[0,N]$, taking $V_0=V_N=0$.

At fixed $t$, for any lengths $R=R(N)$ and any charges $a/N\to\rho$
with $0\le\rho\le1$,

$$
 N^4\ell_a\ \longrightarrow\ \frac{3t^2}{2[2+\rho(1-\rho)]}.
$$

For any fixed positive integer $a$,

$$
 N^5(\ell_1-\ell_a)\ \longrightarrow\ \frac{3t^2}{8}(a-1).
$$

The first limit includes the endpoints. The second resolves the
difference that the first limit loses there. These are fixed-lattice
results. Squares sharing an **edge** introduce additional kinetic
couplings, so the factorization below does not apply to a square ladder
or the full square lattice.

## 1. Reduction to one charged cell

Work in units of $w$. Gauss invariance at the two interior sites of a
detour leaves its ordered holonomy $V$. Every value is represented by
setting two links to the identity, and product Haar measure pushes
forward to Haar measure. Each detour Casimir acts as $C_V$ by invariance
of the quadratic Casimir under conjugation. With $U$ the direct edge,
the cell Hamiltonian is

$$
 C_U+3C_V-tW,\qquad W=\operatorname{Tr}(U^\dagger V)+
 \overline{\operatorname{Tr}(U^\dagger V)}.
$$

Orient the holonomies so the bare matrix at the two endpoints is
$R_a(U)$. Reversing the convention replaces $a$ by $N-a$. A central
gauge transformation at a junction equates the center charges in the
two adjoining cells. Starting at the first endpoint fixes that charge
in **every** cell to $a$, or to $0$ for the vacuum. Equivalently, the
total center charge is the character for simultaneous multiplication
of both $U,V$ by a central element. Dropping the remaining endpoint
constraints embeds the physical space in the tensor product of these
fixed-charge cell sectors, with passive boundary indices. The sum of
their energy infima is a lower bound.

We show that the minimum in this relaxed cell sector occurs in the
endpoint type of $R_a(U)$, including $a=0$ with $R_0=1$. For clarity
compress to any finite set of detour irreducible representations closed
under duality and containing $1$, the defining representation and its
dual. Cutoffs below always refer only to this detour label. Such
compressions commute with the two endpoint group actions and with the
electric operator. They exhaust the core.

Split into $P$ (constant in $V$) and $Q=1-P$. On $P$ the bottom of
the electric energy is $C_a$, and outside the coefficient space of
$R_a(U)$ it is at least $C_a+2$. On $Q$ let $q$ be the detour center
charge. The two representations on $U,V$ cost at least
$C_{a-q}+C_q\ge C_a$ between them, with subscripts modulo $N$. The two
extra copies of $C_V$ cost at least $2C_1=D/2$, even if $q=0$.
These inequalities use `IsFluxMinimum.separation`,
`exteriorSeparation_ge_two`, the link gap and subadditivity of the
exterior cost. The latter also follows by expanding $C_a$ and using
$C_{N-a}=C_a$.

On $Q$ the shifted interacting form is at least
$D/2-2N|t|\ge 2D/5$. Moreover $PWP=0$ and
$\|WPp\|^2=2\|Pp\|^2$ by integration over $V$. Outside the indicated
endpoint type the form relative to $C_a$ is therefore at least

$$
 2\|p\|^2+(2D/5)\|q'\|^2-2\sqrt2 |t|\|p\|\|q'\|\ \ge 0
 \qquad(p\in P,\ q'\in Q).
$$

This uses the orthogonal decomposition into isotypic components of the
two endpoint actions, which commute with the Hamiltonian. The bare
state has energy $C_a$. Hence it suffices to minimize in its endpoint
type.

By Schur orthogonality, a copy of this type is encoded by a matrix
function satisfying

$$
 F(hUk^\dagger,hVk^\dagger)=R_a(h) F(U,V) R_a(k)^\dagger.
$$

Indeed the entries are the images of the standard matrix coefficients
under an intertwiner. In the isotypic decomposition the Hamiltonian
acts as the identity on the endpoint representation times an operator
on its multiplicity space. The Rayleigh quotient with matrix norm
$\int\operatorname{Tr}(F^\dagger F)/\dim R_a$ is precisely the quotient
on that multiplicity space. At fixed detour cutoff this space is
finite dimensional, as is also seen in the next section.

Choose a normalized minimizing $F$ there. The ordered product of the
$R$ cell matrices satisfies all junction constraints and the required
endpoint covariance. It has norm one since both $\int F^\dagger F$
and $\int FF^\dagger$ are the identity by invariance and normalization.
Integrating from the ends up to any chosen cell gives its original
energy contribution. The scalar vacuum product works in the same way.
This attains the tensor product lower bound. Taking the infimum over
the directed system of cutoffs proves the exact length statement on
the core, without assuming attainment in the untruncated space.

## 2. Put the vacuum and the string on the same space

Write $Z=U^\dagger V$. Endpoint covariance gives
$F(U,V)=R_a(U)X(Z)$ with
$X(kZk^\dagger)=R_a(k)X(Z)R_a(k)^\dagger$. This is an isometry for
normalized matrix trace. In these coordinates $P$ is spanned by the
unit vector $I$. The vacuum corresponds to scalar class functions times
$I$. Use the real part of the inner product. Let $J_i$ be the Hermitian
generator of $X(Z)\mapsto X(\exp(i\theta T_i)Z)$ with derivative $iJ_i$.
Write $S_i$ for the Hermitian generator on $R_a$ and $C_Z=\sum_i J_i^2$.
The change $U\mapsto U\exp(i\theta T_i)$ differentiates $R_a(U)$ and
$Z$ with opposite signs. Subtract $C_a$ and divide energies by $D$.
The unperturbed operator is then

$$
 A=A_0+K,\qquad A_0=\frac{4 C_Z}{D},\qquad
 K=-\frac{2}{D}\sum_i S_i J_i .
$$

Here $S_i$ acts by multiplication on the left. In what follows $A,A_0,K$
are restricted to $Q$. In particular $A\ge1/2$ and $A_0\ge1$.
Let $g=WI$, $W=\operatorname{Tr}Z+\overline{\operatorname{Tr}Z}$,
$W_Q=QWQ$ with cutoff compression understood, and $u=t/D$. Then
$\|g\|^2=2$ and $A_0g=g$. If $z$ is a scalar class function times $I$,
tracelessness and the invariant trace pairing give

$$
 \langle z,Kz\rangle=0,\qquad
 \|Kz\|^2=\frac{C_a}{(N^2-1)D}\langle z,A_0z\rangle.                  \tag{2}
$$

Indeed $\operatorname{Tr}(S_i S_j)/\dim R_a$ is a multiple of
$\delta_{ij}$ by simplicity, and summing over $i=j$ gives $C_a$.

Let $-s\le0$ be the vacuum ground energy in units of $D$, at the same
cutoff. The constant trial proves the sign. Set

$$
 B_0=A_0+s-uW_Q,\qquad B=A+s-uW_Q,\qquad f=B_0^{-1}g,\quad x=B^{-1}g.
$$

Since $2N|u|\le 4/75$, one has $B_0\ge(9/10)A_0$ and $B\ge2/5$.
The subspace of scalar class functions is invariant for $B_0$, so $f$
is scalar. The vacuum eigenvector has a nonzero constant component by
positivity on $Q$. Eliminating its high component gives
$s=u^2\langle g,f\rangle\le 3u^2$.

Put $v=Kf$. Then $Bf=g+v$ and $\langle f,v\rangle=0$ by (2).
The charged form shifted by the vacuum at the same cutoff, after
subtracting $C_a$ and dividing by $D$, is

$$
 \begin{aligned}
 s c^2-2uc\langle g,z\rangle+\langle z,Bz\rangle
  &=\langle z-ucx,B(z-ucx)\rangle-u^2 M c^2,\\
 M&=\langle f-x,B(f-x)\rangle=\langle v,B^{-1}v\rangle .
 \end{aligned}                                                        \tag{3}
$$

Here $c$ is the coefficient of $I$, taken real by an overall phase,
and $z\in Q$. Formula (3) is `LGT.blockForm_eq_sub_response`. It
exhibits the sign and cancels the common response before any estimate.
The loss $\delta=(C_a-V_a/(wR))/D$ at this cutoff satisfies

$$
 \frac{u^2 M}{1+u^2\|x\|^2}\le\delta\le u^2 M,\qquad
 \|x\|^2\le 2(5/2)^2\le13.                                            \tag{4}
$$

The trial on the left takes $c=1,z=ux$. Also
$\delta\le u^2\langle g,x\rangle\le5u^2$, since the vacuum shift
is nonnegative. This already gives $V_a>0$ and discrete curvature
$(2V_a-V_{a-1}-V_{a+1})/(wR)\ge(N+1)/N-10t^2/D>0$.

## 3. The four channels at zero coupling

Set $v_0=Kg$, $y=A^{-1}v_0$ and $L=\langle v_0,y\rangle$. Equation (3)
at zero coupling gives $L=\langle g,A^{-1}g\rangle-2$ by expanding the
square with $f=g$. We compute the first term in the original variables
$U,V$.

In one orientation the direct edge carries $R_a$ times the defining
representation. The other orientation has its dual on the extra
factor. Conjugating that product replaces $a$ by $N-a$ and restores the
defining factor. The detour in either case has Casimir $C_1$. For
$b\in\{a,N-a\}$, counted **twice** when the charges coincide, write

$$
 \alpha=(N+1)/N,\quad
 A_b=D-\alpha b,\quad H_b=D+(N-b)/N,\quad
 p_b=(N-b)/(N(b+1)).
$$

These two gaps and weights can be derived without a tensor-product
table. In an orthonormal basis of traceless Hermitian generators,
$2\sum_i T_i\otimes T_i=\mathrm{Swap}-I/N$ by adjoining the normalized
identity matrix. Thus the nonconstant part of the electric gap on the
direct edge in the product is

$$
 2\sum_i S_i^{(b)}\otimes T_i
 =\sum_{j=1}^b \mathrm{Swap}_{j,b+1}-(b/N)I
 =(1-b/N)I-(b+1)\Pi_{\wedge^{b+1}}.
$$

The last identity follows by splitting the antisymmetrizer into cosets
of permutations of the first $b$ slots, which are already antisymmetric.
Adding $D$ yields $A_b,H_b$. To see the weights, expand the trace of
the extra edge against the independent matrix entries on the detour.
Haar orthogonality gives $1/N$ times the identity on those coefficients.
The remaining sum over matrix entries on the direct edge is the squared
Hilbert–Schmidt norm of the projected unitary
$R_b(U)\otimes U$, divided by $N\dim R_b$. Thus the first weight is
$\binom{N}{b+1}/(N\binom{N}{b})=p_b$ and the other is $1-p_b$.
The two orientations are orthogonal by their detour center charges.

Define

$$
 S_a=\sum_{b=a,N-a}\left(\frac{p_b}{A_b}+\frac{1-p_b}{H_b}\right),
 \qquad e_4(N,a)=\frac{8N^4}{C_a}\left(\frac2D-S_a\right).
$$

This is the coefficient of Del Debbio, Panagopoulos, Rossi and Vicari
in [arXiv:hep-th/0111090v3, (3.9)–(3.11)](https://arxiv.org/pdf/hep-th/0111090#page=18),
with the two arguments displayed here in the order used in Lean.
The coupling and plaquette count should be translated separately.
For instance, in their conventions $t=2/g_{\rm YM}^4$ and there are
$2(d-2)$ plaquettes per axial edge in $d$ space-time dimensions.
Here there is one plaquette per direct edge. The equality concerns
the displayed coefficient only. No expansion for the full lattice
is assumed.

Combining the two denominators in each orientation removes a
cancellation of quantities of order $1/N$. The weighted gap shift has
mean zero and the product of its two absolute shifts is $2C_a/N$.
Hence

$$
 L=DS_a-2=-\frac{D C_a}{8N^4}e_4(N,a)
   =\frac{2C_a}{N}\sum_{b=a,N-a}\frac1{A_b H_b},\qquad
 \frac{4C_a}{ND^2}\le L\le\frac{8C_a}{ND^2}.                            \tag{5}
$$

We used $D^2/2\le A_b H_b\le D^2$. In particular (2) gives
$\|v_0\|^2=4C_a/(ND^2)\le L$ and $A\ge1/2$ gives
$\|y\|^2\le2L$.

## 4. Error relative to the difference

Here it matters that multiplying a low Fourier mode by $W$ costs a
bounded amount, even though $\|W\|_\infty=2N$. For any matrix function
$Y$ supported on the defining and dual Fourier blocks,

$$
 \|W_QY\|^2\le8\|Y\|^2,\qquad \langle Y,W_QY\rangle=0.                    \tag{6}
$$

The diagonal vanishes by center charge since $N\ge4$. For the norm,
bound $W^2$ by $4|\operatorname{Tr}Z|^2$ pointwise. The two blocks remain
orthogonal with this weight. On the defining block the weighted Gram
operator commutes with conjugation. The trace line has eigenvalue
$\int|\operatorname{Tr}Z|^4=2$ by the decomposition of the defining
representation times its dual into the trivial and adjoint
representations. The full trace is $N^2$, obtained by summing in the
orthonormal basis $\sqrt N Z_{ij}$. On the irreducible traceless part
the eigenvalue is therefore $(N^2-2)/(N^2-1)$. This proves the bound
componentwise, also on the conjugate block. For $Y=g$ projection removes
the constant component $2I$ of $Wg$, so $\|W_Qg\|^2\le12$.

Both $v_0$ and $y$ have the support required in (6), since $K$ and
$A$ preserve the detour label. The projection of $f$ onto these two
Fourier blocks is $\langle g,f\rangle g/2$. Indeed the scalar vacuum
equation is invariant under $Z\mapsto Z^\dagger$ and complex conjugation
with a dual-closed cutoff. Its solution is a real inversion-invariant
class function. On the two blocks the only such direction is
$\operatorname{Re}\operatorname{Tr}Z$. Consequently

$$
 2\langle v,y\rangle=\langle g,f\rangle L,\qquad
 \langle y,By\rangle=L+s\|y\|^2.
$$

Since $s\le3u^2$ and $s^2\le u^2$, (6) gives
$\|g-B_0g\|^2\le13u^2$ and
$\|v_0-By\|^2\le9u^2\|y\|^2$. In the first bound one uses
$2s^2\le u^2$, valid since $|u|\le1/150$.
Applying (2) to $f-g$, using (5) and $B_0\ge(9/10)A_0$, gives

$$
 \|v-v_0\|^2\le \tfrac59 L\,\langle f-g,B_0(f-g)\rangle.                 \tag{7}
$$

These are the hypotheses of `LGT.quadratic_response_bounds`. To see
the constants, set $E=\langle f-g,B_0(f-g)\rangle$. Coercivity gives
$0\le E\le(10/9)\cdot13u^2\le16u^2$, while expansion gives
$E=\langle g,f\rangle-2+2s$. Equation (7) now yields
$\|v-v_0\|^2\le9u^2 L$ and thus
$\|v-By\|^2\le2(9+18)u^2 L=54u^2 L$.
The identity

$$
 M=2\langle v,y\rangle-\langle y,By\rangle
       +\langle v-By,B^{-1}(v-By)\rangle
$$

puts the last term between $0$ and $135u^2L$. Substitution gives
$(1-12u^2)L\le M\le(1+151u^2)L$. From (4), or
`LGT.blockForm_loss_bounds`,

$$
 (1-25u^2)u^2 L\le\delta\le(1+151u^2)u^2 L.                             \tag{8}
$$

The estimates are uniform in the cutoff. Charged and vacuum minima
decrease separately to their core infima along the same directed family,
so (8) passes to their difference.

## 5. Resolving nearby charges

Use $\ell_a=D\delta/C_a$ and (5). In particular the loss is strictly
positive for $t\ne0$ and is bounded above and below by positive absolute
multiples of $t^2/N^4$. The coupling exponent in the general quadratic
upper bound is therefore attained on these graphs. Its rank dependence
need not be sharp.

The upper bound in (5) gives $-e_4/D^2\le64N^3/D^5\le2/(N-1)^2$.
The last inequality follows from
$(1-1/N^2)^5\ge1-5/N^2\ge(1-1/N)^2$.
Inserting this in (8) proves (1).
For $p_a'=a(N-a)\le p_b'=b(N-b)$ one has

$$
 e_4(N,b)-e_4(N,a)\ge(p_b'-p_a')/(N-1)^2.                              \tag{9}
$$

For a short proof, put $P_a=A_a A_{N-a}$, $Q_a=H_a H_{N-a}$.
The sum of reciprocal products in (5) is
$(A_aH_a+A_{N-a}H_{N-a})/(P_aQ_a)$. As $p_a'$ increases the numerator
decreases, $Q_a$ increases, and $P_b-P_a=\alpha^2(p_b'-p_a')$.
It follows that $(-e_4(N,a))P_a\ge(-e_4(N,b))P_b$.
Use $-e_4(N,b)\ge4$ from (5) and $P_a\le D^2=4(N-1)^2\alpha^2$.

For two distinct charges up to half rank the numerator difference in
(9) is at least one. Subtracting (1) for the two charges gives
$8N^4(\ell_a-\ell_b)\ge t^2(1-352t^2)/(N-1)^2>0$ when $t\ne0$.
Complex conjugation gives the remaining symmetry. The constants keep
the sign even for the two closest numerators.

Dividing both gaps in (5) by $N$ gives
$e_4(N,a)\to-12/[2+\rho(1-\rho)]$. At fixed charge,
$N[e_4(N,a)-e_4(N,1)]\to3(a-1)$.
Both limits survive (1). For charge two the exact rational expression
in DPRV (3.14) gives $3/N-1/N^2+O(N^{-3})$, half the two printed
asymptotic coefficients. See the [algebraic check](../paper-gaps/dprv02_string_coefficient.tex).
The order $1/N$ of that coefficient difference is unchanged.

## What to check

* [QuadraticResponse](../../LGTLean/Net/QuadraticResponse.lean) proves
  (3) and the block estimates leading to (8) in real inner product spaces.
* [MagneticCoefficient](../../LGTLean/Models/YangMills/ExteriorFlux/MagneticCoefficient.lean)
  proves the coefficient identity, bounds and (9).
  [CoefficientLimit](../../LGTLean/Models/YangMills/ExteriorFlux/CoefficientLimit.lean)
  proves the limits and the check of (3.14).
* [SquareResponse](../../LGTLean/Models/YangMills/ExteriorFlux/SquareResponse.lean)
  derives (1) from (8) and the value of $L$, then proves strict ordering
  and both limits under (1).
* `python3 scripts/numerics/check_magnetic_strings.py` checks the channel
  calculation by independent exact dimensions and Casimirs.

The passage from the lattice to these hypotheses, including the endpoint
contraction and the low Fourier moment bound, is proved here on paper.
The Lean statements do not assert that this reduction has been formalized.

## Why the position of the endpoints matters

Keep the cells but join opposite corners, so each route now has length
two. For the defining charge, still with $N\ge4$ and $|t|\le1/20$,

$$
 -12t^2/D\le \frac{V_1}{wR}
    -\left(2C_1-\frac{|t|}{N}\right)\le6t^2/D.                            \tag{10}
$$

In particular there is no universal quadratic upper bound on the
loss for the defining charge. On such a square a height rising by two
between the endpoints changes on every edge. This is precisely the
obstruction excluded by `HasStringHeight` for this charge.

To prove (10), reduce as in Section 1 above, with one-cell kinetic operator
$2C_U+2C_V$. In the relaxed charge-one sector the bottom coefficient
spaces are the entries of $U$ and $V$. If both labels are nontrivial
the energy is at least $4C_1$. If only one is nontrivial it could have
a different representation of center charge one, which requires a
little care. Split by endpoint type as before. In the defining type
the two spaces above exhaust the one-label possibilities. In the other
types the subspace with just one occupied label has energy at least
$2C_1+4$. Its compressed magnetic term vanishes, because integrating
against the other variable can transfer a single occupied label only
if it is defining or dual, and center charge one excludes the dual.

Write $P$ for the whole one-label subspace and $Q$ for its complement in
the relaxed sector. Each of the two orientations of the occupied edge
has multiplication norm $\sqrt2$ for $W$ by integration over the empty
edge. Hence $\|WP\|\le2$. The compression $PWP$ on the defining type is
the two-by-two swap divided by $N$, tensored with the identity on the
coefficient space. Indeed the diagonal vanishes and the normalized
matrix element between $U$ and $V$ is

$$
 \frac1N\int\operatorname{Tr}(U^\dagger V)\,
      \left(\operatorname{Tr}(U^\dagger V)+
      \overline{\operatorname{Tr}(U^\dagger V)}\right)=\frac1N.
$$

The equality for every matrix coefficient follows from endpoint
equivariance. On $Q$ the interacting energy above $2C_1$ is at least
$2C_1-2N|t|\ge D/3$. Completing the square costs at most $12t^2/D$
below the bottom of the compressed two-by-two problem. The matrix
trial $(U+\operatorname{sgn}(t)V)/\sqrt2$ for $t\ne0$ attains its
upper bound and contracts across cells as in Section 1. At zero use
$U$. For the vacuum, splitting off constants gives shifted high block
at least $D/3$ even without endpoint constraints, and the coupling
vector has squared norm two. Thus the vacuum energy per cell is in
$[-6t^2/D,0]$. Summing the lower bounds and using the physical product
trials proves (10). This comparison is also an analytic argument.
