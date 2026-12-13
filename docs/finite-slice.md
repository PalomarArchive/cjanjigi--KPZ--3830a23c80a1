# Finite-slice proof notes

This is a working mathematical specification for DOV §11.2. It records the route used to develop the finite-slice estimates. See the [work index](directed-landscape-index.md) for the corresponding Lean source. Labels and line numbers refer to the TeX source of [arXiv:1812.00309v7](https://arxiv.org/abs/1812.00309v7).

## Coordinates and exact one-sided decomposition

Fix a compact parameter $b>0$. One sufficient choice of $N_b\ge1$ ensures $2n^{-1/3}(2b+1)\le 1/(2b)$ for $n\ge N_b$. For the terminal-time increment use $|x|,|y|,|t|,|s|,|s+r|\le b$, $H=s-t\ge b^{-1}$, and $nt,ns,n(s+r)\in\mathbb Z$. First take $r>0$, so $r\ge1/n$. Put
```math
 X_v(w)=v+2wn^{-1/3},\quad A=X_t(x),\quad Y=X_s(y),\quad C=X_{s+r}(y),\quad D=C-A,
 \qquad \ell=-nt,\quad k=-ns,\quad j=-n(s+r).
```
Thus $A<Y<C$ and $j<k<\ell$. For $u\le v$, write $V_{i:h}(u,v)$ for `PathLaws.DL.lastPassage` on the ordered interval $[u,v]$ with local profiles $i,i-1,\ldots,h$, i.e. the local row at index $d$ is $B_{i-d}$. The weak simplex includes equal jump times and degenerate intervals. The centered value for any admissible pair is
```math
 \mathcal L_n(x,t;y,s)
 =n^{1/6}\bigl[V_{\ell:k}(A,Y)-\sqrt n\,((s-t)+(Y-A))\bigr].
```
The analogous formula with endpoint $(C,j)$ gives the later value. This is precisely the grid form of `E:last-pass`, 2904–2915, using the corrected §2 convention at 517–565.

The seam coordinate $w$ is admissible exactly when $U=X_s(w)\in[A,C]$, so $w\in[x-\tfrac12n^{1/3}H, y+\tfrac12n^{1/3}r]$. Define $J(U)=V_{\ell:k}(A,U)+V_{k:j}(U,C)$; let $U_*$ be its greatest maximizer and $Z=X_s^{-1}(U_*)$. The affine change has positive slope. The centering of the two pieces sums to the full centering for every $U$. Evaluating the common-row cut at $Y$ gives
```math
 \mathcal L_n(y,s;y,s+r)\le
 \mathcal L_n(x,t;y,s+r)-\mathcal L_n(x,t;y,s)
 =\mathcal L_n(Z,s;y,s+r)+\mathcal L_n(x,t;Z,s)-\mathcal L_n(x,t;y,s).
```
The long prefix has $nH+1$ rows and the short suffix $nr+1$. They are evaluated on the **same** environment and share row $k$. Independence of these shared-row fields is unavailable and unnecessary. [DOV `L:metric`, 809–823, and `E:Ln`, 2950–2958.]

## Greatest common-row cut

Prove the following deterministic statement for arbitrary continuous profiles. For $a,d\in\mathbb N$, $f:\texttt{RowProfiles}(a+d+1)$ and $I:\texttt{TimeInterval}$, use the existing seam constructors with common-row prefix index $a$, common-row suffix index $d+1$, and adjacent-row suffix index $d$. On $U\in[I.1,I.2]$, let $J(U)$ be the common-row sum and $J'(U)$ the adjacent-row sum with that same prefix. If $M$ is the full last-passage value, then
```math
 \exists U_*\in[I.1,I.2],\quad J(U_*)=J'(U_*)=M,\qquad
 \forall U\in[I.1,I.2],\quad J(U)=M\implies U\le U_*.
```
This also yields that $U_*$ is the greatest adjacent-row maximizer. In the application $a=nH, d=nr-1$. The statement includes $a=0$, $d=0$ and $I.1=I.2$.

Use the weak jump tuple and its endpoint extension. In local zero-based row order the seam occupies the closed interval from extended coordinate $a$ to coordinate $a+1$. A common cut $U$ of a full optimal tuple lies anywhere in that interval, while the adjacent cut uses coordinate $a+1$. Conversely, optimal tuples of each piece concatenate to a full optimal tuple whenever the sum is $M$. In the common case the two seam-row increments telescope. In the adjacent case insert the jump at $U$. Hence $J'(U)=M$ implies $J(U)=M$, and each $J(U)=M$ has a maximizing adjacent cut at some $V\ge U$. Take $U_*$ as the greatest seam-exit coordinate on the compact nonempty fiber of full optimal tuples. The coordinate is continuous and the fiber is closed in the compact simplex by continuity of `pathLength`. This route also covers endpoints and simultaneous jumps. Equality of the two suprema alone would give no relation between their rightmost cuts. [DOV `E:jump`, 554–565, `L:metric`, 809–819, and `E:Ln`, 2956–2958.]

Use `lastPassage_attained_ordinary`, `isCompact_jumpSimplex_ordinary`, `continuous_pathLength_ordinary`, `continuous_jumpCoordinate`, and the finite composition definitions and common-/adjacent-row results. Follow the provider tuple splits/joins when proving the cut correspondences. This packet is independent of Brownian laws, short-slice scaling and any localization estimate. Verify the consumed composition anchors and providers against the controller's accepted base at dispatch. Finite simplex, attainment, composition statement approval.

## Brownian process identifications and localization

For a block traversed from a fixed left endpoint $A$, put its independent half-paths in traversal order, $g_{i+1}(v)=B_{\ell-i}(A+v)-B_{\ell-i}(A)$ for the prefix. Then `shortExitBulkValue` on $[0,U-A]$ reads $V_{\ell:k}(A,U)$. For a block with fixed right endpoint $C$, use reverse traversal order and reversed increments. For the shared short suffix, $g_{i+1}(v)=B_{j+i}(C)-B_{j+i}(C-v)$, $0\le i<nr+1$. The bulk readout on $[0,C-U]$ equals $V_{k:j}(U,C)$. The adjacent suffix uses the same formula for $0\le i<nr$. Row zero is an unused extra Brownian coordinate in each marginal input vector. The equalities are simultaneous in $U$ on the same original environment. Translation and addition of a row constant act on each weak jump tuple by a time shift and cancellation of the row constant. For the right-anchored block first use `lastPassage_reverse` with reflection constant $C$. These operations preserve collapsed intervals. [DOV §2, 528–565, `L:rev-wm-fact`, 1201–1218, and `E:Wf-one`, 975–982.]

The distributional transport needs an explicit finite input adapter. Restrict to the block and an unused row, retain row independence by injective reindexing, and use `continuous_forwardIncrementHalfPath`, `continuous_reversedIncrementHalfPath`, and the corresponding half-family Brownian and independence lemmas. To identify its finite path law with `rectangleBrownianInputLaw`, apply the coordinate product-map formula and uniqueness of the standard Brownian half-path law, with a rectangular model law from `last_passage_model_law`. The extra coordinate may be chosen outside the full traversed block since DOV starts with rows indexed by $\mathbb Z$. For independence of the two adjacent bulk curves, work on the original sample with their disjoint original row sets. Each curve uses a single deterministic anchor and a Borel coordinate map, so restriction and composition preserve that independence. No auxiliary row is needed for this independence statement. [DOV 2904 and `L:wm-max`, 2241–2249, 2278–2303.]

For the adjacent sum set $p=nH+1$, $q=nr$, $N=p+q$, $\theta=p/N$, and $\eta=\min(\theta,1-\theta)$. The two zero-start processes are evaluated at $D v$ and $D(1-v)$ for $v=(U-A)/D\in[0,1]$. A Brownian dilation to total duration $1$ and a common positive factor $\sqrt D$ preserve maximizing $v$. The precise event to bound is
```math
 \Pr\{\exists v\in[0,1]:\ v\text{ maximizes the adjacent sum and }
   |v-\theta|>m\eta^{1/3}N^{-1/3}\}\le C_0 e^{-c_0m^{3/4}}\quad(m>0).
```
Use all maximizers to avoid measurable selection. Express the event by a countable union over positive rational margins of equalities of the maximum on $[0,1]$ and on the closed exterior cut intervals, using a countable dense set on each nonempty interval. This gives measurability for measurable path-valued inputs. The deterministic event for the greatest shared cut is then contained in it. If only a.e. measurability of the original inputs is available, use the path-space law or choose measurable versions before transporting the event.

The nominal spatial center is
```math
 Z_{\mathrm{row}}=X_s^{-1}(A+D\theta)
 = f_r(x,y)+\tfrac12 n^{1/3}D\,
      \frac{r}{(H+r)(n(H+r)+1)},\qquad
 f_r(x,y)=x+(y-x)\frac{H}{H+r}.
```
The correction is $O_b(n^{-2/3})$; $|f_r(x,y)-y|=O_b(r)$. Since $N\asymp_b n$, $D=O_b(1)$ and $\eta\le q/N=O_b(r)$, the Brownian localization radius converts to $O_b(mr^{1/3})$. For $r\ge1/n$, both deterministic shifts are $O_b(r^{1/3})$. Thus after a constant shift of the tail parameter and enlargement of the prefactor for bounded $m$, the result is $\Pr(|Z-y|>mr^{1/3})\le C_b e^{-c_bm^{3/4}}$, or the corresponding event containment. [DOV `L:wm-max`, 2241–2249, `E:Z-y` and `E:Z-y'`, 2988–2996.]

The localization estimate itself is a further proof packet. Use the accepted `brownian_global_log_time_barrier` at the two deterministic reference durations $\theta$ and $1-\theta$ after scaling. Anchor the maximum from below by `brownian_bulk_general_one_point_tail` at those durations, or use the full bulk one-point bound. Here is a deterministic criterion for `L:calculation`, 2255–2272 and 2293–2303. For $Q=N^{1/3}|v-\theta|/\eta^{1/3}\ge1$, the shape deficit times $N^{1/6}$ is
```math
 N^{2/3}\bigl[(\sqrt v-\sqrt{\theta})^2+
                  (\sqrt{1-v}-\sqrt{1-\theta})^2\bigr]\ge cQ.
```
Indeed use the term with reference size $\eta$, whose denominator after rationalizing is at most $4(\eta+|v-\theta|)$, and $N\eta\ge1$. The normalized barrier remainders are at most $C(1+\sqrt Q)(\lambda+1+\log^{2/3}(1+Q))$ on the event of barrier level $\lambda\ge1$. For each reference fraction $\beta\in\{\theta,1-\theta\}$ and actual fraction $u\in\{v,1-v\}$ paired in the same order, use $N^{1/3}\beta^{1/3}|u/\beta-1|\le Q\beta^{-1/3}$ and $|\log(u/\beta)|\le 2|u/\beta-1|$ for $u/\beta\ge1/2$. For $0<u/\beta<1/2$, $N^{1/3}\beta^{1/3}\le2Q\beta^{-1/3}$; the prefactor $\beta^{1/3}\sqrt{u/\beta}$ absorbs the extra logarithms in $\beta^{-1/3}$ and $|\log(u/\beta)|$. The endpoint term at $u=0$ vanishes by continuity. Taking $Q\ge K\lambda^2$ with large fixed $K$ makes the far bound strictly lower than the anchor lower bound. Strict separation excludes ties outside the window. The failure probability is $O(e^{-c\lambda^{3/2}})$, yielding the claimed exponent in $m$. [DOV `L:calculation`, 2255–2272 and 2480–2543, and the algebra repair in DL-ERRATA.]

## Quantitative estimates after the geometry packet

- **Short slice.** For $T=C-U\ge0$, the expression inside $n^{1/6}$ has center $\sqrt n(r+T)$. Apply `brownian_short_slice_scaled_tail` with row count $d_s=nr+1$ and dilation amplitude $\sqrt\rho$ for $\rho=d_s/n=r+1/n$. Its center is $\sqrt{d_s/\rho}(\rho+T)=\sqrt n(\rho+T)$; after multiplication by $n^{1/6}$ the exact adjustment to the DOV centered value is $+n^{-1/3}$. This choice matches the linear slope for **all** $T\ge0$. The normalized tail scale in DOV units is $n^{1/6}\sqrt\rho\,d_s^{-1/6}=\rho^{1/3}\le(2r)^{1/3}$, and $n^{-1/3}\le r^{1/3}$. For $r\le2b$, the simultaneous upper tail at height $a r^{1/6}$ therefore has exponent $3/4$ in $a$, by the minimum in the scaled tail and an enlarged prefactor for bounded $a$. The $3/2$ upper exponent claimed at all heights in `E:ln-1` is unnecessary. For the lower bound at $w=y$, $T=r$ and $2\sqrt{d_s r}\ge2\sqrt n\,r$. The one-point lower tail gives exponent $3/2$ at scale $n^{1/6}\sqrt r\,d_s^{-1/6}\le r^{1/3}$. [DOV `E:Z-bdd`, `E:ln-1`, 2959–2973, and DL-TAILROUTE.]
- **Global long-slice difference.** Let $V=U-A\in[0,D]$, $p=nH+1$, and $\rho=p/n$. Its shape minus center is exactly $-\sqrt n(\sqrt V-\sqrt\rho)^2+n^{-1/2}$ before multiplication by $n^{1/6}$. The global log-time barrier at reference $\rho$ controls the upper envelope at height $C_b(1+\lambda)$ with failure $O_b(e^{-c_b\lambda^{3/2}})$. To see the deterministic bound, set $z=\sqrt{V/\rho}$. The normalized shape penalty is $-\rho^{1/3}p^{2/3}(z-1)^2$ and the barrier remainder is $\rho^{1/3}z[\lambda+B\log^{2/3}(1+2p^{1/3}|\log z|)]$. The ratio $z$ is bounded above by compactness. Near $1$ absorb logarithmic growth by half the quadratic penalty; below $1/2$ absorb the $p$-dependent log by the same penalty and use boundedness of $z\log^{2/3}(1+|\log z|)$. At $z=0$, the Brownian value is zero. At $U=Y$, $Y-A=H+O_b(n^{-1/3})$ and is bounded away from zero. The centered shape there is $O_b(1)$, so the one-point bound supplies the lower anchor. A union bound yields $\Pr(\sup_w[\mathcal L_n(x,t;w,s)-\mathcal L_n(x,t;y,s)]>u)\le C_b e^{-c_bu^{3/2}}$ on the admissible seam for $u>0$. An upper bound on $V/\rho$ suffices; the compact assumptions allow $V=0$. [DOV `E:Z-large`, 2974–2979.]
- **Local long-slice modulus.** Use $w\in[y-\epsilon,y+\epsilon]$, $0<\epsilon\le1$, intersecting with the seam domain when evaluating the joining point. The long-prefix Brownian duration is positive throughout the full window by the choice of $N_b$. If $r$ is small, the full window can extend beyond $C$; the long-prefix curve itself is defined there. For two window points the duration difference is $h=2n^{-1/3}|w-w'|$ and the smaller duration $V$ is bounded below. Thus $h\le A_b Vp^{-1/3}$. The accepted `brownian_bulk_increment_general_strict_tail` centers the raw increment by $h\sqrt{p/V}$, with exponent $3/2$. The difference from $h\sqrt n$ in DOV units is $O_b(|w-w'|)$, and $n^{1/6}\sqrt h=\sqrt{2|w-w'|}$. A one-dimensional dyadic chaining argument from the midpoint, using continuity of the same long-prefix readout and summing tails at thresholds of order $u 2^{-k/4}$, gives $\Pr(\sup_{|w-y|\le\epsilon}|\mathcal L_n(x,t;w,s)-\mathcal L_n(x,t;y,s)|>u)\le C_b e^{-c_b u^{3/2}\epsilon^{-3/4}}$. Enlarge the constant when $u/\sqrt\epsilon$ is bounded. This uses the accepted increment bound with exponent $3/2$; a Gaussian exponent is unnecessary here. [DOV `P:dyson-tails`, 717–724, `L:levy-est`, 743–759, and `E:mod-bd-2`, 2983–2988.]
- **Both regimes.** Set $u=a r^{1/6}$ and $\epsilon=u r^{1/6}=a r^{1/3}$. If $0<\epsilon\le1$, pointwise either the join is outside the window or its long-slice difference is at most the local supremum. The two bad events have exponents proportional to $(\epsilon/r^{1/3})^{3/4}=a^{3/4}$ and $u^{3/2}\epsilon^{-3/4}=a^{3/4}$, respectively. If $\epsilon>1$, the global bound applies and $u^{3/2}\ge a^{3/4}$. Combine with the one-sided decomposition using a threshold split and union bound. The zero-displacement strict event is empty. A start-time move follows by reversing signed row and Brownian time coordinates and reflecting the two macroscopic endpoints; grid times are needed for exact negation of the row labels. For a pair with both times changed, compare through the interval with the earlier start and later end, keeping $x,y$ fixed. Its length stays at least $b^{-1}$; at most two nonzero single-coordinate moves are needed and each is bounded by the norm of the temporal displacement. [DOV `L:tail-lpp`, 2933–2951, `E:mod-bd`, 2998–3007.]
