# KPZ notation

This notation is shared by the paper guides. The linked Lean declarations record each library’s exact domains and hypotheses.

| Object | Notation and convention |
| --- | --- |
| Ordered space-time pairs | $(s,y)$ is the initial time and position, $(t,x)$ the terminal time and position, with $s<t$. The directed landscape paper orders the components as $(x,t;y,s)$ and requires $t<s$. |
| Heat kernel | $\rho(\tau,z)=(2\pi\tau)^{-1/2}\exp(-z^2/(2\tau))$ for $\tau>0$. |
| Green field | $Z_\beta(t,x\mid s,y)$ solves the multiplicative stochastic heat equation with diffusivity $1/2$ and noise coefficient $\beta$. The normalized field is $R_\beta(t,x\mid s,y)=Z_\beta(t,x\mid s,y)/\rho(t-s,x-y)$. On the time diagonal the normalized field has the specified extension with value one. |
| Superposition | $Z_\beta(t,x\mid s;\mu)=\int Z_\beta(t,x\mid s,y)\,\mu(dy)$ for a nonnegative initial measure $\mu$. Finite positive superposition defines the logarithmic height. |
| Pinned height | For a strictly positive initial profile, the Cole–Hopf height is the logarithm of the SHE solution. Pinning gives $h(t,x)-h(t,0)$, a representative of the additive-height quotient. |
| Brownian drift | $B(x)+\lambda x$ denotes a pinned, two-sided standard Brownian motion with drift $\lambda$. A joint law on multiple drifts is a law of a tuple of profiles. |
| Busemann cocycle | The signed family $b^{\lambda\pm}$ uses the two one-sided limits in the slope parameter. The signs label these one-sided limits. |
| Directed landscape | $\mathcal L(x,r;y,t)$ is a directed last-passage value. At an intermediate time $s$, composition is the maximum over $z$ of $\mathcal L(x,r;z,s)+\mathcal L(z,s;y,t)$. |
| Inverse temperature | Large positive $\beta$ indicates low temperature. The zero-temperature LPP limit is a max-plus limit. When using the horizon paper's scalings, keep its spatial, slope and height rescalings explicit. |
