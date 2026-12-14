# Directed polymers and the quantum Toda lattice

Neil O’Connell. *The Annals of Probability* **40** (2012), 437–458. [Published paper](https://doi.org/10.1214/10-AOP632)

[Interactive map](https://cjanjigi.github.io/KPZ/docs/?paper=oconnell-toda) · [Static dependence map](../graphs/paper-results/oconnell-toda.md) · [Paper coverage](../coverage/oconnell-toda.md)

## The zero-drift Markov theorem

Theorem 3.1(1) identifies the image of Brownian motion under O’Connell’s path transform as a Markov diffusion. Lean proves the **zero-drift, all-finite-rank** case. It gives a smooth Whittaker function and a conservative transition semigroup. At each fixed positive time, the transition law is conditional on the entire past of the transformed process. The generator on smooth compactly supported test functions is $\tfrac12\Delta+\nabla\log\psi_0\cdot\nabla$. The accepted axiom check for this declaration reports `propext`, `Classical.choice`, and `Quot.sound`. [`ocy_toda_markov`](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/Frozen/KM/OCYEnsemble/OcyTodaMarkov.lean#L20)

## The polymer partition function

Lean identifies the first transformed coordinate, using the reversed row order, with the logarithm of the positive unit-temperature semi-discrete partition function. Together with the Markov theorem, this supplies the path-transform and diffusion ingredients of Corollary 4.1. The corollary also specifies the entrance density by a spectral integral. The snapshot’s entrance-law construction uses compact-window limits. The comparison to that explicit density and the Laplace transform in Corollary 4.2 remain open. [`ocy_first_curve_eq_log_zSd`](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/Frozen/KM/OCYEnsemble/OcyFirstCurveEqLogZSd.lean#L19) · [Entrance law construction](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/Polymer/OCY/TodaEntranceCompactMarkov.lean)

## Where to continue

The [intertwining](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/Polymer/OCY/TodaIntertwining.lean), [finite-start hidden-history law](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/Polymer/OCY/TodaFiniteStartObservedHistory.lean) and [Whittaker ground state](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/Polymer/OCY/TodaGroundState.lean) are starting points. Extending the Markov theorem to nonzero drift requires tracking the drift through the Whittaker and entrance arguments. The entrance-process versions of the conditional triangle law and of the Brownian endpoint transform in Theorem 3.1(2)–(3) lack exact certificates in this snapshot.

The related top-curve Gibbs result was developed for the first-curve case of [Corwin–Hammond’s KPZ line ensemble](corwin-hammond-kpz.md). It identifies a conditional path law on a compact interval by an exponential tilt of a Brownian bridge. [`ocy_top_curve_gibbs`](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/Frozen/KM/OCYGibbs/OcyTopCurveGibbs.lean)
