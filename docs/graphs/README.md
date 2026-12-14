# Paper dependence maps

Select a result to see its Lean status, links to the declarations where available, and the recorded results it uses or is used by. The viewer has a searchable list and expandable sections. Arrows show selected uses in the written proofs.

| Paper | Interactive map | Static map | Coverage table |
| --- | --- | --- | --- |
| The directed landscape | [Open](https://cjanjigi.github.io/KPZ/docs/?paper=directed-landscape) | [Dependence map](paper-results/directed-landscape.md) | [Coverage](../coverage/directed-landscape.md) |
| The Green’s function of the parabolic Anderson model and the continuum directed polymer | [Open](https://cjanjigi.github.io/KPZ/docs/?paper=greens-cdrp) | [Dependence map](paper-results/greens-cdrp.md) | [Coverage](../coverage/greens-cdrp.md) |
| Ergodicity and synchronization of the Kardar–Parisi–Zhang equation | [Open](https://cjanjigi.github.io/KPZ/docs/?paper=kpz-ergodicity) | [Dependence map](paper-results/kpz-ergodicity.md) | [Coverage](../coverage/kpz-ergodicity.md) |
| Jointly invariant measures for the Kardar–Parisi–Zhang equation | [Open](https://cjanjigi.github.io/KPZ/docs/?paper=kpz-horizon) | [Dependence map](paper-results/kpz-horizon.md) | [Coverage](../coverage/kpz-horizon.md) |
| Integration by parts and invariant measure for KPZ | [Open](https://cjanjigi.github.io/KPZ/docs/?paper=brownian-invariance) | [Dependence map](paper-results/brownian-invariance.md) | [Coverage](../coverage/brownian-invariance.md) |
| Sufficient statistics and extreme points | [Open](https://cjanjigi.github.io/KPZ/docs/?paper=dynkin) | [Dependence map](paper-results/dynkin.md) | [Coverage](../coverage/dynkin.md) |
| Directed polymers and the quantum Toda lattice | [Open](https://cjanjigi.github.io/KPZ/docs/?paper=oconnell-toda) | [Dependence map](paper-results/oconnell-toda.md) | [Coverage](../coverage/oconnell-toda.md) |
| Brownian Gibbs property for Airy line ensembles | [Open](https://cjanjigi.github.io/KPZ/docs/?paper=corwin-hammond-airy) | [Dependence map](paper-results/corwin-hammond-airy.md) | [Coverage](../coverage/corwin-hammond-airy.md) |
| KPZ line ensemble | [Open](https://cjanjigi.github.io/KPZ/docs/?paper=corwin-hammond-kpz) | [Dependence map](paper-results/corwin-hammond-kpz.md) | [Coverage](../coverage/corwin-hammond-kpz.md) |
| Viscous shock fluctuations in KPZ | [Open](https://cjanjigi.github.io/KPZ/docs/?paper=kpz-shocks) | [Dependence map](paper-results/kpz-shocks.md) | [Coverage](../coverage/kpz-shocks.md) |

The interactive maps open on GitHub Pages. GitHub renders the static dependence maps and coverage tables directly. To preview the viewer from a clone, run:

```sh
node scripts/serve-docs.mjs
```

Open [the local viewer](http://127.0.0.1:4173/). It loads Cytoscape and MathJax from the CDN. The accessible result list and detailed connections also work when those scripts are unavailable. The `docs/` directory has a static landing page and can be served directly.

## GitHub Pages hosting

GitHub Pages serves the root of `main`. The viewer is under [`/KPZ/docs/`](https://cjanjigi.github.io/KPZ/docs/). Its links to paper guides and Lean declarations open their GitHub pages. [GitHub Pages instructions](https://docs.github.com/en/pages/getting-started-with-github-pages/configuring-a-publishing-source-for-your-github-pages-site)

## Update the maps

Edit the numbered coverage tables in `docs/coverage/` to update Lean status and references. The script records section groupings, the selected source dependencies, and display titles for selected results. Regenerate the interactive data and static maps after editing a coverage table or adding an arrow.

```sh
node scripts/build-paper-maps.mjs
node scripts/build-paper-maps.mjs --check
```

Use the [coverage key](../status.md) for status definitions and the [continuation guide](../continuation.md) to pick up open proof work.
