# Paper dependence maps

Select a result to see its Lean status, links to the declarations where available, and the recorded results it uses or is used by. The viewer has a searchable list and expandable sections. Arrows show selected uses in the written proofs.

| Paper | Interactive map | Coverage table |
| --- | --- | --- |
| The directed landscape | [Open](../paper-map.html?paper=directed-landscape) | [Coverage](../coverage/directed-landscape.md) · [Static dependence map](../coverage/directed-landscape-dependencies.md) |
| The Green’s function of the parabolic Anderson model and the continuum directed polymer | [Open](../paper-map.html?paper=greens-cdrp) | [Coverage](../coverage/greens-cdrp.md) |
| Ergodicity and synchronization of the Kardar–Parisi–Zhang equation | [Open](../paper-map.html?paper=kpz-ergodicity) | [Coverage](../coverage/kpz-ergodicity.md) |
| Jointly invariant measures for the Kardar–Parisi–Zhang equation | [Open](../paper-map.html?paper=kpz-horizon) | [Coverage](../coverage/kpz-horizon.md) |
| Integration by parts and invariant measure for KPZ | [Open](../paper-map.html?paper=brownian-invariance) | [Coverage](../coverage/brownian-invariance.md) |
| Sufficient statistics and extreme points | [Open](../paper-map.html?paper=dynkin) | [Coverage](../coverage/dynkin.md) |
| Directed polymers and the quantum Toda lattice | [Open](../paper-map.html?paper=oconnell-toda) | [Coverage](../coverage/oconnell-toda.md) |
| Viscous shock fluctuations in KPZ | [Open](../paper-map.html?paper=kpz-shocks) | [Coverage](../coverage/kpz-shocks.md) |

The HTML viewer runs on a static web server. GitHub's file view shows the viewer source and renders the Markdown coverage tables directly. To preview the viewer from a clone, run:

```sh
node scripts/serve-docs.mjs
```

Open [the local viewer](http://127.0.0.1:4173/). It loads Cytoscape and MathJax from the CDN. The accessible result list and detailed connections also work when those scripts are unavailable. The `docs/` directory can be served directly as a static site.

## Update the maps

Edit the numbered coverage tables in `docs/coverage/` to update Lean status and references. The script records section groupings, the selected source dependencies, and display titles for selected results. Regenerate the JSON after editing a coverage table or adding an arrow.

```sh
node scripts/build-paper-maps.mjs
node scripts/build-paper-maps.mjs --check
```

Use the [coverage key](../status.md) for status definitions and the [continuation guide](../continuation.md) to pick up open proof work.
