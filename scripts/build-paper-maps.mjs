import { readFile, writeFile } from 'node:fs/promises';

const docs = new URL('../docs/', import.meta.url);
const snapshot = '83ea99685e3882836ca01efc9af37edb7784da4f';
const repo = 'https://github.com/cjanjigi/KPZ';
const papers = {
  'directed-landscape': {
    title: 'The directed landscape',
    authors: ['Duncan Dauvergne', 'Janosch Ortmann', 'Bálint Virág'],
    columns: ['label', 'topic', 'scope', 'links'],
    sections: ['Main results', 'Brownian melon and Airy inputs', 'Finite last-passage paths', 'Melon transform', 'Reversal and multipaths', 'Airy last passage', 'Path localization', 'The Airy sheet', 'Sheet composition', 'Landscape law', 'Brownian convergence', 'Landscape geodesics', 'Geodesic convergence'],
    topics: {'2.1': 'Airy line ensemble convergence', '2.5': 'Brownian edge tails', '3.2': 'Finite metric composition', '4.1': 'Melon invariance', '6.3': 'Airy last-passage asymptotics', '7.1': 'Jump localization', '7.2': 'Path intersection', '8.2': 'Uniqueness of the Airy sheet', '8.3': 'Existence of the Airy sheet', '8.4': 'Tightness of sheet approximations', '8.5': 'Airy difference identity', '9.2': 'Composition of Airy sheets', '10.1': 'Definition of the directed landscape', '10.3': 'Dyadic landscape', '10.8': 'All-time metric composition', '10.9': 'Existence and uniqueness of the landscape', '11.1': 'Brownian LPP convergence', '11.2': 'Grid time-increment bound'},
    dependencies: {
      '1.3': '8.2 8.3', '1.5': '11.1', '1.7': '12.1 12.3', '1.8': '11.1 13.5',
      '3.2': '3.1', '3.3': '3.2', '3.5': '3.4', '3.6': '3.5', '3.7': '3.1 3.5 3.6',
      '4.1': '4.2 4.3 4.4', '4.3': '4.2', '4.4': '3.2', '4.5': '3.5 4.1',
      '5.2': '4.1', '5.3': '4.1 5.1 5.2', '6.1': '6.2 6.3', '6.2': '2.1 5.3',
      '6.3': '2.5 6.4 6.5 6.6 6.7 6.8 6.9', '6.5': '6.4', '6.6': '6.5',
      '7.1': '6.1 2.5 4.1 3.2 3.6', '7.2': '7.1 2.1 2.2 4.5 3.6',
      '8.2': '8.1', '8.3': '8.2 8.4 8.5', '8.4': '2.5 2.6 2.8', '8.5': '8.1 8.4 7.1 7.2 2.1',
      '9.1': '8.3 3.8', '9.2': '8.3 9.3 3.2 3.6', '9.3': '9.4 2.5 2.7',
      '10.3': '10.1 8.3 9.2', '10.4': '10.3 9.5', '10.5': '10.4 2.8',
      '10.6': '10.5', '10.7': '10.6', '10.8': '10.3 10.4 10.5 10.7',
      '10.9': '10.1 10.3 10.8', '11.1': '8.3 9.3 10.9 11.2', '11.2': '2.5 2.6 2.7 2.8 9.3 3.2',
      '12.1': '9.5 12.2', '12.3': '12.2', '13.1': '13.2 13.3', '13.5': '11.1 13.1 13.4',
    },
  },
  'greens-cdrp': {
    title: 'The Green’s function of the parabolic Anderson model and the continuum directed polymer',
    authors: ['Tom Alberts', 'Christopher Janjigian', 'Firas Rassoul-Agha', 'Timo Seppäläinen'],
    columns: ['label', 'scope', 'links'],
    sections: ['Introduction', 'Setting and results', 'Green-field estimates', 'Polymer construction', 'Regularity and strict positivity'],
    topics: {
      '2.1': 'The regular normalized Green field', '2.2': 'Noise covariance', '2.3': 'Shear and stationarity',
      '2.5': 'Admissible initial conditions', '2.8': 'Joint solution continuity', '2.9': 'Continuity of the KPZ height',
      '2.10': 'Whole-field uniqueness', '2.11': 'Feller continuity', '2.12': 'Conservation of asymptotic slopes',
      '2.13': 'Point-to-point polymer laws', '2.14': 'Measure-to-measure polymer laws',
      '2.15': 'Polymer-law regularity', '2.16': 'Strict total positivity', '2.17': 'Stochastic monotonicity',
      '5.2': 'Karlin–McGregor and strict total positivity',
    },
    dependencies: {'2.9': '2.8', '2.10': '2.9 A.5', '2.11': '2.9', '2.16': '5.2', '2.17': '2.16'},
  },
  'kpz-ergodicity': {
    title: 'Ergodicity and synchronization of the Kardar–Parisi–Zhang equation',
    authors: ['Christopher Janjigian', 'Firas Rassoul-Agha', 'Timo Seppäläinen'],
    columns: ['label', 'topic', 'scope', 'links'],
    sections: ['Introduction', 'Solutions of SHE and KPZ', 'Main results', 'Open problems', 'Busemann construction', 'Shape theorems', 'Busemann limits', 'Ergodicity and symmetries', 'Semi-infinite polymers', 'Exceptional slopes', 'Ergodic solutions', 'Synchronization'],
    version: '12 May 2026 resubmission',
    dependencies: {'3.5': '3.1 3.2 3.4', '3.10': '3.8', '3.17': '3.16 3.5', '3.24': '3.23 3.5'},
  },
  'kpz-horizon': {
    title: 'Jointly invariant measures for the Kardar–Parisi–Zhang equation',
    authors: ['Sean Groathouse', 'Firas Rassoul-Agha', 'Timo Seppäläinen', 'Evan Sorensen'],
    columns: ['label', 'topic', 'scope', 'links'],
    sections: ['Main results', 'Queues and horizon laws', 'SHE and semi-discrete limits', 'Joint invariance'],
    dependencies: {
      '1.1': '2.1 2.10 4.2 3.3 4.3', '1.2': '2.1 2.10', '1.3': '2.13 3.2 4.3',
      '1.4': '1.3 3.2 4.3', '1.6': '1.5', '2.2': '2.1', '2.3': '2.1', '2.4': '2.2 2.3',
      '2.6': '2.1', '2.7': '2.1 2.6', '2.8': 'A.3 A.5', '2.9': '2.4 A.3 A.4 A.5',
      '2.10': '2.4 2.5 2.8', '2.13': '1.2 2.10 2.11 2.12', '3.3': '3.1 3.2',
      '3.6': '3.4 3.5', '3.7': '3.6', '3.9': '3.4 3.6 3.7 3.8 3.11', '3.10': '3.5 3.8 3.9',
      '4.1': '2.1 2.9 2.10', '4.2': '2.10 2.11 3.10 4.1', '4.3': '2.10 3.2 3.3 4.2',
      'A.3': '2.7', 'A.4': '2.2', 'A.5': 'A.1 A.4', 'B.4': 'B.1',
    },
  },
  'brownian-invariance': {
    title: 'Integration by parts and invariant measure for KPZ',
    authors: ['Yu Gu', 'Jeremy Quastel'],
    columns: ['label', 'scope'],
    sections: ['Background', 'Invariance and integration by parts', 'Forcing integration by parts', 'First-meeting estimates'],
    topics: {
      '2.1': 'White-noise invariance and pinned Brownian heights', '2.2': 'Integration by parts for KPZ', '2.3': 'Initial-noise integration by parts',
      '3.1': 'Integration by parts for mollified forcing', '3.2': 'Normalized first-meeting error',
      '4.1': 'Inverse moments', '4.2': 'Four-path second moment', '4.3': 'Gibbs path identity', '4.4': 'Heat-potential and drift estimates',
    },
    dependencies: {'2.1': '2.2 2.3', '2.2': '3.1 3.2', '3.2': '4.1 4.2 4.3 4.4'},
  },
  dynkin: {
    title: 'Sufficient statistics and extreme points',
    authors: ['E. B. Dynkin'],
    columns: ['label', 'scope'],
    sections: ['Motivating examples', 'Convex measurable spaces', 'H-sufficiency', 'Limits of kernels', 'Gibbs states', 'Shift laws', 'Symmetric laws', 'Stochastic fields', 'Markov laws', 'Entrance and exit laws', 'Excessive measures', 'Stationary laws'],
    dependencies: {
      'Theorem 3.2': ['Theorem 3.1'], 'Theorem 3.4': ['Lemma 3.1'],
      'Theorem 5.1': ['§§4.1–4.4 and Lemma 4.1', 'Theorem 3.4'],
      'Lemma 6.1 and its corollary': ['§§4.1–4.4 and Lemma 4.1', 'Theorem 3.4'],
      'Theorem 6.1 and the group remark': ['Lemma 6.1 and its corollary', 'Lemma 4.2 and its corollary'],
      'Theorem 9.1': ['Theorem 5.1'], 'Theorem 12.1 and §12.2': ['Theorem 9.1', 'Lemma 6.1 and its corollary'],
    },
  },
  'corwin-hammond-airy': {
    title: 'Brownian Gibbs property for Airy line ensembles',
    authors: ['Ivan Corwin', 'Alan Hammond'],
    columns: ['label', 'topic', 'scope', 'links'],
    sections: ['Introduction', 'Brownian Gibbs and Dyson bridge setup', 'Airy ensemble construction'],
    dependencies: {'3.7': '3.6', '3.8': '3.6 3.7', '3.1': '2.13 3.8'},
  },
  'corwin-hammond-kpz': {
    title: 'KPZ line ensemble',
    authors: ['Ivan Corwin', 'Alan Hammond'],
    columns: ['label', 'topic', 'scope', 'links'],
    sections: ['Introduction', 'KPZ line ensemble', 'Semi-discrete approximation'],
    dependencies: {'3.4': '3.2', '2.15': '3.4 3.7'},
  },
  'oconnell-toda': {
    title: 'Directed polymers and the quantum Toda lattice',
    authors: ['Neil O’Connell'],
    columns: ['label', 'topic', 'scope', 'links'],
    sections: ['Introduction', 'Whittaker functions', 'Diffusion and path transform', 'Partition function', 'Matsumoto–Yor theorem', 'Zero-temperature limit', 'Intertwining', 'Entrance law'],
    dependencies: {
      'Theorem 3.1(1)': ['§2', '§3, path transform', '§8'],
      '§8': ['§7'],
      'Corollary 4.1': ['Theorem 3.1(1)', 'Theorem 3.1(4)', '§4, first-coordinate identity'],
      'Corollary 4.2': ['Corollary 4.1'],
    },
  },
  'kpz-shocks': {
    title: 'Viscous shock fluctuations in KPZ',
    authors: ['Alexander Dunlap', 'Evan Sorensen'],
    columns: ['label', 'topic', 'scope'],
    sections: ['Main results', 'Evolution and shock geometry', 'Flat height fluctuations', 'V-shaped solutions', 'Shock-location fluctuations'],
    topics: {'1.1': 'Exclusion of V-shaped invariant laws', '1.2': 'Classification of extremal invariant laws', '1.3': 'Stationary height fluctuations', '1.4': 'Flat height fluctuations', '1.6': 'Tightness and occupation measures', '1.7': 'Pullback subsequences', '1.8': 'Stationarity viewed from the shock', '1.9': 'Shock-location fluctuations'},
    dependencies: {'1.1': '4.3', '1.2': '1.1', '1.4': '3.2 3.3 3.5', '1.6': '1.2 2.1 2.11 4.2', '1.7': '2.11 4.1', '1.8': '2.13 2.14 2.15 2.16', '1.9': '1.3 1.4 5.1 5.5', '3.2': '3.1', '3.5': '3.4', '4.3': '2.1 2.11 1.3', '5.4': '5.2 5.3 A.1', '5.5': '5.4'},
  },
};

const linksIn = text => [...text.matchAll(/\[([^\]]+)\]\((https:\/\/github\.com\/cjanjigi\/KPZ\/(?:blob|tree)\/[^)]+)\)/g)]
  .map(([, label, url]) => ({ label: label.replaceAll('`', ''), url }));
const plain = text => text.replaceAll(/\[([^\]]+)\]\([^)]+\)/g, '').replaceAll('<br>', ' ')
  .replaceAll('&#124;', '|').replaceAll(/`|\*\*/g, '').replace(/\s+([.,])/g, '$1').trim();

function statusFor(slug, label, number, scope, links) {
  const open = /unfinished|draft proof obligation|remains incomplete/i;
  const absent = /not in this snapshot|out(side| of) (the )?(selected |finished )?(scope|campaign)|deferred/i;
  if (slug === 'kpz-shocks') return ['2.4', '2.8'].includes(number) ? 'supporting' : 'not_in_release';
  if ((slug === 'directed-landscape' && number === '3.2') || (slug === 'greens-cdrp' && number === '2.16')) return 'certified';
  if (slug === 'dynkin' && ['Theorem 3.1', 'Theorem 3.2', 'Lemma 3.1'].includes(label)) return 'certified';
  if (slug === 'brownian-invariance' && number === '2.1') return 'restricted';
  if (/^Restricted|^Partial/i.test(scope)) return 'restricted';
  if (open.test(scope)) return 'unfinished';
  if (absent.test(scope) && !links.length) return 'not_in_release';
  if (links.length && !/^Not assessed/i.test(scope)) return 'supporting';
  return 'not_assessed';
}


const statusLabels = {
  certified: 'Certified',
  restricted: 'Restricted',
  supporting: 'Supporting Lean',
  unfinished: 'Unfinished',
  not_assessed: 'Not assessed',
  not_in_release: 'Not in this snapshot',
};
const tableText = value => value.replaceAll('|', '&#124;').replaceAll('\n', ' ');
const diagramText = value => value.replaceAll('"', '&quot;');

function staticMap(data, guide, coverage) {
  const { slug, title, clusters, edges, results } = data;
  const groupIndex = new Map(clusters.flatMap((group, index) => group.members.map(id => [id, index])));
  const resultIndex = new Map(results.map(result => [result.id, result]));
  const sectionArrows = new Set(edges.map(({ from, to }) => {
    const source = groupIndex.get(from);
    const target = groupIndex.get(to);
    return source === target ? null : `S${source} --> S${target}`;
  }).filter(Boolean));
  const resultLink = id => `[${resultIndex.get(id).label}](#result-${id})`;
  const lines = [
    `# Dependence map for ${title}`, '',
    `[Formalization guide](../../${guide}) · [Coverage table](../../${coverage}) · [Interactive map](https://cjanjigi.github.io/KPZ/docs/?paper=${slug})`, '',
    'An arrow means that a result in the first section is used in the second. The result lists give the selected source dependencies behind the diagram.', '',
    '```mermaid', 'flowchart LR',
    ...clusters.map((group, index) => `    S${index}["${diagramText(group.title)}"]`),
    ...[...sectionArrows].map(arrow => `    ${arrow}`),
    '```', '',
  ];
  for (const group of clusters) {
    lines.push('## ' + group.title, '',
      '| Result | Lean coverage | Uses |',
      '| --- | --- | --- |');
    for (const id of group.members) {
      const result = resultIndex.get(id);
      const { label, title, coverage } = result;
      const parents = edges.filter(edge => edge.to === id).map(edge => resultLink(edge.from));
      const links = coverage.links.map(({ label, url }) => `[${tableText(label)}](${url})`);
      const resultCell = title ? `${label} · ${title}` : label;
      const statusCell = [statusLabels[coverage.status], ...links].join('<br>');
      lines.push(`| <a name="result-${id}"></a>${tableText(resultCell)} | ${statusCell} | ${parents.join(', ') || '—'} |`);
    }
    lines.push('');
  }
  return lines.join('\n');
}

async function writeMap(relativePath, content) {
  const output = new URL(relativePath, docs);
  if (process.argv.includes('--check')) {
    if (await readFile(output, 'utf8') !== content) throw new Error(`Regenerate ${relativePath}`);
  } else await writeFile(output, content);
}

for (const [slug, config] of Object.entries(papers)) {
  const coverage = `coverage/${slug}.md`;
  const guide = slug === 'directed-landscape' ? `${slug}.md` : `guides/${slug}.md`;
  const source = await readFile(new URL(coverage, docs), 'utf8');
  const clusters = new Map();
  const results = [];
  const aliases = new Map();
  const seenIds = new Set();
  for (const row of source.split('\n').filter(line => /^\| .+ \|$/.test(line) && !/^\| (?:Source|Paper|---)/.test(line))) {
    const cells = row.slice(2, -2).split(' | ');
    if (cells.length !== config.columns.length) throw new Error(`${slug}: wrong table width in ${row}`);
    const { label, topic = '', scope, links = '' } = Object.fromEntries(config.columns.map((key, index) => [key, cells[index]]));
    const number = label.match(/(?:[A-Z]|\d+)\.\d+/)?.[0] || '';
    const group = /^Problem /.test(label) ? '4' : number.split('.')[0] || (slug === 'oconnell-toda' && label.match(/^§(\d+)/)?.[1]) || 'other';
    const id = label.toLowerCase().replaceAll(/[^a-z0-9.]+/g, '-').replace(/^-+|-+$/g, '');
    if (!id || seenIds.has(id)) throw new Error(`${slug}: duplicate label ${label}`);
    seenIds.add(id);
    aliases.set(label, id);
    if (number && !aliases.has(number)) aliases.set(number, id);
    const leanLinks = linksIn(`${scope} ${links}`);
    const description = plain(topic);
    const title = config.topics?.[number] || (description !== '—' && description.length <= 78 && !/[$]/.test(description) ? description : '');
    const result = {
      id, label, title,
      ...(description && description !== '—' && description !== title ? { summary: description } : {}),
      coverage: { status: statusFor(slug, label, number, scope, leanLinks), scope: plain(scope), links: leanLinks },
    };
    if (!clusters.has(group)) {
      const title = /^\d+$/.test(group) ? config.sections[Number(group) - 1] : null;
      clusters.set(group, { id: `section-${group}`, title: title || (/^[A-Z]$/.test(group) ? `Appendix ${group}` : 'Further results'), members: [] });
    }
    clusters.get(group).members.push(id);
    results.push(result);
  }
  if (!results.length) throw new Error(`${slug}: no results found`);
  const edges = [];
  for (const [target, parents] of Object.entries(config.dependencies)) {
    for (const input of Array.isArray(parents) ? parents : parents.split(' ')) {
      const from = aliases.get(input), to = aliases.get(target);
      if (!from || !to || from === to) throw new Error(`${slug}: invalid dependency ${input} → ${target}`);
      edges.push({ from, to, evidence: `${target}, proof` });
    }
  }
  const data = {
    slug, title: config.title, authors: config.authors,
    notes: [`Lean snapshot ${snapshot.slice(0, 7)}. The graph shows selected proof dependencies. The linked coverage table records the scope of each result.`, ...(config.version ? [`Numbering follows the ${config.version}.`] : [])],
    guide: `${repo}/blob/main/docs/${guide}`, coverage: `${repo}/blob/main/docs/${coverage}`,
    clusters: [...clusters.values()], results, edges,
  };
  const output = `graphs/paper-results/${slug}`;
  await writeMap(`${output}.json`, JSON.stringify(data, null, 2) + '\n');
  await writeMap(`${output}.md`, staticMap(data, guide, coverage));
  console.log(`${slug}: ${results.length} results, ${edges.length} dependencies`);
}
