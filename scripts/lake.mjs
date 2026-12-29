/* The Lean libraries of the repository, as declared in lakefile.lean or lakefile.toml. */

import { existsSync, readFileSync } from 'node:fs';

/** Names of the libraries in the folder `root`, given as a file URL. */
export function projectLibraries(root) {
  const lean = new URL('lakefile.lean', root), toml = new URL('lakefile.toml', root);
  const names = existsSync(lean)
    ? [...readFileSync(lean, 'utf8').matchAll(/^\s*(?:@\[[^\]]*\]\s*)?lean_lib\s+(?:«([^»]+)»|([\w.]+))/gm)].map(match => match[1] ?? match[2])
    : existsSync(toml)
      ? readFileSync(toml, 'utf8').split(/^\s*\[\[/m).filter(table => table.startsWith('lean_lib]]')).map(table => table.match(/^\s*name\s*=\s*"([^"]+)"/m)?.[1]).filter(Boolean)
      : [];
  if (!names.length) throw new Error('lakefile.lean or lakefile.toml declares no library.');
  return names.sort();
}
