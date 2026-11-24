// The available base logics. Each descriptor names its base theory files
// (<base>.mm0 / <base>.mmb at the top of nqthm-repl) and tells the prover
// about its constants, types, surface syntax and measures.

import { nqthm } from './nqthm.js';
import { acl2 } from './acl2.js';

export const LOGICS = { nqthm, acl2 };
export const DEFAULT_LOGIC = 'acl2';
export function getLogic(name) {
  const L = LOGICS[(name ?? DEFAULT_LOGIC).toLowerCase()];
  if (!L) throw new Error(`unknown logic ${name} (available: ${Object.keys(LOGICS).join(', ')})`);
  return L;
}
