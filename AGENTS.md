# Repository working instructions

## Standing authorization

On 9 December 2026, repository owner David Arruga explicitly authorized current
and future routine work within the agreed project scope without repeated
approval requests.

Within that scope, proceed autonomously with investigation, documentation,
repository organization, verification tooling, relevant checks, commits, pushes,
pull requests and integration into `main`. Review the concrete diff and complete
the relevant checks before integrating. A separate owner confirmation for each
commit, push or merge is not required.

This standing authorization supersedes the earlier project instruction requiring
specific approval before every modification of `main`. It applies when work is
resumed in another conversation. Recover the latest recorded state and continue
the authorized task; the authorization does not itself create a new task.

Preserve repository history and the current private visibility. Publication,
licensing decisions, destructive actions and changes to the agreed mathematical
scope remain subject to an explicit owner instruction extending that scope.

## Scientific scope and evidence

- Distinguish written mathematics, Lean verification, helper tests and independent
  executable implementations. State what was actually checked.
- Use source files, exact revisions and recorded results as technical evidence.
  Earlier conversations explain goals but do not replace that evidence.
- Never weaken claims, add unjustified hypotheses, introduce `sorry` or add
  project axioms to make an unfinished obligation appear resolved.
- For presentation-only work, preserve Lean files, theorem statements, hypotheses,
  proofs and dependency pins. Do not start a full Lean build for Markdown-only
  changes; run the applicable documentation checks.
- Describe this repository's own constructions and formal guarantees. Acknowledge
  imported mathematical dependencies where needed for attribution and
  reproduction; avoid making the exposition a comparison of related projects.
- Preserve historical records as records of their own revisions. Current reading
  guides must distinguish them from the current mathematical contract.

## Continuity

At the end of a block, record the affected revisions, changes, checks actually
executed, limitations, outstanding work and next step in the associated pull
request or an appropriate versioned record. Distinguish remote saved work from
temporary local files. When resuming, use this checkpoint rather than repeating
completed audits or verification runs.
