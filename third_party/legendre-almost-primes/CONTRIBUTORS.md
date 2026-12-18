# Contributors and how the work was organised

| Contributor | Role |
|---|---|
| [Codex](https://github.com/codex) (OpenAI, GPT-6.2 Astra and Sol) | Carried out most of the derivations, wrote most certificate scripts and Lean proofs, and performed most of the adversarial reviews. |
| [Claude](https://github.com/claude) (Anthropic, Claude Code) | Planned and integrated the work, wrote task briefs, re-ran computations, commissioned reviews, merged Lean modules and drafted the manuscript and documentation. Claude sessions also contributed research and Lean proofs. |
| [bernkastel299792458](https://github.com/bernkastel299792458) | Chose the problem and the almost-prime route, set the goal of covering every positive integer, defined the formalization's acceptance criteria and made the strategy and publication decisions. |

The project lists contributors in this order in both READMEs. For Git commits, record the author of the change and credit the people or agents who co-authored that work with `Co-authored-by` trailers. The repository uses `267193182+codex@users.noreply.github.com` for Codex, `noreply@anthropic.com` for Claude, and `202755654+bernkastel299792458@users.noreply.github.com` for bernkastel299792458.

## Working method

- Every unit of work is a task with a brief (`BRIEF.md`) and a report (`REPORT.md`) in a fixed four-part format:
  conclusion, basis, evidence level, unfinished work and risks. The reports are in `docs/task_reports/` and `reviews/`.
- Evidence levels are kept apart: exploratory floating-point computation, rigorous (ball-arithmetic) certificate,
  written proof, formal (Lean) proof. Failed attempts and withdrawn claims are kept.
- Each construction that lowered the sieve threshold was followed by an independent adversarial review task
  (V1–V10) whose brief was to find errors, not to confirm.
- Lean modules were accepted only after a rebuild in the main project, a scan for `sorry` / `axiom` /
  `native_decide`, and `#print axioms` showing only `propext`, `Classical.choice`, `Quot.sound`.

## What has not happened

The argument has not undergone formal peer review. Listing AI systems here records contribution; it is not a claim
that they can take responsibility for correctness.
