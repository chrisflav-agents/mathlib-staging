# Status of major conjectures in geometric group theory (as of 2027-01-01)

Work in progress. The status table, the references and the ranked attack plans are filled in
section by section.

## 0. Summary of the check

The owner asked for work on the big open conjectures of geometric group theory, after checking
that they are still open. Most of them are no longer open as stated. Between 23 and 26 September
2026 OpenAI released preprints in `github.com/openai/math` that claim to settle Cannon's
conjecture, the amenability of Thompson's group `F`, the Artin `K(π,1)` conjecture, Kaplansky's
zero-divisor conjecture (over `𝔽₂`) and the idempotent conjecture in characteristic zero, among
others. Each claim comes with a Lean formalization of the top-line statement, checked against a
Comparator challenge file that fixes the statement and allows only `propext`, `Quot.sound` and
`Classical.choice`. None of these preprints is on arXiv or refereed.
