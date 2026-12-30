Replace this paragraph with a summary of the change: what it does and why. The description becomes the body of the one commit that the change adds to `main`. Write it for a reader who did not see the work.

Keep the four headings below, with the same text and in the same sequence. Replace the text under each heading with the items of this change. If a heading has no item for this change, write None and the reason. Write each paragraph and each list item on one line. Then remove this paragraph.

# Intent accounting

Give these items for the change:

- **Intent properties.** ONLY top-level properties stated in `INTENT.md` that the change depends on or affects; trace any lower-level `SPEC.md`, `STANDARD.md`, or `CONTRIBUTING.md` invariant back to the `INTENT.md` property it realizes, and update `INTENT.md` first if the change adds or alters a top-level guarantee.
- **Formal claims.** The theorems, types, constructions and checks in the code that give each property. Give the name or the path of each.
- **Trusted base.** Each assumption that the change uses without a proof, with the source that states it.
- **Where a proof can make it smaller.** Each property that still depends on such an assumption, and the proof that can remove that assumption.
- **Specifications.** For each specification that the change adds or changes, say in plain words what it requires, permits and does not permit. Give examples, and say which cases it does not include.

Write each claim no stronger than its evidence.

# Decisions

- Give each decision of the change and its reason in one sentence, so that a reader can change it later.
- If the change does less or more than its issue or its intent, state the difference, the decision and its reason.

# Accepted risk

- Give each risk that the change accepts without a proof, a type or a check.
- For each risk, say what can go wrong, where, and why the cost is small or easy to correct.
- Give each review finding that does not stop the merge, and its reason.
- Give each check that did not run or did not complete, and the cause.

# Root cause

This section is only for a change that repairs a defect. For any other change, write None and say that it repairs no defect.

- **Failed intent property.** The `INTENT.md` property that failed.
- **Contract.** The executable contract that prevents each failure of this class: a proof, a type, a construction or a check.
- **Assumption.** The step where the work used an assumption in place of that contract.
- **Class.** The class of the defect, the search that found its sites, and each site. For each site, say whether the change repairs it, an issue records it, or it is an accepted risk.
- **Cause.** Why the class was possible, and why no check found it. Go from the intent through the specification, the design, the code and the checks to the instructions and tools of the author. Stop at a part that a change can correct. Do not give a person's mistake as the cause.
- **Correction.** The change to that part, in this pull request or in the issue that records it.
