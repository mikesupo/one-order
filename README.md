# How fast does universal sequencing approach four?

**Michael S. Moniz** · Solo Artificial Intelligence Laboratory (S.A.I.L.) · Preprint v1.0 · December 2026  
[Zenodo · 10.5281/zenodo.25315740](https://doi.org/10.5281/zenodo.25315740) · [ORCID](https://orcid.org/0009-0002-7869-5183) · [Read the paper](paper/SAIL_One_Order_v1_0.pdf) · [Scan details](CHECKS.md) · [Record blocks and the worked instance](Blocks/README.md)

A planner must commit to one order of jobs before learning how much work the machine will complete over time, or how late completion will be priced. The guarantee tends to four as the number of jobs grows. How fast does that happen?

The gap has order **n^(−2/3)**. Pages 1–7 give the bounds and construction. Pages 8–11 compare sequencing with online bidding. Page 12 gives sources and formal scope. Pages 13–14 treat sorted blocks and the exact structure of one example.

In that example, every optimal order ends with the same 13 jobs. Exactly 277 jobs can immediately precede them. See [the classification by job](Blocks/position_987.csv). Positions begin at one. Job identifiers begin at zero.

## Main claims and dependencies

Write α_n for the worst optimal deterministic ratio of an order fixed from n jobs alone, against all capacity profiles and common nonnegative nondecreasing cost functions under the paper’s prefix convention. For n ≥ 1, k = max(8, ceil(n^(1/3))) and δ = 1/(144k²), the claims are

- α_n ≤ 4 − δ, using an exact family of subsets.
- One deterministic order attains at most 4 − δ/2 in polynomial time on binary rational inputs. The exponent and constants in the running time are large.
- α_n ≥ 4 − 12(π ln(2)/(2n))^(2/3), by a scheduling transfer of a finite bidding result. Both inequalities give the same exponent for the gap from four. They do not determine a sharp constant or the individual values of α_n.
- The same asymptotic bounds apply for announced delivery quantities and unknown dates with linear cost and no fixed cap on delivery count. A 1,000-job example uses 1,001 announced quantities and one long inter-delivery gap.

## What the converse adds

For work 2^i and sorted positive weights v_i, a bidding subsequence with ratio R lifts to an order at that ratio when the payment through each nonfinal selected i covers R times the next price increment. The order in reverse takes the selected indices increasingly and the rest decreasingly. Consecutive price ratios at most 5/4 suffice at the optimal bidding ratio by pp. 5, 7 and 8. The three-job example on p. 11 shows the need for a qualification.

For the instance on p. 9 the two optimal ratios equal 9538995750196/2446821831881. In the fixed-quantity variant this is the best supremum over dates. No statement of equality with the worst ratio over all 1,000-job inputs is intended.

## Run the checks

Start at the extracted root with Python 3.10 or newer. The Python tests need only the standard library. Keep assertions enabled.

    python3 -B verify_files.py
    python3 -B tests.py
    python3 -B deliveries.py
    python3 -I exact_1000.py
    python3 -I Blocks/check_blocks.py
    python3 -I Blocks/audit_987.py

The first command checks the SHA-256 manifest. The other commands reproduce the logs in checks/. The last three accept --write to regenerate all five CSV tables. Do not open the long integers as floating-point numbers.

For the Lean proofs, use Lean 4.19.0 with Mathlib v4.19.0. With elan, Git and network access, run the following commands at the same root.

    lake update
    lake exe cache get
    lake build
    lake env python3 -I review_lean.py
    lake env python3 -I SmallCases/review_small.py

If the matching Lean executable is already on PATH and the matching built dependencies are on LEAN_PATH, the last two Python commands can run directly without the lake env prefix. The release checks used this local setup. The separate SmallCases script checks the fixed-size predicates on page 11. It is independent of the main Lake target.

The main proof checker rebuilds 20 modules in a temporary directory, checks 109 axiom reports and rejects ten deliberately altered proof scripts. It includes the 17 reports in RecordBlocks. The separate small-case script checks 16 reports and three alterations. The allowed axioms are propext, Classical.choice and Quot.sound. An altered script failing shows that the proof is sensitive to the change. It cannot by itself establish that the changed proposition is false.

## What the formalization proves

The namespace for the finite-job result is SAIL.J3. Symbols w and a denote the weight and work functions on natural job identifiers. In the code e is the paper’s δ and mass is the sum over a finite set.

- Split.lean implements the job lemma, including the light subset, singleton and exchange alternatives. Cuts abstracts the subsets allowed for splitting.
- Grid.lean and Count.lean prove the stride window, first crossing, separation and injective counting argument.
- History.lean states Routes and proves nearby, failure_impossible and round_margin. The last checks the scalar rounding inequality.
- Reach.lean defines Ready, histories and H for all subsets of jobs. exact_routes discharges the transition requirements for these histories using unrestricted splits.
- Bound.lean proves full_chain and finite_jobs. The latter produces an injective key before the two common monotone real functions c and f and the competing natural ranking are quantified. It only requires f(c(0)) ≥ 0. The finite job set has at most k³ elements for k ≥ 8. Proofs use classical choice.
- Transfer.lean proves lower_transfer assuming the supplied list defeats every increasing bidding subsequence containing the last entry. It gives a losing cut and an explicit competing order for each ranking. It does not construct the geometric hard list or prove the quantitative bidding theorem in Lean.

- Converse.lean defines Equipped and bidKey. The key is injective on range n. local_steps implies the cumulative condition from a stronger individual bound. higher_bit uses binary work. paid_budget and converse_step give the step estimate. converse_cut and bid_schedule carry it to all cuts and all common monotone maps. Each list hypothesis in the instance still needs its own numerical check.

The complete compressed scan, its relationship to the Python program, binary complexity, hard-list calculation, physical interpretation and literature claims remain outside the formal proof. See the paper for credit to Epstein et al., Meng and the recent Evidence Press manuscript. We have only the abstract of the 2015 Megow chapter.

- RecordBlocks.lean formalizes the leader criterion and sorting theorem on page 13. The 1,000-job calculations and the exhaustive position count on page 14 are exact integer computations outside Lean.

## Reference code

Use finite_jobs.schedule(jobs) on a list of nonnegative (work, weight) pairs of integers or fractions.Fraction. finite_jobs.solve(jobs) returns the permutation, path of nested bit masks, exact rational bound and scan name. Input index zero is the low bit. No capacity or cost function is an input.

The helper jobs_only.py supplies integral, mass and menu. Its legacy schedule function runs the older construction. Use finite_jobs.py for the guarantee in this paper. In prepare the variable den is 1/δ and the actual table precision is 8 times den. The direct scan may terminate early with a valid certificate. Otherwise solve restarts the full search. Use force_extended=True to exercise the latter. CHECKS.md details why only one chain per state is stored.

hard.py generates the lists and checks candidate bid ratios by two recurrences. The helper prices(k) uses the cube root k of the example size independently of the upper-bound floor of eight. hard.jobs(k) materializes demands as powers of two. Use this only for small k. The large tests operate on the list alone. deliveries.example(order) accepts a permutation of range(1000) and returns fixed quantities, dates, the offending zero-based job index, and two exact completion costs.

The separate script deliveries.py tests 387/100. The self-contained exact_1000.py tests the stronger claim in §§9–10. With --write it regenerates bids.csv and schedule.csv. Read the long integer fields as text or exact integers. Job and threshold indices start at zero. Reverse steps and the printed blocked positions start at one. Read schedule.csv from bottom to top for the forward job order.

## Paper, credit and licensing

The Typst source and diagram are in paper/. The PDF was typeset with Typst 0.15.1, Inter, Libertinus Serif and DejaVu Sans Mono. A local command is `typst compile paper/note.typ paper/SAIL_One_Order_v1_0.pdf`.

This preprint has not undergone human peer review. AI assisted with proofs, coding, literature checks and writing. Claude suggested the two-job argument and checked the main results and supplements before the additional calculation for position 987. The bibliography credits the earlier sequencing, bidding and ski rental results. No claim of historical priority is made.

© 2026 Michael S. Moniz. The paper, its source, diagram, documentation, tables and logs use [CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/). Lean and Python code and build configuration use [Apache 2.0](LICENSE).
