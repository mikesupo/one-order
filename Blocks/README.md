# Record blocks and the forced ending

Michael S. Moniz · S.A.I.L. · Supplements A and B · v1.0

The supplements are independent of the general bounds on pages 1–7.

## A · Record blocks

In the reverse scan let b(i) be the largest index encountered through i. Each b(i) is at least i, belongs to the job set and is a fixed point of b. Equal values of b form a block. The forward lexicographic key is (n − b(i), i). Reading backwards visits blocks by increasing maximum and their jobs by decreasing index.

The Lean predicate robust compares weighted prefix costs with every injective natural job ranking and every pair of monotone maps c and f with f(c(0)) nonnegative. Theorem steps_needed isolates a single step with an explicit comparator and a common step cost. Theorem steps_suffice uses the existing finite layer theorem. Theorem block_criterion checks the equivalence for any prescribed block assignment. Theorem normalize_order starts with any ranking meeting the bound and proves its normalized order does too. The key is injective by block_unique. Zero weights and ties are allowed. Work is fixed at 2^i.

The result reduces the search to set partitions. It gives no polynomial bound and leaves the compression question on p. 6 separate. The supplementary module is SAIL/RecordBlocks.lean. The replay script builds in a temporary directory and checks every report. Failed edits are sensitivity checks on these proofs.

## B · A common suffix

The file check_blocks.py recomputes the 1,000 prices without reading exact_1000.py or any CSV. At the exact target it finds all possible next bids by a backwards recurrence. The file unique_bids.csv gives all 28 visited states. The code checks the set of all admissible optimal bidding paths against enumeration on small inputs.

A second calculation compares two schedules at every reverse step and all 1,000 fixed levels. Reverse step 13 and threshold index 528 are the only tight ones. These are integer calculations outside Lean.

Run python3 -I check_blocks.py in this directory. Add --write to regenerate both CSVs. Forward positions and reverse steps start at one. Indices start at zero. Read long integers as text in spreadsheets.

## Finite controls

Every permutation is checked on each strictly increasing list from 1 to 10 of lengths 1–6 and each nondecreasing list from 1 to 7 of lengths 1–5. These families overlap. The script enumerates subsets and compares the original ratio, the ratio after sorting and the original maximum at just the leaders. The last two always agree. See ../checks/blocks.log for the separate counts.

## B · The job at position 987

Run python3 -I audit_987.py in this directory. Add --write to regenerate position_987.csv. This checker takes no CSV inputs. A forward calculation keeps the cheapest path for each threshold, separately for paths still following the given bids and for those that have already departed. At the exact ratio only the first group reaches the terminal state.

For a reverse prefix of work A and bill W after its next step, let m(A) be the minimum weight of a set of work strictly greater than A. The integer slack of the step is floor(R* m(A)) − W, using the work before the step and the bill after it. The checker evaluates m exactly with a tree of binary words. To beat a word, either beat its high half and leave the low half empty, or match the high half and beat the low half. The root takes the cheaper of these choices. Direct enumeration checks the query on 5,334 small inputs.

The first 13 records already cost the full allowance at level 528. At reverse step 14 an unused job above 563 must be the next record 598. For an unused job below 563, the scan must pay for that job as well as the first 15 records to reach level 599. All smaller indices combined have work below 2^599 and 633 is the first record at or above 599. The allowance is

    floor(R* × 1,417,434,131,723,649) − 5,523,307,831,179,771
    = 2,594,374,907,879.

The prices at 280 and 281 are 2,558,869,243,390 and 2,610,046,628,258. This leaves 276 unused nonrecords plus job 598.

For sufficiency, read the first_job_index column of two_orders.csv from bottom to top. In that order the minimum integer slack among steps 14 through 1000 is the same allowance at step 15. Insert an eligible nonrecord at step 14 and delete its old occurrence. Its price is below that of 598, so the insertion passes. Until the old occurrence, each displaced step has more preceding work and an added bill at most the minimum slack. Its competing minimum cannot decrease. Beyond the old occurrence, prefix sets are unchanged.

The checker also constructs all 277 witnesses explicitly. Each passes every step test and every fixed level. The 723 exclusions consist of 13 jobs already used, 435 that would change the next record and 275 that cost too much at level 599. This counts different choices of a job at one position. The total number of optimal orders remains undetermined.
