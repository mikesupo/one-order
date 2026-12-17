# How the compressed search implements the proof

## What a stored path certifies

Rows have strictly increasing prices and strictly increasing work. Index zero has price zero. Record idx(x) is the last record of price at most x. The stored path for index i is nested and certifies every record through its terminal work, even if this goes past i. Each append takes a union. It is admitted only when the whole new cost meets the threshold at the first record with work above the old terminal work. Hence any record newly covered receives a valid witness. If the block adds no job the old path already suffices.

All writes from source i go to later indices. Each proposal is made to all later indices through its terminal work. Keeping the cheapest proposed terminal cost, breaking ties by the first occurrence, suffices because the obstruction proof can start from any retained path with that cost. No claim of global minimum cost over reachable paths is required. A local path through an intermediate price must survive through the entire trial. Substituting the chain stored separately at the intermediate index could change the overlap.

## Tracing pages 3–5 through finite_jobs.routes

Suppose the extended scan fails. Write H(x) for the cost stored at idx(x), or 10x for a missing state. H vanishes before the first positive price. If all work is reached at zero the scan succeeds immediately. A failed scan has a missing last state and H(x)/x equals 10 for large x.

1. Direct step. If H(x)+y ≤ R x for 0 < x ≤ y, idx(x) is reached. If idx(x) = idx(y), nothing is needed. Otherwise the direct union with the row at idx(y) passes the append test because the first uncovered price exceeds x. Its offer reaches idx(y) at cost at most H(x)+y.
2. Earlier step. From idx(u), the row at idx(z) is affordable since H(u)+z ≤ R u. If these records coincide, use the stored path as P. Otherwise preserve its union with Z as P locally. The single-row scan also offers that union. If idx(y) = idx(z), this already contradicts the obstacle. If idx(y) = idx(u), the source itself suffices.
3. At y try the union with Y. If the new portion costs at most y−20t it is within the R z budget. Otherwise the proof tries a split of T = Y minus P. A singleton suffices in the middle-weight case. In the light case the light jobs are the initial segment in increasing weight order. Its first prefix of weight at least 20t costs less than 40t. In the two-large-job case the split omits a single job.
4. For a successful split, the first block reaches at least the work at x within budget R z. The second block then has cost at most R x in total. The implementation offers the chain after both blocks even when the first already covers Y. The second is affordable also in this case.
5. The exchange tries A plus one job from the same P, independently of Y. Here A is the row at idx(x). If idx(x) = idx(z) then P already covers A, so the strict work inequality needed for exchange cannot occur. Otherwise the loop over all later rows and every single job includes this trial.
6. Every route used in the argument has cost at most w(P)+y and reaches idx(y). The price comparison is strict against r y. Thus the same job-count contradiction applies. The proof grid never needs to be enumerated by the program.

## Limits of the tests

The stress example [(10,6),(14,17),(11,15),(3,10),(6,17)] uses a deliberately reduced ratio of 3/2 to distinguish the direct and extended scans. It makes no claim that the extended search is necessary at the theorem’s ratio, nor that 3/2 works universally.

For [(1,20000000000),(2,20000000001),(8,20000000002)] a work target of 9 has exact best price 40000000002 and rounded record price 40000000003. This exercises a genuine loss. The integer list generator is tested at selected counts only. Page 7 proves the asymptotic statement separately.

The all-predecessor check for 1,000 jobs is exact. The 34 timing simulations evaluate the two permutations directly. They are supplementary diagnostics. Quantities are fixed across permutations and only the position of the long gap depends on the permutation.
