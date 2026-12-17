S.A.I.L. | Michael S. Moniz | One Order | Section 11
Exact values with two and three jobs

Claude suggested the two-job argument. AI assisted with checking the
three-job construction, the enumeration and the formal proofs.

Statement

Let W(n) denote the supremum over n-job instances of the best ratio of
a fixed deterministic order over every capacity cut. This is alpha_n in the paper.
Let OB_n be the analogous supremum for increasing subsequence bids on n
strictly increasing positive prices. In the real-valued model,

                 W(2) = OB_2 = (1 + sqrt(5))/2,
                 W(3) = OB_3 = 2.

On work (1,2,4) with weights (2,3,6) the optimal scheduling ratio is 9/5.
The optimal bidding ratio on that same price list is 3/2. Agreement of the
two worst-case values is compatible with a strict gap on a particular list.

Proof

Read an order backwards. At positive residual requirement r, the waiting
weight is the weight of the shortest reverse prefix reaching r. A step
from P to P plus j suffices for factor c if

         w(P plus j) <= c w(E) whenever a(E) > a(P).

Indeed if that step first reaches r, every feasible E has a(E) >= r > a(P).
The strict comparison matters when two jobs have equal work. A zero-work
step never first reaches a positive r. The empty prefix covers residual
zero. All comparisons are inequalities, including at zero optimum.

Two jobs. Write x <= y for the weights of X,Y and let g = (1+sqrt(5))/2.
If X has at least as much work as Y, use X,Y in reverse. Beating X then
requires both jobs. Otherwise, when y <= g x use Y,X. If y > g x use X,Y.
In the last case the second step competes against sets containing Y and
x+y <= g y follows from (g-1)g=1. This also handles x=0. For work (1,2)
and weights (1,g), the reverse order Y,X pays g at residual 1, while X,Y
pays 1+g at residual 2 against g. These bounds coincide. For rational
inputs the two-order minimum approaches g as y/x approaches g through
positive rationals. The Lean result is for nonnegative real jobs.

Three jobs. Name jobs X,Y,Z in order of nondecreasing weights x,y,z.
Use the following reverse orders. Break any permitted tie arbitrarily.

1. If x+y <= z take X,Y,Z. A set beating the chosen work must contain an
   unchosen job. At the successive steps this costs at least x, y and z.
   The bills are at most twice those respective prices.

2. If x+y > z and y <= 2x, take the larger-work of X,Y, then Z, then the
   other job. The first weight is at most y <= 2x and every nonempty
   subset costs at least x. To beat the first job a set must contain Z
   or both X,Y. The latter cost x+y > z. The second bill is at most 2z.
   At the last step no singleton beats the chosen work, since the unused
   job has at most the first job's work.

3. If x+y > z and y > 2x take X, then the larger-work of Y,Z, then the
   remaining job. To beat X a subset must include Y or Z. The second
   bill is at most x+z < 2x+y < 2y. No singleton beats the chosen work
   at the last step since the unused job has at most the second job's work.

In cases 2 and 3 at the last step every improving set therefore has at
least two jobs. It costs at least x+y and the total is below 2(x+y).

For the lower bound use work (1,2,4), weights (1,2,3). Starting with the
second or third job costs at least twice the optimum at residual 1.
Starting with the first and then the third costs 4 against 2 at residual
2. Starting with the first then the second costs 6 against 3 at residual 4.

Bidding. For two prices x<y, bid y alone if y <= g x. Otherwise bid x,y.
The tight list is (1,g). For three prices x<y<z, bid y,z if y <= 2x.
Otherwise bid x,y,z if x+y <= z, or x,z if x+y > z. These strategies
give factor two. At (1,2,3) every bid subsequence ending at 3 pays at
least twice some threshold. This proves both worst-case values directly.

Why the same list can behave differently

At prices (2,3,6), bids (3,6) give 3/2. Enumerating the four subsequences
shows this is optimal. For jobs A,B,C with work 1,2,4, the cheapest
weights at residuals 1 through 7 are 2,3,5,6,8,9,11. The six reverse orders
ABC, ACB, BAC, BCA, CAB, CBA have respective worst ratios
11/6, 8/3, 11/6, 9/5, 3, 3. The best is BCA, i.e. actual order A,C,B.
At residual 3 it leaves B and C waiting at weight 9. A comparator leaves A
and B waiting at weight 5. The residual 3 is absent from the bidding cuts
1,2,4. This example does not determine W(4) or any larger worst-case value.

Formal scope

SmallCases.lean encodes each possible reverse order, the positive
residuals, and each nonempty comparison subset explicitly. The theorems
two_sharp and three_sharp give least uniform bounds. The statements
bidding_two_sharp and bidding_three_sharp quantify over increasing positive
real prices. schedule236 and bidding236 give the two distinct optima on
the single list. No reduction from the abstract definitions of the paper to
these fixed-size predicates is formalized here. The interpretation in the
capacity model uses section 2. The arbitrary-n rate, polynomial-time
construction and literature priority are separate questions.

From a Lean 4.19.0 environment with Mathlib v4.19.0, run
    python3 -I review_small.py
or use an existing Mathlib project with
    lake env python3 -I /absolute/path/to/review_small.py

Three altered scripts serve as negative controls. Their failure indicates
the current proofs reject those edits. That alone proves no statement false.
