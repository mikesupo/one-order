#set document(title:"How fast does universal sequencing approach four?",author:"Michael S. Moniz")
#let navy = rgb("#132e43")
#let teal = rgb("#00685e")
#let hint = rgb("#506777")
#let fog = rgb("#eaf4f1")
#let ochre = rgb("#93421d")
#let sans = "Inter"
#let micro(body) = text(font:sans, size:8.2pt, fill:hint, body)
#set page(paper:"us-letter", margin:(x:0.85in,top:0.84in,bottom:0.85in),
  header:context [
    #set text(font:sans,weight:"bold",size:8pt,fill:teal)
    S.A.I.L. #h(7pt) / #h(7pt) UNIVERSAL SEQUENCING #h(1fr) #text(fill:hint)[PREPRINT    /    v1.0]
    #v(-3pt)
    #line(length:100%,stroke:0.5pt+rgb("#bdd1d3"))
  ],
  footer:context [
    #line(length:100%,stroke:0.5pt+rgb("#bdd1d3"))
    #v(-3pt)
    #micro[Michael S. Moniz   ·   Solo Artificial Intelligence Laboratory] #h(1fr) #micro[December 2026    /    #counter(page).display("1")]
  ])
#set text(font:"Libertinus Serif",size:11.9pt,fill:navy,lang:"en")
#set par(leading:0.66em,justify:false)
#set block(spacing:0.74em)
#set math.equation(numbering:none)
#show math.equation.where(block:true):set block(above:8pt,below:8pt)
#show raw: set text(font:"DejaVu Sans Mono",size:8.6pt)
#show link: set text(fill:teal)
#let head(n,t) = block(above:0pt,below:15pt)[
  #text(font:sans,size:9pt,weight:"bold",fill:ochre)[#n]
  #v(4pt)
  #text(size:19.9pt,weight:"bold")[#t]
]
#let tag(t) = text(weight:"bold",fill:teal,t)
#let tile(body) = block(width:100%,inset:12pt,fill:fog,stroke:(left:2pt+teal),body)
#let proof = text(style:"italic")[Proof.]
#let qed = box[$square.stroked$]
#let sk(t) = block(above:14.5pt,below:6pt)[#text(font:sans,size:10.4pt,weight:"bold",fill:teal)[#t]]
#let ref(t) = text(size:10.3pt,t)
#let lab(t) = text(font:sans,weight:"bold",size:8.7pt,fill:ochre,t)
#let tbl(..args) = {
  set text(font:sans,size:9.5pt)
  set table(stroke:(x,y)=>(bottom:0.45pt+rgb("#c0d2d4")),inset:(x:6pt,y:6pt),fill:(x,y)=>if y==0 {fog})
  table(..args)
}
#head[01    /    THE FINITE-JOB QUESTION][How fast does universal sequencing approach four?]
#text(size:14pt,weight:"bold")[Michael S. Moniz] #h(6pt) #micro[SOLO ARTIFICIAL INTELLIGENCE LABORATORY   /   S.A.I.L.]
#v(3pt)
A planner sees the jobs and fixes their order. An adversary can then choose the available processing capacity over time and the cost of finishing late. How much can the planner lose against an order that knows both choices in advance?

Let $alpha_n$ be the worst, over $n$-job instances, of the best deterministic ratio achievable by a single order. Epstein et al. [1] showed that four is the limiting barrier. We ask how much the finite job count saves.
#tile[
#tag[Theorem.] For $n>=1$, put $k=max(8,ceil(n^(1/3)))$ and $delta=1/(144 k^2)$. Then
$ delta <= 4-alpha_n <= 12 ( (pi ln 2)/(2n) )^(2/3). $
Consequently $4-alpha_n=Theta(n^(-2/3))$. For binary rational input a deterministic polynomial-time algorithm gives one order with ratio at most $4-delta/2$.
]
The same rate applies when delivery quantities are announced before ordering and only their dates are unknown, with linear cost and no fixed limit on the delivery count.
#sk[Why counting jobs is the hard part]
The lower bound on $alpha_n$ follows by combining the record construction of Epstein et al. with Meng’s finite bidding bound [2]. For the opposite direction an instance can have exponentially many distinct subset prices. Counting prices as though they were jobs would lose the result.

We adapt the crossing idea in an unrefereed bidding manuscript [3]. Our key step uses an earlier price level to split or replace a group of jobs. If both attempts fail, an individual job must lie in one of two narrow weight ranges.
#image("levels.svg",width:100%)
#micro[Levels are prices of potential waiting sets. The budget here measures the least accumulated weight divided by the price. The earlier level makes the exchange on pp. 4–5 possible.]
#v(5pt)
#tag[A second result.] For jobs of work $2^i$, we give a condition under which optimal bids determine an optimal schedule. It yields the exact ratio $3.898524864339 dots.c$ for one 1,000-job list.
#v(1fr)
#micro[Lean checks exact existence, the transfer from hard bidding lists and the conditional converse. The compressed algorithm and quantitative bidding estimate are paper arguments. See p. 12.]
#pagebreak()
#head[02    /    MODEL AND REDUCTION][A single order from nested waiting sets]
#sk[Jobs, capacity and cost]
All jobs in $U$ are available at time zero. Job $j$ has nonnegative work $a_j$ and weight $w_j$. Write $a(E)$ and $w(E)$ for their sums over $E subset.eq U$. For a permutation $sigma$ let $p_j^sigma$ be the work in the prefix through $j$. Cumulative capacity $A(t)$ is nonnegative and nondecreasing and reaches $a(U)$ in finite time. Use the convention
$ c(s)=inf \{t>=0:A(t)>=s\}, quad C_j^sigma=c(p_j^sigma), quad "cost"(sigma)=sum_j w_j f(C_j^sigma), $
where $f$ is any common nonnegative nondecreasing real-valued function. The permutation is fixed before $A$ and $f$ are chosen. Its ratio is the least $r>=1$ for which its cost is at most $r$ times that of every comparator, for every such pair. It is infinite if no finite $r$ works. This inequality convention covers optima of zero. Take the minimum over orders and then the supremum over instances to define $alpha_n$.

At capacity $s$, the waiting set is $W_(sigma)(s)=\{j:p_j^sigma>s\}$. The same model describes instantaneous jobs consuming a single resource, with supply arriving in deliveries. Interruptions of machine work allow resumption without loss. When completed work by each completion time fits available capacity, sorting a preemptive comparator by its finishing times can only improve its cost.
#sk[The certificate for all cuts]
Suppose a finite nested family of subsets satisfies, for every $E subset.eq U$,
$ exists B " in the family with " a(B)>=a(E) quad "and" quad w(B)<=R w(E). $
Sort jobs by increasing membership count, breaking ties by input position. For any $B$ in the family, every job outside it precedes every job inside it. Indeed all memberships of an outside job are shared by any inside job, which also belongs to $B$.

For any comparator take $E=W_(sigma)(s)$. Its complement fits within $s$. The complement of the corresponding $B$ therefore fits too, so our waiting set is contained in $B$. This proves the pointwise ratio. Conversely a common step cost on an ordinary machine can isolate any such cut.
#sk[From cuts to common costs]
List zero and all prefix work values of both orders as $0=b_0<dots.c<b_m$. Set $g=f compose c$. For either order $tau$, its cost is
$ g(0)w(U)+sum_(i=1)^m (g(b_i)-g(b_(i-1))) w(W_(tau)(b_(i-1))). $
Each job collects exactly the increments up to its prefix value. The constant is common and nonnegative, and every increment is nonnegative. Thus the pointwise comparison suffices for all costs, including discontinuous ones.
#pagebreak()
#head[03    /    PRICE LEVELS][How a failed order leaves a record]
We first use every subset as a candidate. Section 6 uses a smaller family $M$. In either version all candidates are subsets of $U$, the family contains a zero-price row and its maximum work is $a(U)$. Write
$ F(x)=max \{ a(S): S in M, w(S)<=x \}, quad R=4-delta. $
A nested chain is ready through $x$ if each row of price at most $x$ has a certificate as on p. 2 at factor $R$. Its members may be arbitrary subsets of jobs. Its terminal set $P$ contains every member of the chain. Its cost is $w(P)$. We may include $P$ in the chain.
#sk[The transition rule]
In the exact version let $H(x)$ be the least terminal cost of any chain ready through $x$, using $10x$ for an unreachable positive price. If a ready chain through $x$ can be extended by a superset of its terminal set with work at least $F(y)$ and cost at most $R x$, it is ready through $y>=x$. Every newly required price exceeds $x$. In particular,
$ H(x)+y<=R x quad ==> quad H(y)<=H(x)+y quad (0<x<=y). $
Append a maximizing row at $y$ by union. The premise rules out the unreachable value. Terminal sets and intermediate sets need not be rows.
#sk[The price grid]
Put $b=1+2delta$, $X_i=c_0 b^i$ for $i>=0$, $h_i=H(X_i)/X_i$. Choose $c_0>0$ so $9c_0$ is below the smallest positive row price. If all prices vanish the problem is trivial. Initially $h_i=0$ for $X_i<=9c_0$, using a maximum-work zero-price row. If no chain is ready through the last price, $h_i=10$ for all sufficiently large $i$.

Take the least $d_0$ with $b^(d_0)>=2+48delta$. Use the $k$ consecutive strides $d_0,dots.c,d_0+k-1$. For each stride $d$ let $q=b^d$ and $r=R-q$. Then
$ d>=36k^2, quad 2+48delta<=q<=2+12k delta, quad R-r q<=3delta. $
Indeed $(1-2d delta)b^d<=1$ by induction, giving the first bound. Up to the first crossing of $2+48delta$, and while below three, each step adds at most $6delta$. Hence $q<=2+(48+6k)delta<=2+12k delta<3$. Finally $R-r q=(q-2)^2+delta(q-1)$ and $(12k delta)^2=delta$.
#tile[
For each $j=0,dots.c,36k^2-1$ follow indices $j,j+d,dots.c$ to the first one with $h>r$. Call it $i+d$. The first two indices are good since $b^(2d)<=9$. Thus $h_(i-d)<=r$, $h_i<=r$ and $h_(i+d)>r$. Failure supplies $36 k^3$ distinct stride–residue pairs.
]
#pagebreak()
#head[04    /    THE JOB THAT BLOCKS A STEP][Recovering one job from a group]
Fix one first failure from p. 3. Write $u=X_(i-d)$, $x=X_i=q u$, $y=X_(i+d)=q x$, $t=delta x$. From the good middle level the direct transition gives
$ r y<H(y)<=H(x)+y<=R x. $
For the next argument we start one step earlier. Set $z=x-6t$, so $u<=z<=x$. Append a maximizing row at $z$ to a least-cost chain at $u$. Its cost is within $R u$ since $H(u)<=r u$ and $x=q u$. The resulting terminal set $P$ has work at least $F(z)$ and
$ w(P)<=R u-6t<=(r-4delta)x. $
Here $R/q<=r+3delta/q<=r+2delta$. Write $B=y-20t$. The savings imply
$ w(P)+B<=R z, quad w(P)+y<=R x-4t<r y. $
The first inequality uses $R<=4$ and the second uses $R-r q<=3delta$.

Let $A,Y$ maximize work at prices $x,y$ respectively. Thus $a(A)<=a(Y)$. For the exact family, $P$ dominates in work every subset costing at most $x-8t$. The rounded version will preserve precisely this fact.
#tile[
#tag[Job lemma.] Some job in $T=Y without P$ has weight in
$ [x-28t,x] quad "or" quad [y-40t,y]. $
]
#proof Suppose both intervals are empty of such jobs. If $w(T)<=B$, adding $T$ reaches $y$ within $R z$ and below $r y$, a contradiction. Hence $y-20t<w(T)<=y$. The overlap $Y without T$ costs less than $20t$.
#sk[First possibility · set aside a moderate part]
If $D subset.eq T$ has weight between $20t$ and $x-28t$, append $S=T without D$ first. It costs at most $B$. The omitted portion $Y without S$ costs at most $x-8t$, so $a(P)>=a(Y without S)$. Since $P$ and $S$ are disjoint, their union covers $a(Y)$. The chain reaches $y$ at a cost below $r y$, again impossible.

To construct $D$, any job in this middle interval suffices. If jobs lighter than $20t$ together reach $20t$, take their shortest increasing-weight prefix doing so. It costs less than $40t<=x-28t$. Thus we may assume that all the light jobs together cost less than $20t$, and every other job in $T$ weighs more than $x$.
#pagebreak()
#head[05    /    EXCHANGE AND COUNTING][Why a single job can pay for only 32 failures]
#sk[Second possibility · two large jobs]
There must be at least two jobs in $T$ heavier than $x$. Otherwise $w(T)>y-20t$ and the light total below $20t$ would force a job above $y-40t$. Choose the cheaper of two such jobs, say $l$. We have $x<w_l<=y/2$, so $l$ lies outside both $P$ and $A$. Put $S=T without \{l\}$, which costs at most $B$.

If $a(P union S)>=a(A)$, append $S$ to reach level $x$, then append $l$ to reach $y$. The first cost is within $R z$ and the second is below $r y$ and within $R x$. Otherwise $a(P union S)<a(A)$. Append $A union \{l\}$ to $P$ in one block. It costs at most $x+y/2<=B$ because $y>=2x+48t$. Its work exceeds $a(P union T)>=a(Y)$. Either extension contradicts the first failure. This proves the job lemma. #qed
#sk[Counting the failures]
Assign each stride–residue pair to one witnessing job. Use side 0 for the interval around $x$ and side 1 for the interval around $y$. Let $p$ be the corresponding grid index, $i$ or $i+d$. In either case the job weight $w_l$ satisfies
$ (1-28delta)X_p<=w_l<=X_p. $
Thus the job and $p "mod" 16$ identify $p$ uniquely. Indeed $b^16>=1+32delta$ and $(1-28delta)(1+32delta)>1$, since $900delta<=1$.

The direct transition on p. 4 also implies
$ r-3delta<h_i<=r, quad r<h_(i+d)<=r+3delta. $
For the first inequality use $h_i+q>r q$ and $R-r q<=3delta$. For the other use $q h_(i+d)<=R$. The stride determines $r$, and successive values of $q$ differ by $2delta q>=4delta$. Hence the side and $h_p$ identify the stride. Then $p "mod" d$ determines the original residue.
#tile[
The assignment to triples (job, side, grid index modulo 16) is injective. There are at most $32 n$ triples. Failure requires $36 k^3$ pairs, yet $32n<=32 k^3<36 k^3$. Therefore some chain is ready through every price.
]
For the exact family this proves $alpha_n<=4-delta$. The proof used two consecutive good levels before each failure. Counting only the price of a whole subset would not justify the bound of $32n$.
#sk[What the rate measures]
For 1,000 jobs we can take $k=10$. The exact guarantee saves $1/14400$ below four. The efficient version saves at least $1/28800$. Section 9 gives one list with exact ratio $3.898524864 dots.c$. It gives a lower bound on $alpha_1000$. The sharp worst-case value remains open.
#pagebreak()
#set par(leading:0.54em)
#head[06    /    POLYNOMIAL CONSTRUCTION][Which choices must the search keep?]
#sk[Compressing the subsets]
Clear work and weight denominators separately. Put $D=8/delta=1152 k^2$. For each guess $G$ in $\{0\} union \{w_j:j in U\}$ allow jobs of weight at most $G$ and give each label $ceil((n+1)D w_j/G)$, or zero when $G=0$. Process jobs in order. At each total label keep a maximum-work subset from the previous table’s include and exclude choices, preserving the first on ties. There are at most $L=1+n(n+1)D$ labels per table.

For any $E$ use its largest weight as guess, taking zero for the empty set. Induction on the jobs gives a row of at least its work at its total label. The row costs at most
$ w(E)+n G/((n+1)D) <= (1+delta/8)w(E). $
Merge the rows by actual price, preferring greater work, then smaller mask. Keep the first and subsequent strict work records. A cheaper record replaces every discarded row with no loss of work. Thus $M$ includes a zero-price start and reaches $a(U)$. Since $(1+delta/8)(x-8t)<=z$, the dominance property of $P$ on p. 4 survives.
#sk[Searching the records]
Process the $m$ records in increasing order. Initialize the first with its own set. Each reached index stores one chain of least terminal weight among proposals, retaining the first tie. To append a block, take its union with the terminal set. Require the new total weight to be at most $R$ times the first record price whose work exceeds the old terminal work, if one exists. This certifies every newly covered record. Offer a path to all later indices through the work it covers, including free propagation of any excess work.

From each stored source try each later row directly. Also try an optional later row $Z$, retaining this local path with terminal $P$ for the whole trial. For every row $Y$ after $Z$ (or the source if omitted), try $Y$, then separately $Y$ plus any one job as a single block. Also try $T without D'$ then $D'$, where $T=Y without P$ and $D'$ ranges over singletons and increasing-weight prefixes of $T$. Break job ties by index.
#sk[Why one stored chain suffices]
If the last index is missed, redefine $H(x)$ as the stored cost at the last record through $x$, or $10x$ if absent. Sources are final when processed. The direct inequality on p. 3 follows from the single-row trials. For pp. 4–5 start at $u$ and use the record at $z$ locally. The search tries both the split of $Y$ and the exchange with $A$ plus one job. Each needed step passes because after covering through a level the next uncovered price exceeds it. If the first split block suffices, the second still passes since the full cost is within $R x$. Repeated records need no step. If $A$ repeats $Z$, $P$ already covers $A$, so the strict deficit needed for exchange is impossible. Thus the same contradiction applies. Returning the order on p. 2 gives $R(1+delta/8)<=4-delta/2$.

There are $O(n^2 L)$ table updates. Since $m<=(n+1)L=O(n^(11/3))$, the scan makes $O(m^3 n)=O(n^12)$ trials, each requiring polynomial work. Masks use $n$ bits. Products of denominators have at most the sum of their bit lengths. Sums, labels and cross-products have polynomial bit length. Only the proof uses the grid.
#pagebreak()
#set par(leading:0.66em)
#head[07    /    LOWER BOUND][One job for each possible bidding threshold]
#sk[Turning a list into an instance]
Given $0<v_0<dots.c<v_(n-1)$, choose a subsequence ending at the last entry. For threshold $v_j$ pay all selected bids through the first bid at least $v_j$. The objective is to minimize the largest payment divided by its threshold.

Use the record argument of Epstein et al. [1, Theorem 5]. Give job $i$ work $2^i$ and weight $v_i$. Read any permutation backwards, selecting each new maximum index. These indices form a bidding subsequence. At capacity $s_j=a(U)-2^j$ the comparator putting $j$ last leaves only $j$ waiting. The first reverse index at least $j$ has less than $2^j$ work after it in forward order, since all smaller jobs together have work $2^j-1$. So it and all later jobs wait. Their weight includes the entire bid payment at $v_j$.

Thus $alpha_n$ dominates the optimal ratio of every such list. The cut is realized by a step cost on an ordinary machine, or by giving $s_j$ units at time zero and the remainder at time one with linear cost. This two-delivery version chooses quantities after seeing the order.
#sk[How many geometric bids can fit?]
We give the quantitative argument from Meng [2, §4, Lemmas 4.4–4.5] in this notation. For an integer $N>=4$ write $theta=pi/N$, $K=4 cos^2 theta$. Take rational $c>1$ with $c^n>K^((N-2)/2)$. Suppose bids $x_1,dots.c,x_M$ on $1,c,dots.c,c^(n-1)$ achieve ratio at most $K/c$. Then $x_1<=K/c$ and $x_M=c^(n-1)$. Their sums $S_h$ start at $S_0=0$. The threshold just after $x_h$ gives $S_(h+1)<=K x_h$ for $h<M$. Set $S_(M+1)=K x_M$.

For $0<=j<=N-1$ write $u_j=K^((j-1)/2) sin(j theta)/sin theta$. Then $u_0=0$, $u_1=1$ and $u_(j+1)=K(u_j-u_(j-1))$. The differences $u_(j+1)-u_j=K^((j-1)/2) sin((j+2) theta)/sin theta$ are nonnegative through $j=N-2$, with
$ u_(N-2)=u_(N-1)=K^((N-2)/2). $
Starting with $S_2/S_1<=K$, induction gives $S_j/S_(j-1)<=u_j/u_(j-1)$ up to the shorter sequence’s end, since $K(1-1/s)$ increases on $s>0$. If $M>=N-1$, strict growth at $N-1$ is impossible. Hence $M<=N-2$ and $K x_M=S_(M+1)<=x_1 u_(N-1)$, contradicting the choice of $c$.
#tile[
Taking $c$ down to the boundary through rationals gives $alpha_n>=K^(1-(N-2)/(2n))$. Put $N=ceil((2 pi^2 n/ln 2)^(1/3))$. Using $sin theta<=theta$, $ln K<=2 ln 2$ and $1-exp(-s)<=s$ gives
$ 4-alpha_n <= 4 (pi^2/N^2 + ((N-2)ln 2)/n) <= 12 ((pi ln 2)/(2n))^(2/3). $
]
#sk[Even when the delivery quantities are known]
For $n>=2$ announce cumulative supplies $s_(n-1),dots.c,s_0,a(U)$ before ordering. Start at time zero. Under linear cost, stretch just the gap after the offending cut. Its coefficient in the difference against a strictly beaten ratio is positive, so it dominates the fixed gaps. This gives the same rate for known quantities and unknown dates with unrestricted delivery count.
#pagebreak()
#set par(leading:0.55em)
#head[08    /    A CONVERSE FOR BINARY WORK][When do the two optima coincide?]
Give job $i$ work $2^i$ and weight $v_i$, with $0<v_0<dots.c<v_(n-1)$. For bids $B$ ending at index $n-1$, write $p(j)$ for the cumulative payment at threshold $v_j$. Page 7 gives a lower bound from bidding. For some lists the same bids also give a matching order.
#tile[
#tag[Proposition.] Suppose $R>=1$ and $p(j)<=R v_j$ at every threshold. Assume
$ R(v_(i+1)-v_i)<=p(i) quad "for each" i in B " with " i+1<n. $
Read the schedule *backwards*. Take the bid indices in increasing order, then all omitted indices in decreasing order. This schedule has ratio at most $R$. If $R$ is the optimal bidding ratio, it is also the optimal scheduling ratio on these jobs.
]
#sk[How the bill changes with the threshold]
For any $h,j$, define $I=\{i in B:h<=i<j\}$. We claim
$ p(j)<= R (v_h+w(I)). $
For $j<=h$ the bill is at most $p(h)$. For $h<=j<n-1$ take the induction step. If $j$ is skipped, the bill stays the same at $j+1$. If $j$ is selected, the hypothesis gives
$ p(j+1)<=R v_(j+1)<=p(j)+R v_j. $
Here $j$ joins the interval of selected indices. This proves the claim.
#sk[Why the omitted jobs can go last in reverse]
Consider a reverse step adding $j$ to the preceding set $P$. Let $E$ have strictly greater work than $P$. The largest index $h$ where $P$ and $E$ differ belongs to $E$, since work is binary. All indices of $P$ above $h$ belong to $E$.

Put $D=\{i in P:i>j\}$. All bids below $j$ have been taken, and no omitted index below $j$ has been taken. Thus $I subset.eq P$ and $h in.not P$ imply $I subset.eq E without \{h\}$. If $D$ is nonempty, $j$ is omitted and every larger job has already been taken. Then $h<=j$, so $D subset.eq E without \{h\}$ as well. The two sets are disjoint.

The bill $p(j)$ includes all bids below $j$ and a bid costing at least $v_j$. Hence
$ w(P union \{j\}) <= p(j)+w(D) <= R(v_h+w(I)+w(D)) <= R w(E). $
At any positive residual use the first reverse step reaching it. Every feasible waiting set $E$ beats the preceding work. Page 2 now gives the result. #qed
#sk[A simple sufficient test]
If consecutive prices grow by a factor of at most $1+1/R$, then the condition holds since $p(i)>=v_i$ at every bid. In particular, *every list with consecutive price ratios at most $5/4$ has equal optima* for these jobs. Only a bidding ratio at most four is needed. This follows from the transfer on p. 7 and the upper bound on p. 5.

The jump test can fail even at equality. For $(1,2)$ both optima are $3/2$ and the unique optimal bids fail the test. For $(2,3,10)$ both are $3/2$, yet the best order from the rule above gives $5/3$. The unique optimal reverse order $1,0,2$ inserts a job between bids.
#pagebreak()
#set par(leading:0.66em)
#head[09    /    EXACT CERTIFICATE][A 1,000-job instance solved exactly]
#tile[
Take $n=1000$, $a_i=2^i$, $w_i=v_i$, $v_0=10^10$ and $v_(i+1)=v_i+ceil(v_i/50)$. The optimal bidding and scheduling ratios for this instance are both
$ R_* = 9538995750196/2446821831881 = 3.898524864339 dots.c . $
This bounds $alpha_1000$ from below. The asymptotic argument on p. 7 uses a different family.
]
#sk[The upper certificate takes 28 bids]
Use the following zero-based indices. Read them in order, then append unused indices in decreasing order. Reverse this whole sequence to get the forward schedule.
#tbl(columns:(1fr,1fr,1fr,1fr,1fr,1fr,1fr),align:center,
 [67],[122],[171],[216],[259],[300],[340],
 [379],[417],[454],[491],[527],[563],[598],
 [633],[667],[701],[734],[766],[798],[829],
 [859],[888],[916],[942],[966],[986],[999])
#v(2pt)
For each bid check the first threshold after the previous bid, starting at index zero. The largest payment ratio occurs at bid 13, index 563. Its running bill is $1354537396527832$ against $v_528=347448700127102$. The fraction reduces to $R_*$. Since $ceil(v_i/50)<=v_i/4$ and $R_*<4$, p. 8 certifies this order against every cut.
#sk[The lower certificate excludes every smaller ratio]
To test whether any path has ratio *strictly below* $R_*$, take $C_0=0$ and form
$ C_(j+1)=min\{C_i+v_j:0<=i<=j, C_i+v_j < R_* v_i\}. $
Here $C_i$ is the least legal bill ending at index $i-1$, or zero for the empty path. A smaller past bill can only help. The first new threshold $v_i$ is the hardest one. An empty column rules out any continuation, because replacing a larger crossing bid by $v_j$ would have made this column feasible.

Exact integer cross-products over every predecessor give the first empty column at the last price, number 1,000 (index 999). Allowing equality reaches the end. The strict test, the 28 bids and the two transfer directions establish the stated value.
#sk[Reproducing the calculation]
The supplied script also checks the order directly. Before adding a job to $P$, the least weight of a set with strictly greater work is
$ min_(h in.not P) (v_h + sum_(i in P, i>h) v_i). $
Keep the bits above $h$, insert $h$ and clear the lower bits. Only reverse step 13 is tight. The files #raw("bids.csv") and #raw("schedule.csv") record the checks. The numerical certificate is separate from the general Lean proof.
#pagebreak()
#set par(leading:0.56em)
#head[10    /    DELIVERY DATES AND CHECKS][One supply list against every order]
#sk[Quantities fixed before the order]
For the jobs on p. 9 let $s_j=a(U)-2^j$. At time zero start at $s_999$ and deliver the increments to $s_998,dots.c,s_0,a(U)$ at increasing dates. This fixes 1,001 quantities. Only the dates vary. Write $W=w(U)$.
#tile[
#tag[Finite witness.] For every job order there are finite integer dates with linear cost exceeding $97463/25000=3.89852$ times the optimum. Make one gap $100000 n W$ time units long. Give each of the other $n-1$ gaps length one.
]
The reverse records on p. 7 give a cut where 25,000 times the order’s waiting weight minus 97,463 times the comparator’s is a positive integer. Place the long gap there and use the same comparator throughout. The other gaps together cost at worst $-97463(n-1)W$ in this difference. Thus the total difference is positive.

Stretching a gap beats any target below $R_*$. The order on p. 9 thus attains the minimum worst-case ratio $R_*$. At level $s_j$ any order leaves an index at least $j$ waiting, of weight at least $v_j$. The certified order waits at most $R_* v_j$, with equality only at $j=528$. With every gap positive, summing gives strict inequality against $R_*$ times optimum. If dates may coincide, making only gap 528 positive gives equality, since putting job 528 last attains that cut’s minimum.
#sk[Integer checks on seven sizes]
For parameter $k$, take $n=k^3$, $v_0=10^10$ and $v_(i+1)=v_i+ceil(2 v_i/k^2)$. The table tests $4-13/k^2$ with the non-strict recurrence, retaining the original 1,000-job test for comparison. At $3.89852$ that list first blocks at price 967.
#tbl(columns:(1fr,1.15fr,1.6fr),align:(right,right,right),
  [Jobs],[Rejected ratio],[First blocked price],
  [64],[51/16],[36],
  [512],[243/64],[376],
  [1,000],[387/100],[749],
  [4,096],[1011/256],[3,152],
  [32,768],[4083/1024],[25,990],
  [125,000],[9987/2500],[100,459],
  [262,144],[16371/4096],[212,180])
#micro[Positions here count from one. The generator parameter is independent of the lower limit of eight used for the upper bound. The finite checks make no claim for untested parameters.]
#v(3pt)
For larger lists rejected predecessors stay rejected as the bid grows. Hence minimum bills strictly increase by induction. A pointer finds the first legal predecessor, which minimizes the bill. At failure all predecessors are checked.

The checker simulated 35 schedules and tested 13,012 small bid paths. All 4,276 meeting the condition on p. 8 gave equal ratios.
#pagebreak()
#set par(leading:0.66em)
#head[11    /    SMALL CASES][Equal worst cases can hide unequal instances]
Let $B_n$ denote the supremum of the best bidding ratio over all strictly increasing lists of $n$ positive prices. Set $phi=(1+sqrt(5))/2$. In the real-valued model,
#tile[
$ alpha_2=B_2=phi, quad alpha_3=B_3=2. $
On work $(1,2,4)$ and prices $(2,3,6)$, the best schedule costs up to $9/5$ times optimum. The best bidding ratio on those prices is only $3/2$.
]
#sk[Two jobs]
Label the jobs $X,Y$ with weights $x<=y$. If $X$ has at least as much work, take $X,Y$ in reverse. Otherwise take $Y,X$ if $y<=phi x$, and $X,Y$ if $y>phi x$. At each reverse step compare against every subset with more work than the preceding prefix. In the last case the second bill satisfies $x+y<=phi y$ since $(phi-1)phi=1$. Whenever the larger-work job goes first, beating its work requires both jobs. Work $(1,2)$ and weights $(1,phi)$ force $phi$ either way. Rational approximations give the same supremum. For bidding, choose $y$ alone if $y<=phi x$, otherwise $x,y$. The same prices are tight.
#sk[Three jobs]
Write the jobs as $X,Y,Z$ with weights $x<=y<=z$. Use reverse orders again.

*1.* If $x+y<=z$, take $X,Y,Z$. Any improving subset contains an unused job. The successive comparison weights are at least $x,y,z$, respectively.

*2.* If $x+y>z$ and $y<=2x$, start with the larger-work job of $X,Y$, then $Z$, then the other job. The first bill is at most $2x$. An improving subset at step two contains $Z$ or both $X,Y$, so costs at least $z$.

*3.* Otherwise take $X$, then the larger-work job of $Y,Z$, then the other job. At step two the bill is at most $x+z<2x+y<2y$, and any improving set costs at least $y$.

In cases 2 and 3 no singleton beats the first two jobs’ work. Thus the last comparator costs at least $x+y$, and the total is below $2(x+y)$. For bidding, use $y,z$ if $y<=2x$, otherwise $x,y,z$ if $x+y<=z$, and $x,z$ in the remaining case. At prices $(1,2,3)$ all four bid choices cost at least twice some threshold. Page 7 gives the scheduling lower bound.
#sk[Where the extra cost appears]
At prices $(2,3,6)$ the best bids are $(3,6)$. For jobs $A,B,C$ with work $1,2,4$, the reverse orders ABC, ACB, BAC, BCA, CAB, CBA have ratios $11/6,8/3,11/6,9/5,3,3$. The best forward order is A, C, B. At residual work 3, B and C wait at cost 9. A and B together would cost 5. The bidding test only singles out residuals $1,2,4$. At bid index 1 the jump condition fails since $(3/2)(6-3)>3$.
#v(1fr)
#micro[The two-job argument was suggested by Claude. The supplement gives the fixed-size Lean statements and the full enumeration. The bidding cases are included to clarify the comparison.]
#pagebreak()
#head[12    /    EVIDENCE AND ATTRIBUTION][What the proofs cover]
#set text(size:11.3pt)
#set par(leading:0.53em)
#sk[Formal scope]
Lean 4.19.0 with Mathlib checked 109 declarations in 20 modules, including 92 in the main proof and 17 in Supplement A. The only reported axioms were propext, Classical.choice and Quot.sound. Ten altered scripts failed as expected.
#tbl(columns:(1.05fr,2.3fr),
  [Statement],[What Lean checks],
  [finite_jobs],[For $k>=8$, $n<=k^3$ and $144 k^2 delta=1$, an injective order key exists before the common maps and comparator are chosen. It uses all subsets.],
  [failure_impossible],[The transition assumptions contradict complete failure. The exact history satisfies them. The scalar rounding inequality is also checked.],
  [lower_transfer],[A supplied hard bidding list forces every order to lose at a cut.],
  [bid_schedule],[Under the payment and jump hypotheses, the specified order meets the same bound for all common monotone maps.])
A separate file checks the fixed-size predicates in §11 with 16 theorem reports. Their identification with §2 is on paper. The compressed search on p. 6, binary running time, physical interpretations, quantitative bidding estimate, numerical certificates and correspondence with Python remain outside the formal proof.
#sk[Comparison with instance-specific approximation]
Megow and Mestre [5] give a polynomial-time approximation scheme for the best robust ratio on each input. This can give a much better guarantee on easy instances. A fixed positive $epsilon$ in their $(1+epsilon)$ bound cannot certify four uniformly from that bound alone. Substituting $epsilon=delta/8$ in combination with §5 would give at most $4-delta/2$. In their §4.4, the dynamic program costs $O(log_(1+eta) y(J) dot n^((k+2)ell^2))$, with $ell=eta^(-2)$ and $k=log_(1+eta) ell$ in their notation. This is polynomial for fixed internal accuracy $eta$. Letting it shrink with $n$ here gives no polynomial bound. Their hardness theorem concerns exact feasibility against a supplied curve.

We propose the job-count rate and polynomial construction as contributions. Since $B_n<=alpha_n$, our proof also yields $4-B_n>=delta$, with a weaker constant than [3]. The sharp constant, convergence of $n^(2/3)(4-alpha_n)$ and priority remain open.
#sk[Sources]
#set par(leading:0.41em)
#set block(spacing:0.42em)
#ref[\[1\] L. Epstein et al. #link("https://doi.org/10.1137/110844210")[Universal Sequencing on an Unreliable Machine]. SIAM J. Comput. 41 (2012), 565–586, Lemma 2 and Theorems 1, 2, 5. The #link("https://doi.org/10.1007/978-3-642-13036-6_18")[IPCO 2010 abstract] announces a polynomial factor four. The #link("https://page.math.tu-berlin.de/~skutella/IPCO10-final.pdf")[conference paper], Theorem 2, gives $4+epsilon$.]

#ref[\[2\] T. Meng. #link("https://arxiv.org/abs/2612.13287")[Multislope Ski Rental: The Deterministic Ratio Tends to 4, and How Fast]. Preprint, 8 December 2026. Source of the geometric bidding estimate and constant.]

#ref[\[3\] Anonymous. #link("https://doi.org/10.5281/zenodo.25213734")[How fast do finite online bidding and multislope ski rental approach ratio four?] Evidence Press, v0.1.0-candidate, 14 December 2026. Unrefereed. See the #link("https://github.com/ipitchford/finite-bidding-ski-rental-rate/blob/main/manuscript.tex")[manuscript] on positive crossings.]

#ref[\[4\] N. Megow. #link("https://doi.org/10.1007/978-3-319-24971-1_13")[Robustness and Approximation for Universal Sequencing] (2015). Abstract only. The running time remains unverified. For announced quantities see #link("https://doi.org/10.1007/s10951-024-00807-y")[Bérczi, Király and Omlor (2024), §5].]

#ref[\[5\] N. Megow and J. Mestre. #link("https://doi.org/10.1145/2422436.2422490")[Instance-Sensitive Robustness Guarantees for Sequencing with Unknown Packing and Covering Constraints]. ITCS (2013), Theorems 1–4, Corollary 1. #link("https://www.uni-bremen.de/fileadmin/user_upload/fachbereiche/fb3/infcon/CSLog/Publications/nmegow/itcs13-instance-sensitive.pdf")[Author copy].]
#v(1fr)
#micro[© 2026 Michael S. Moniz. #link("https://creativecommons.org/licenses/by-nc-sa/4.0/")[CC BY-NC-SA 4.0]. AI assisted with proofs, code, literature and writing. Claude checked the main results and both supplements before the position 987 extension. No human peer review or priority is claimed.]
#pagebreak()
#set text(size:11.65pt)
#set par(leading:0.58em)
#set block(spacing:0.62em)
#head[13    /    SUPPLEMENT A    ·    BLOCKS IN REVERSE ORDER][Only the first job of each sorted block needs testing]
For work $a_i=2^i$ and $0<v_0<=dots.c<=v_(n-1)$, read an order backwards. Start a block at every new maximum index. Its first job, the *leader*, has the largest index in that block. Block leaders increase. At prices $(2,3,10)$ the optimal reverse order splits as $(1,0)$ then $(2)$. This is the interleaving missed by the construction on p. 8.
#tile[
#tag[Theorem.] Sort each block in decreasing index order, leaving the blocks in place. This cannot increase the worst-case ratio. For the resulting order, a bound $R>=1$ holds exactly when each leader $g$, with preceding set $P$, satisfies
$ w(P)+v_g <= R w(E) quad "for every" E subset.eq U " with " a(E)>a(P). $
]
#sk[The rule for a single step]
For any reverse step adding $j$ after set $K$, the corresponding test is necessary. If $a(E)>a(K)$, take capacity $a(U)-a(E)$. The order leaves at least $K union \{j\}$ waiting, while a comparator can finish all jobs outside $E$. A step cost isolates this cut. Conversely, if all steps pass, use the first step that meets the positive residual and apply p. 2. Leader tests depend only on the sets of the preceding blocks, so sorting within the blocks preserves them.
#sk[Why every other step then passes]
Consider a nonleader $j$ in the sorted block led by $g$. Write $K=P union C$, where $C$ is the part of this block already taken, including $g$. Let $Q$ be the set through the end of the block. For any $E$ beating $K$ in work, let $h$ be the largest differing bit. It belongs to $E$. Every job of $K$ above $h$ belongs to $E$ too.

*If $h>j$*, all jobs in $Q without K$ have index at most $j$. The same bit $h$ shows that $E$ beats $Q$. This is impossible in the final block. Otherwise the next leader test bounds $w(Q)$ by $R w(E)$, enough for the present step.

*If $h<=j$*, every member of $C$ is above $h$, so $C subset.eq E$. Removing $C$ leaves a comparator beating $P$. Apply the test at $g$ and use $v_j<=v_g$ to get
$ w(K)+v_j <= w(P)+v_g+w(C) <= R w(E without C)+w(C) <= R w(E). $
This proves sufficiency. The original order’s leader tests still hold after sorting, proving the first assertion. #qed
#sk[What this characterizes]
Order the blocks of a set partition by increasing maximum, then sort each block downwards. Minimizing over partitions is exact, with no polynomial search bound implied. Before sorting, leaders alone can underestimate the ratio. Sorting improved 343 of the 187,300 orders tested on strictly increasing price lists drawn from 1 through 10 with at most six jobs.
#sk[Where sorting fails]
Compare reverse orders $(2,0,1)$ and $(2,1,0)$. With binary work and unsorted weights $(2,4,1)$, sorting raises the ratio from $7/5$ to $5/3$. With arbitrary work $(2,1,2)$ and unit weights, it raises the ratio from $1$ to $3/2$. Thus neither restriction can simply be dropped.
#v(1fr)
#micro[Lean 4.19.0 checks the criterion and the normalization in #raw("block_criterion") and #raw("normalize_order"). The finite checks and counterexamples are separate from the formal proof.]
#pagebreak()
#head[14    /    SUPPLEMENT B    ·    THE 1,000-JOB INSTANCE][Every optimal order ends with the same 13 jobs]
This holds for the instance on p. 9 under both supply models. Job indices start at zero.
#tile[
#tag[Forced final sequence, in execution order]
#v(4pt)
#align(center)[#text(font:sans,weight:"bold",size:10.4pt)[563   ·   527   ·   491   ·   454   ·   417   ·   379   ·   340   ·   300   ·   259   ·   216   ·   171   ·   122   ·   67]]
]
#sk[The optimal bid path is unique]
Fix $R_*$ from p. 9, put $L_i=floor(R_* v_i)$ and $D_n=w(U)$. Work backwards from $i=n-1$ to zero, computing
$ D_i=max_(i<=j<n) (min(L_i,D_(j+1))-v_j). $
If $i$ is the first uncovered threshold, the integer bill $s$ can be extended exactly when $s<=D_i$. Any subsequence costs at most $w(U)$, giving the terminal cap. For next bid $j$, the new bill must fit the current and continuation caps. This proves the recurrence by induction.

Exact computation gives $D_0=0$. Starting at $s=i=0$, exactly one $j$ satisfies $s+v_j<=min(L_i,D_(j+1))$ at each nonterminal state reached. Set $i=j+1$ and add $v_j$ to $s$. This recovers the 28 bids on p. 9. Every optimal order has these reverse records by p. 7, also for fixed supplies by stretching one gap.
#sk[The tight threshold leaves no room for another job]
At residual $2^528$, the reverse scan first reaches the target at record 563. Jobs 0 through 527 together have work $2^528-1$. The first 13 records alone already weigh $R_* v_528$. Any extra job before record 563 would force a strictly larger ratio because every weight is positive. This forces the displayed ending.
#sk[Why exactly thirteen]
Read backwards, the first order takes the 28 bids in increasing order, then the unused indices in decreasing order. Moving job 0 just after 563 replaces 598 at step 14. Both orders meet $R_*$ at every cut by the test on p. 9.

The reduced denominator of $R_*$ divides only $v_528$ among the prices. With integer waiting weights, no other fixed level can be tight for any order. Every optimum is tight at 528. With positive elapsed time, equality requires all gap length at that level.
#sk[Position 987 · all possible choices]
Exactly *277 jobs* can immediately precede the forced ending. A new record there must be 598. Otherwise, at residual $2^599$, we pay for that job and at least the first 15 records through 633. Writing $S_15$ for their total record weight, the extra job must satisfy
$ v_j <= floor(R_* v_599)-S_15 = 2594374907879, quad v_280 <= 2594374907879 < v_281. $
Move any of the 276 unused jobs through index 280 to reverse step 14 of the first order. It costs less than 598. At displaced steps, more prior work cannot lower the minimum competing weight. The extra bill fits since the minimum integer slack after step 13 in the original step tests equals the allowance above, at step 15. Past the old slot the prefix sets coincide. These 276 jobs and 598 exhaust the choices.
#v(1fr)
#micro[Exact checks outside Lean in #raw("check_blocks.py") and #raw("audit_987.py") cover every step and fixed level for each choice.]
