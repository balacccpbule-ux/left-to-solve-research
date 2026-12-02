#set document(title: "Winning moves in sparse Atomic Wari and a reduction of the finiteness conjecture",
  author: "Afires", description: "A Lean-checked equivalence between finiteness of the losing single heaps in octal game .37 and two open additive covering statements.",
  keywords: ("octal game .37", "Sprague-Grundy value", "P-position", "OEIS A137295"))
#let ink = rgb("#20363e")
#let muted = rgb("#455d64")
#set text(font: "New Computer Modern", size: 11.9pt, lang: "en")
#set page(paper: "a4", margin: (x: 24.5mm, top: 24mm, bottom: 22mm),
  header: [#set text(size: 9pt, fill: muted); Sparse Atomic Wari #h(1fr) OEIS A137295],
  footer: context [#set text(size: 9pt, fill: muted); Public research manuscript #h(1fr) #counter(page).display("1 / 1", both: true)])
#set par(justify: true, leading: 0.76em, spacing: 0.76em)
#set heading(numbering: "1")
#show heading.where(level: 1): it => block(above: 10pt, below: 5pt)[#set text(size: 15.2pt, weight: "bold", fill: ink); #counter(heading).display() #h(3pt) #it.body]
#let theorem(name, body) = block(above: 7pt, below: 5pt)[#text(weight: "bold", fill: ink, name) #h(2pt) #body]
#let qed = [#h(1fr)$square$]
#let ref(url, label) = text(fill: ink, link(url,label))
#let repo = "https://github.com/balacccpbule-ux/left-to-solve-research"
#let rev = "efa5681abaf8efa3089e5717507519a5a7fad30a"
#let up = "https://github.com/lefttosolve2/open-math-agents"

#block[#set par(justify: false); #set text(size: 19.5pt, weight: "bold", fill: ink, hyphenate: false); Winning moves in sparse Atomic Wari#linebreak()and a reduction of the finiteness conjecture]
#v(5pt)
#text(size: 12pt)[Afires — Project initiation and research coordination.]
#linebreak()
#text(size: 10pt, fill: muted)[Public research manuscript · Version 1 · 2 December 2026]

*Abstract.* Let $g(n)$ be the Grundy value of a single heap of size $n$ in the normal-play octal game .37. Every positive even heap is winning. An odd heap of size $2k+3$ is winning exactly when there are nonnegative integers $i,j$ with $i+j=k$ and $g(2i)=g(2j+1)$. Consequently, the set of losing heap sizes is finite if and only if such index sums cover all sufficiently large even integers and all sufficiently large odd integers. Lean verifies the move criteria and both directions of this equivalence. The two covering assertions remain open.

#text(size: 10.2pt)[*Keywords* #h(4pt) Octal games, Sprague–Grundy values, losing positions, OEIS A137295.]

= The game and the conjecture
Erickson [1, p. 295] identified sparse Atomic Wari with octal game .37. A player chooses one heap, removes either one or two seeds, and may split the remainder into two heaps only after removing two seeds. A player with no legal move loses. Erickson's search of the first 200,000 single-heap values found thirteen losing sizes, the largest being 407. He suggested that the list might be complete. Zucker recorded the sizes as OEIS A137295 [2]. The formal question [3] asks whether the set of losing sizes is finite. A proof of finiteness alone would still leave the largest losing size to be determined.

Write $NN={0,1,2,dots}$. For a set $V$ of nonnegative integers, $"mex"(V)$ is the least nonnegative integer outside $V$. The empty heap has $g(0)=0$, and $g(1)=1$ because the only move empties the heap. By the Sprague–Grundy sum rule, the value of two independent heaps is the bitwise exclusive-or $g(a) ⊕ g(b)$. A position is losing exactly when its value is zero.

#theorem[ Lemma 1. ][For $n≥2$, a heap is winning if and only if $g(n-1)=0$ or there are $a,b∈NN$ with $a+b=n-2$ and $g(a)=g(b)$.]
_Proof._ The values of the options of a heap of size $n$ form the set
$ V_n={g(n-1)} union {g(a) ⊕ g(b) ∣ a,b∈NN, a+b=n-2}. $
A zero part represents an unsplit remainder, including the empty remainder when $n=2$. Thus $g(n)="mex"(V_n)$ is nonzero exactly when $0∈V_n$. The split contributes zero precisely when the two values agree. #qed

#pagebreak()
= Winning moves for even and odd heaps
#theorem[Theorem 2.][For every $k∈NN$, the heap of size $2k+2$ is winning.]
_Proof._ Remove two seeds and split the remainder evenly. The opponent faces two heaps of size $k$ with combined value $g(k) ⊕ g(k)=0$. For $k=0$, the move takes the last two seeds. #qed

#theorem[Theorem 3.][For every $k∈NN$,]
$ g(2k+3) ≠ 0 quad ⇔ quad exists i,j∈NN: i+j=k quad "and" quad g(2i)=g(2j+1). $
_Proof._ Removing one seed leaves the positive even heap $2k+2$, from which the opponent wins by Theorem 2. By Lemma 1, a winning move must therefore remove two seeds and leave parts of equal Grundy value. Their sizes sum to the odd number $2k+1$, so exactly one part is even. Write that part as $2i$ and the other as $2j+1$. The size constraint becomes $i+j=k$. Conversely, any such equal-value pair gives a legal move whose option value is zero. #qed

For size 3 the only index pair is $(0,0)$, and $g(0)≠g(1)$. Hence 3 is losing. For size 5, the pair $(0,1)$ works because $g(0)=g(3)=0$. The winning move simply removes two seeds and leaves the heap of size 3.

= Two open covering assertions
Let $P={n∈NN ∣ g(n)=0}$, and collect the admissible index sums in
$ C={i+j ∣ i,j∈NN, g(2i)=g(2j+1)}. $
Theorems 2 and 3 and the boundary values at 0 and 1 give the exact identity
$ P={0} union {2k+3 ∣ k∈NN, k∉C}. $
The two residue classes of odd heaps above size 1 have separate covering questions:
$ H_1: & quad exists N_0∈NN, quad forall r≥N_0, quad 2r∈C. \
  H_2: & quad exists N_1∈NN, quad forall r≥N_1, quad 2r+1∈C. $
Here $H_1$ concerns heap sizes $4r+3$, and $H_2$ concerns heap sizes $4r+5$. The thresholds need not coincide.

#theorem[Theorem 4.][The set $P$ is finite if and only if $H_1$ and $H_2$ both hold.]
_Proof._ If $P$ is finite, choose an upper bound $B$ for it. Whenever $2k+3>B$, Theorem 3 gives $k∈C$. Substituting $k=2r$ and $k=2r+1$ for $r≥B$ proves both assertions. Conversely, suppose both assertions hold and put $M=max(N_0,N_1)$. Every $k≥2M$ is either $2r$ or $2r+1$ with $r≥M$, so every such $k$ belongs to $C$. By the displayed identity, every nonzero member of $P$ has the form $2k+3$ with $k<2M$. This is a finite set. #qed

#pagebreak()
= Formal verification and reproducibility
The reduction [4] uses the published definitions of `grundy`, `opts` and `mex` [3]. The upstream implementation builds the list $g(0),…,g(n-1)$ by appending one mex at each step. The proof checks that looking up an earlier index in this list gives its original value before applying Lemma 1. The five public declarations in `OMA.R_oeis_a137295_R1` have the following scope.

#table(columns: (36%,64%), align: left, inset: (x: 5pt, y: 3.3pt), stroke: none,
  table.hline(stroke: 0.7pt + ink),
  [*Lean declaration*], [*Statement*], table.hline(stroke: 0.35pt + muted),
  [`winning_iff`], [The move criterion of Lemma 1 for $n≥2$.],
  [`even_wins`], [Theorem 2, including size 2.],
  [`odd_wins_iff`], [Theorem 3, including size 3.],
  [`main`], [$H_1$ and $H_2$ imply the upstream finiteness claim.],
  [`finite_iff_coverage`], [Both directions of Theorem 4.], table.hline(stroke: 0.7pt + ink))

Use Lean 4.33.1 and Mathlib v4.33.1 (`0df444a360ea`) in the #ref("https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53")[pinned formal-conjectures checkout] (`9097e2f90e66`). From the research repository [4], run the commands below with the local paths to [3] and that checkout.
#block(inset: (x: 7pt, y: 5pt), fill: rgb("#f2f4f4"), width: 100%)[
  #text(size: 9pt)[`python oeis-a137295/verify.py <statement.lean> <formal-conjectures>`#linebreak()
  `python oeis-a137295/check_positions.py`]
]
The first command checks the statement hash, compiles the reduction and audits all five declarations. Each depends on `propext`, `Classical.choice` and `Quot.sound`. The original statement has a proof placeholder. The reduction refers to its type, and the audit finds no dependency on `sorryAx`.

The second command checks direct game-tree outcomes for single-heap starts of sizes 0 through 24. It also compares the criteria with a separate mex computation for sizes 2 through 2048. The losing sizes in $[0,2048]$ are exactly
$ 0, 3, 11, 19, 29, 45, 71, 97, 123, 149, 175, 313, 407. $
These checks supply neither threshold in $H_1$ or $H_2$. In particular, the two open covering assertions and the conjecture that 407 is the last losing size remain unproved here.

*Contributions and status.* Afires initiated and coordinated the project and did not undertake mathematical derivation or review. Codex (AI) derived the criteria and reduction, formalized the proofs in Lean, ran the axiom audit and computational cross-checks, and wrote the manuscript. This public manuscript has not undergone peer review. The upstream batch pull request containing the reduction was open at the version date [5].

#block(above: 7pt, below: 4pt)[#text(weight: "bold", fill: ink)[References and source files]]
#set text(size: 9.9pt)
#set par(leading: 0.56em, spacing: 0.38em)
[1] J. Erickson. #emph[Sowing Games]. In R. J. Nowakowski (ed.), #emph[Games of No Chance], MSRI Publications 29, Cambridge University Press, 1996, pp. 287–297. #ref("https://jeffe.cs.illinois.edu/pubs/pdf/sowing.pdf#page=9")[Original article, p. 295.]

[2] J. Zucker. #emph[P-positions in sparse Atomic Wari, octal game .37]. OEIS, 2008. #ref("https://oeis.org/A137295")[A137295.]

[3] S. Rajendiran. Left to Solve statement for A137295, version `17012cb1f33a`. #ref(up + "/blob/17012cb1f33a524562a899ece484157bb6fa1ec9/statements/oeis-a137295.lean")[Lean source.]

[4] Afires research repository. A137295 reduction and checks, commit `efa5681abaf8`. #ref(repo + "/blob/" + rev + "/reductions/oeis-a137295.R1.lean")[Proof.] #ref(repo + "/tree/" + rev + "/oeis-a137295")[Scripts.]

[5] Left to Solve. #ref(up + "/pull/180486")[Upstream pull request 180486], file `reductions/oeis-a137295.R1.lean`.
