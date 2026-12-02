#set document(
  title: "Signs and congruences of A331404",
  author: ("Afires (project initiation and research coordination)", "Codex (AI derivation, verification, and writing)"),
  date: datetime(year: 2026, month: 12, day: 2),
  keywords: ("A331404", "formal power series", "coefficient signs", "binomial recurrence", "congruences", "Lean 4"),
)
#let ink = rgb("#183f4a")
#let secondary = rgb("#46565b")
#let rule = rgb("#b5c5c8")
#set page(paper: "a4", margin: (left: 26mm, right: 26mm, top: 24mm, bottom: 23mm),
  header: [
    #set text(font: "New Computer Modern", size: 8.5pt, fill: secondary)
    A331404 #h(1fr) Signs and congruences
    #v(-4pt)
    #line(length: 100%, stroke: 0.45pt + rule)
  ],
  footer: context [
    #set text(size: 8.5pt, fill: secondary)
    Public research manuscript #h(1fr) #counter(page).display("1 / 1", both: true)
  ],
)
#set text(font: "New Computer Modern", size: 11.7pt, lang: "en")
#set par(justify: true, leading: 0.83em, spacing: 1.15em)
#show math.equation.where(block: true): set block(above: 6.4pt, below: 6.4pt)
#set heading(numbering: "1.")
#show heading.where(level: 1): it => block(above: 10pt, below: 6pt)[
  #text(size: 15pt, weight: "bold", fill: ink)[#counter(heading).display("1.") #h(4pt) #it.body]
]
#show raw: set text(font: "Consolas", size: 8.8pt)
#let tag(body) = text(weight: "bold", body)
#let done = box(inset: (left: 3pt))[$square.stroked$]
#let href(url, body) = text(fill: ink, link(url, body))
#let repo = "https://github.com/balacccpbule-ux/left-to-solve-research/blob/5362b2da25ddfb099b5e0d7e0842fdb8184b3449/oeis-a331404/"
#let mono(s) = text(font: "Consolas", size: 8.8pt, s)

#align(center)[
  #text(size: 21pt, weight: "bold", fill: ink)[Signs and congruences of A331404]
  #v(6pt)
  #text(size: 11pt)[Afires — Project initiation and research coordination.]
  #v(2pt)
  #text(size: 9.5pt, fill: secondary)[Public research manuscript · Version 1.0 · 2 December 2026]
]
#v(4pt)
#tag[Abstract.] We prove that the signs of OEIS A331404 repeat in the order
$+, +, -, -$ from index zero. The sequence is defined by a binomial recurrence
with cancellation. Substitution of $i t$ into its exponential generating
function identifies two formal series whose relevant coefficients are strictly
positive. A separate calculation in the recurrence gives $a_n ≡ 1 space (mod 2)$
and $a_n ≡ (-1)^floor(n/2) space (mod 3)$ for every $n≥0$. In particular,
$abs(a_n) ≡ 1 space (mod 6)$. The sign theorem and both congruences have been
verified in Lean 4 for the original integer recurrence.

#text(size: 10pt)[*Keywords.* Formal power series, binomial recurrence, coefficient signs, modular periodicity, Lean 4.]

= The sequence and the results
Ilya Gutkovskiy introduced A331404 in 2020 [1]. Set $a_0=1$ and, for $n≥1$, define
$ a_n = sum_(k=1)^n (-1)^(n-k) binom(n,k) a_(k-1) a_(n-k). $ <recurrence>
The first eight terms are $1,1,-1,-7,19,229,-1009,-17263$. Cancellation
already enters at index four, where $a_4=28-6+4-7=19$. Nevertheless, the signs
obey the same rule in every block.

#tag[Theorem 1.] For every integer $n≥0$, $(-1)^floor(n/2) a_n>0$.

#tag[Theorem 2.] Every $a_n$ is odd. Its residue modulo three is $1$ for
$n≡0,1 space (mod 4)$ and $2$ for $n≡2,3 space (mod 4)$.

Let $A(z)=sum_(n≥0) frac(a_n z^n,n!)$. In 2024 Jianing Song conjectured that
$A$ is the local inverse of $g(x)=x-1/x-log x$ at $x=1$, with radius of
convergence $sqrt(3)-pi/3$ [1]. NOELOO6 established the radius and identified
the local inverse as the function $U$ satisfying $U(0)=1$ and $U'=A$ [2].
Indeed, the recurrence gives $A''(0)=-1$, whereas $g'(1)=1$ and $g''(1)=-1$
force the inverse to have second derivative $+1$. Theorems 1 and 2 concern
the individual coefficients. Their proofs below take place in formal series
rings and finite fields.

The reason for introducing $i$ is visible in the two parities:
$i^(2m)=(-1)^m$ and $i^(2m+1)=i(-1)^m$. It will suffice to show that
the relevant real and imaginary coefficients of $A(i t)$ are positive.

#pagebreak()
= A formal series with positive odd coefficients
Write $[t^j]F$ for the coefficient of $t^j$ in $F$. All integrals of formal
series have constant term zero.

#tag[Lemma 1.] Over $QQ$ the exponential generating function $A$ is the unique
solution of
$ A(z)=1+A(-z) integral_0^z A(s) dif s. $ <integral>
_Proof._ The right side has constant term 1. In its degree-$n$ product,
the degree-$k$ term of the integral has coefficient $frac(a_(k-1),k!)$,
and the degree-$(n-k)$ term of the reflected factor has coefficient
$frac((-1)^(n-k) a_(n-k),(n-k)!)$. Summing and multiplying by $n!$ recovers
the defining recurrence. Each new coefficient depends only on lower ones,
which also proves uniqueness over $CC$. #done

#tag[Lemma 2.] There exists a series $r(t)=sum_(j≥1)r_j t^j$ over $QQ$ such that
$ 2(1-3r^2)r'=(1+r^2)^2, quad r(0)=0. $ <cayley>
Every even coefficient of $r$ is zero and every odd coefficient is positive.

_Proof._ Take the formal compositional inverse $r$ of
$ H(x)=integral_0^x frac(2(1-3u^2),(1+u^2)^2) dif u. $
It exists since $H(0)=0$ and $[x]H=2$. Differentiating $H(r(t))=t$ gives
the displayed equation. The integrand is even, so $H$ is odd. Both $r(t)$ and
$-r(-t)$ invert $H$, and uniqueness gives $r(t)=-r(-t)$.

To see positivity, rewrite the equation as
$ 2r'=1+2r^2+r^4+6r^2 r'. $
The constant term gives $r_1=1/2$. Suppose $r_0,dots,r_n$ are nonnegative.
The only possible appearance of $r_(n+1)$ on the right at degree $n$ is in
$r^2 r'$, multiplied by $[t^0]r^2=0$. Every remaining summand is nonnegative,
so $2(n+1)r_(n+1)≥0$. Induction gives $r_j≥0$ for all $j$. If $r_(2m+1)>0$,
then $[t^(2m+2)]r^2≥r_1 r_(2m+1)>0$. The term $2r^2$ on the right now gives
$r_(2m+3)>0$. This proves strict positivity starting with $r_1$. #done

#tag[Corollary 1.] Put $D=(1-3r^2)^(-1)$, $E=(1-r^2)D$ and $O=2r D$.
Then $[t^(2m)]E>0$ and $[t^(2m+1)]O>0$ for every $m≥0$.

_Proof._ The geometric series $D=sum_(j≥0)(3r^2)^j$ has nonnegative
coefficients and constant term 1. Since $E=1+2r^2D$, we have $E(0)=1$;
for $m≥1$, its degree-$2m$ coefficient is at least $2r_1 r_(2m-1)>0$.
The degree-$(2m+1)$ coefficient of $O$ is at least $2r_(2m+1)>0$. #done

#pagebreak()
= Identification of the coefficients
#tag[Lemma 3.] The series of Corollary 1 satisfy $A(i t)=E(t)+i O(t)$.

_Proof._ Put $e=1+i r$, $d=1-i r$ and $K=1-3r^2$. Define $W=e/d$ and
$V=E+i O=e^2/K$. The denominators have constant term 1. Oddness of $r$ gives
$V(-t)=d^2/K$, while $d e=1+r^2$. Lemma 2 gives
$ W'=frac(2 i r',d^2)=i frac((1+r^2)^2,K d^2)=i V, quad W(0)=1. $
Also, $e^2-K=2i r d$, so
$ V(t)-1=frac(2i r d,K)=V(-t)(W(t)-1). $
Substitute $W(t)-1=i integral_0^t V(s) dif s$. The resulting equation also
holds for $A(i t)$ by Lemma 1. Its constant term is 1, and coefficient comparison
again determines each term from lower ones. Thus $V(t)=A(i t)$. #done

_Proof of Theorem 1._ At index $n$, the coefficient of $A(i t)$ is
$frac(i^n a_n,n!)$. Take the real part for $n=2m$ and the imaginary part for
$n=2m+1$. Corollary 1 gives
$ frac((-1)^m a_(2m),(2m)!)=[t^(2m)]E>0, quad
  frac((-1)^m a_(2m+1),(2m+1)!)=[t^(2m+1)]O>0. $
The factorials are positive, including at $m=0$. #done

= The two congruences
_Proof of Theorem 2._ Modulo two, if all terms at indices below $N$ are odd,
then $a_N≡sum_(j=1)^N binom(N,j)=2^N-1≡1$ for $N≥1$. Induction starts at $a_0=1$.

In $FF_3$ set $b_n=(-1)^floor(n/2)$. To test the recurrence at $n+1$, consider
$ S_n=sum_(k=0)^n (-1)^(n-k) binom(n+1,k+1) b_k b_(n-k). $
If $n$ is even, the indices $k$ and $n-k$ have the same parity. For two even
indices the product is $b_n$; for two odd indices it is $-b_n$ and the weight
$(-1)^(n-k)$ flips its sign. Hence $S_n=b_n dot (2^(n+1)-1)=b_n=b_(n+1)$ in
$FF_3$, since $2=-1$ and $n+1$ is odd.

If $n$ is odd the indices have opposite parity, so $b_k b_(n-k)=b_n$.
Removing the $j=0$ term from the expansion of $(1-1)^(n+1)$ gives
$ sum_(k=0)^n (-1)^(n-k) binom(n+1,k+1)=-(-1)^(n+1)=-1. $
Thus $S_n=-b_n=b_(n+1)$. Since $b_0=a_0=1$, induction proves $a_n≡b_n space (mod 3)$.
In particular $gcd(abs(a_n),6)=1$. By Theorem 1, $abs(a_n)=(-1)^floor(n/2) a_n$,
so $abs(a_n)$ is odd and is 1 modulo three, hence is 1 modulo six. #done

#pagebreak()
= Formal verification and reproducibility
The Lean function #mono("A331404.Series.integerTerm") defines the integer
sequence directly by the recurrence in Section 1. The main result in
#mono("A331404.GlobalSigns") has one argument and no additional hypotheses [3].
#block(fill: rgb("#f0f4f4"), inset: (x: 9pt, y: 6pt), width: 100%)[
```lean
theorem sign_at (n : ℕ) :
    0 < (-1 : ℤ) ^ (n / 2) * Series.integerTerm n
```
]
Here #mono("n / 2") is natural-number division. The congruence declarations
are #mono("integerTerm_mod_two") in namespace #mono("A331404.Series") and
#mono("integerTerm_mod_three_residues") in #mono("A331404.ModThree"). The
proof in #mono("Reflection.lean") obtains oddness by applying coefficient
nonnegativity to both $r(t)$ and $-r(-t)$.

The build used Lean 4.33.1 and Mathlib revision
#mono("0df444a360eaa60ab8c11dca51a86af692955474"). With the corresponding
Mathlib environment available, run these commands from the sequence directory:
#block(fill: rgb("#f0f4f4"), inset: (x: 9pt, y: 6pt), width: 100%)[
```text
python verify_lean.py /path/to/formal-conjectures
python check.py --oeis
```
]
A clean build checked ten modules. All 29 audited declarations use only
#mono("propext"), #mono("Classical.choice") and #mono("Quot.sound"). The second
command requires #mono("mpmath") and network access to the OEIS table. An
independent integer evaluation through $n=404$ reproduced every published
entry at indices 0 through 200 [1, 3].

*Scope and status.* The sign theorem and the two congruences are formalized for
all indices. The modulus-six assertion follows at the end of Section 4. The
concrete integral representation for the magnitudes and their two-term
asymptotic expansion remain outside this formalization. The Left to Solve
review concerns the correspondence between the catalog statement and the
OEIS entry [4]. This public research manuscript has not been peer reviewed.

*Contributions.* Afires initiated and coordinated the project. Afires did not
participate in the mathematical derivation or review. Codex, an AI system,
carried out the derivation, Lean formalization, computational checks, and
manuscript preparation.

#block(above: 9pt, below: 4pt)[#text(size: 13pt, weight: "bold", fill: ink)[References]]
#block[
  #set text(size: 9.8pt)
  #set par(leading: 0.65em, spacing: 0.6em)
  [1] I. Gutkovskiy. _A331404._ OEIS, 2020. Conjecture by J. Song (2024);
  table for $0≤n≤200$ by A. Howroyd.
  #href("https://oeis.org/A331404")[Sequence entry] · #href("https://oeis.org/A331404/b331404.txt")[Data table].

  [2] NOELOO6. Proof for A331404: corrected inverse and exact radius, 2026.
  #href("https://github.com/NOELOO6/lean-conjecture-proofs/blob/main/solutions/A331404.md")[Author's exposition] ·
  #href("https://github.com/lefttosolve2/open-math-agents/pull/43533")[Merged upstream proof, PR 43533].

  [3] Afires-coordinated research project. _A331404 formal verification_,
  revision #mono("5362b2da25dd"), 2026.
  #href(repo+"lean/GlobalSigns.lean")[Sign theorem] · #href(repo+"lean/ModThree.lean")[Congruence theorem] · #href(repo+"lean/verification.txt")[Axiom audit and source hashes].

  [4] Left to Solve. #href("https://lefttosolve.com/p/oeis-a331404")[A331404 problem record] ·
  #href("https://github.com/lefttosolve2/open-math-agents/issues/182979")[Catalog review, issue 182979].
]

