# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    One-bit and truncated local bound conjectures for the double Collins–Gisin–Linden–Massar–Popescu (CGLMP) game

## Original statement

    Fix an integer $d\ge 2$. In the Collins–Gisin–Linden–Massar–Popescu (CGLMP) game, Alice and Bob receive inputs $x,y\in\{0,1\}$ and return outputs $a,b\in\{0,\ldots,d-1\}$. Write $w(x,y,a,b)$ for the winning predicate, defined by the four respective conditions
    $$
    \begin{array}{c|cc}
     & y=0 & y=1\\ \hline
    x=0 & a\ge b & a\le b\\
    x=1 & a<b & a\ge b
    \end{array}
    $$
    Play two copies in parallel. The inputs are $X=(x,x')$ and $Y=(y,y')$ in $I=\{0,1\}^2$, and the outputs are $A=(a,a')$ and $B=(b,b')$ in $O_d=\{0,\ldots,d-1\}^2$. Winning requires both $w(x,y,a,b)$ and $w(x',y',a',b')$. For subsets $S,T\subseteq I$, let
    $$
    F_{S,T}(P)=\sum_{X\in S}\sum_{Y\in T}\sum_{A\in O_d}\sum_{B\in O_d}
    \mathbf{1}_{\{w(x,y,a,b)\,\wedge\,w(x',y',a',b')\}} P(A,B\mid X,Y).
    $$
    Thus the Bell expression sums the conditional winning probabilities over the retained input pairs. Let $L_{A\to B}(F)$ and $L_{B\to A}(F)$ be its maximum over shared-randomness strategies with one classical bit sent in the indicated direction, and let $L(F)$ be its maximum over local hidden-variable strategies without communication. The models are specified below.
    
    Set $S_0=\{(0,0),(0,1),(1,1)\}$ and $T_0=\{(0,0),(1,1)\}$. Prove that for every integer $d\ge 2$ all three conjectured bounds hold:
    $$
    \begin{aligned}
    L_{A\to B}(F_{I,I})&=L_{B\to A}(F_{I,I})=12,\\
    L(F_{S_0,S_0})&=7,\\
    L(F_{S_0,T_0})&=4.
    \end{aligned}
    $$
    Each maximum includes its attainability. The first equality concerns the double CGLMP game and the latter two concern its symmetric and asymmetric input truncations.

## Source or original work

    István Márton, Erika Bene, Péter Diviánszky and Tamás Vértesi. Beating one bit of communication with and without quantum pseudo-telepathy. arXiv:2308.10771v1 (21 August 2023). DOI 10.48550/arXiv.2308.10771. §IV.A, p. 7, Eq. (23), Table IV and the paragraph beginning “Let us now consider playing two or more instances”; §IV.B, p. 8, Eq. (24) and the paragraph beginning “Let us denote this three-input inequality”; §IV.C, p. 8, the paragraph beginning “We begin with the four-setting”. Local and one-bit models are Eqs. (2)–(3) in §II.A, p. 3. Table I, p. 2, marks the full double game as bidirectional.

## Definitions and assumptions

    In the formal model the hidden variable $t$ has an arbitrary probability measure $\mu$ on $\mathbb R$. For every input (and received bit, when applicable), each response is a probability distribution on $O_d$ at every $t$ and its components are measurable in $t$. Local strategies have
    $$P(A,B\mid X,Y)=\int p_A(A\mid X,t)p_B(B\mid Y,t)\,d\mu(t).$$
    For a bit from Alice to Bob, the message is a measurable function $\ell(X,t)\in\{0,1\}$ and
    $$P(A,B\mid X,Y)=\int p_A(A\mid X,t)p_B(B\mid Y,\ell(X,t),t)\,d\mu(t).$$
    For a bit from Bob to Alice, use a measurable $\ell(Y,t)$ and
    $$P(A,B\mid X,Y)=\int p_A(A\mid X,\ell(Y,t),t)p_B(B\mid Y,t)\,d\mu(t).$$
    The joint outputs may depend on both input coordinates. Input truncation restricts the summation to the specified input sets.
