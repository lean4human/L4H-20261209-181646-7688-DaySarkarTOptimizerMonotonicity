# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Day–Sarkar Conjecture 2 on monotonicity of the optimal T-graph parameter

## Original statement

    For every such graph $G$, is there a function $q_G:[0,1]\to[0,1]$ such that for every $\beta\in[0,1]$, $q_G(\beta)$ maximises $q\mapsto t(G,T_n^e(q))$ over $q\in[0,1]$, and $q_G(\beta_1)\le q_G(\beta_2)$ whenever $0\le\beta_1\le\beta_2\le1$? At each density, any maximising parameter may be chosen.

## Source or original work

    A. Nicholas Day and Amites Sarkar, On a Conjecture of Nagy on Extremal Densities, SIAM Journal on Discrete Mathematics 35(1) (2021), 294–306. DOI 10.1137/19M1296525. arXiv:1910.13465v1. arXiv:1910.13465v1, §5, printed p. 14, Conjecture 2 and the preceding definition of the maximising parameter.

## Definitions and assumptions

    Let $G$ be any finite labelled simple graph with $v$ vertices. For $\beta,q\in[0,1]$, construct an $n$-vertex graph $T_n^e(q)$, with $e=\beta n^2/2$ the asymptotic edge count, from yellow, red and blue parts with limiting proportions
    $$
    y=\sqrt{\beta}\,q,\qquad r=1-\sqrt{1-\beta(1-q^2)},\qquad b=\sqrt{1-\beta(1-q^2)}-\sqrt{\beta}\,q.
    $$
    Take the yellow and red sizes to be $\lfloor yn\rfloor$ and $\lfloor rn\rfloor$, and put the remaining vertices in the blue part. The yellow and red parts are cliques, the blue part is independent, every red vertex is adjacent to every yellow and blue vertex, and there are no yellow–blue edges. Define $t(G,T_n^e(q))$ as the limit of $\operatorname{hom}(G,T_n^e(q))/n^v$ as $n\to\infty$, counting all adjacency-preserving maps, including noninjective ones.
