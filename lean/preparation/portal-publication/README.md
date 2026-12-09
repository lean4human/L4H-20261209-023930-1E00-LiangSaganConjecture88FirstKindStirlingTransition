# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Liang–Sagan Conjecture 8.8 on log-concavity followed by log-convexity of unsigned Stirling numbers of the first kind

## Original statement

    Let $c(n,k)$ be the number of permutations of an $n$-element set with exactly $k$ disjoint cycles. Is it true that for each $k\in\mathbb Z_{\ge0}$ there is an integer $N_k$ such that every integer $n\ge1$ satisfies
    $$
    \begin{aligned}
    c(n-1,k)c(n+1,k)&\le c(n,k)^2 &&\text{if }n<N_k,\\
    c(n,k)^2&\le c(n-1,k)c(n+1,k) &&\text{if }n\ge N_k?
    \end{aligned}
    $$

## Source or original work

    Jinting Liang and Bruce E. Sagan. Log-concavity and log-convexity via distributive lattices. arXiv:2408.02782v2 (2026). §8.2, Conjecture 8.8 (p. 35) and §1, inequalities (1) and (2) (pp. 1–2).

## Definitions and assumptions

    The row index $n$ and cycle count $k$ are nonnegative integers. Fixed points count as cycles. The empty permutation gives $c(0,0)=1$. The conventions $c(n,0)=0$ for $n>0$ and $c(n,k)=0$ for $k>n$ apply in both inequalities, with $c(0,k)$ entering at the center $n=1$.
