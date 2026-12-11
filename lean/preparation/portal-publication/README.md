# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Does the spectral gap of a connected gate pattern depend on Hamming weight?

## Original statement

    For every family of connected gate patterns of polynomial length, does at least one of the following assertions hold?
    
    1. For every $n\geq 2$ and all weights $1\leq k,\ell<n$, the two gaps agree exactly, so $\Delta_{n,k}=\Delta_{n,\ell}$.
    2. For every fixed pair of positive integers $k,\ell$, there exist constants $C>0$ and $b>0$ and an integer $N$ such that for all $n\geq N$ with $n\geq 2$ and $n>\max\{k,\ell\}$,
       $$\left|\Delta_{n,k}-\Delta_{n,\ell}\right|\leq C e^{-bn}.$$
       The constants and threshold may depend on the family and on the pair of weights.

## Source or original work

    Monbroussou and coauthors, Trainability and Expressivity of Hamming-Weight Preserving Quantum Circuits for Machine Learning, published in Quantum in 2025. The comparison is proposed in footnote three on page 44 of appendix F, subsection nine.

## Definitions and assumptions

    For each $n\geq 2$, let $V_n=\{1,\ldots,n\}$ and let the $n$-qubit pattern be a time-ordered list of $J_n$ reconfigurable or fermionic beam-splitter gates. Each gate joins distinct labels in $V_n$. The undirected graph on $V_n$ formed by all these gate pairs is connected. There are fixed nonnegative integers $c,a$ with $J_n\leq c n^a$ for every $n\geq 2$.
    
    For $1\leq k<n$, the weight-$k$ configurations are $X_{n,k}=\{A\subseteq V_n: |A|=k\}$. If the $j$th gate swaps labels $u_j,v_j$, let $S_{j,n,k}$ be the permutation matrix on $X_{n,k}$ induced by that transposition. The one-gate stochastic matrix is $P_{j,n,k}=(I+S_{j,n,k})/2$, the entrywise square of the corresponding gate matrix at angle $\pi/4$. The full pattern gives $T_{n,k}=P_{J_n,n,k}\cdots P_{1,n,k}$, with the first listed gate acting first. Define the absolute spectral gap $\Delta_{n,k}=1-|\lambda_2(T_{n,k})|$, where the complex eigenvalues are counted with algebraic multiplicity and ordered by decreasing modulus.
