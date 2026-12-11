# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Do shift-and-reverse permutations attain the maximum magnitude of odd-power displacement sums?

## Original statement

    Let $n\ge 2$ be an integer and let $q\ge 3$ be an odd integer. Write $S_n$ for the group of permutations of $\{1,\ldots,n\}$ and define the signed displacement sum by
    
    $$F_{q,n}(\sigma)=\sum_{k=1}^{n}(k-\sigma(k))^q.$$
    
    For each integer $s$ with $1\le s\le\lfloor n/2\rfloor$, define the shift-and-reverse permutation by
    
    $$
    \sigma_{n,s}(k)=
    \begin{cases}
    k+s, & 1\le k\le n-s,\\
    s+1-\bigl(k-(n-s)\bigr), & n-s+1\le k\le n.
    \end{cases}
    $$
    
    Does the following equality hold for every such $n$ and $q$?
    
    $$
    \max_{\sigma\in S_n}\left|F_{q,n}(\sigma)\right|
    =
    \max_{1\le s\le\lfloor n/2\rfloor}\left|F_{q,n}(\sigma_{n,s})\right|.
    $$

## Source or original work

    Jean-Christophe Pain, Maxima of Partial Sums over the Symmetric Group, Integers 26 (2026), A125. This question asks whether the candidate maximum magnitude proposed at the end of Section 3.3 reaches the global maximum magnitude. Section 4 describes the broader goal of a rigorous formula.

## Definitions and assumptions

    The size and exponent range over integers, with $n\ge 2$ and odd $q\ge 3$. The singleton case has score zero and an empty admissible parameter range.
