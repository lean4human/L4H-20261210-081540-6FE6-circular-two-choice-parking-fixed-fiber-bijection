# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    A canonical bijection for circular two-choice parking with fixed increments and vacancy

## Original statement

    Let $n\ge 1$ and let $n$ cars arrive in order at $n+1$ spots arranged clockwise on a circle. Each car $i$ carries an ordered pair $(a_i,b_i)$ of distinct spots. It parks at its anchor $a_i$ if that spot is free. Otherwise it scans clockwise from $b_i$, checking $b_i$ first, and parks at the first free spot. Write $E(A)$ for the unique spot left empty by the preference profile $A=((a_i,b_i))_{i=1}^n$.
    
    Fix a vector $\kappa=(k_1,\ldots,k_n)$ with $1\le k_i\le n$ and a spot $j$. Let $C_\kappa$ consist of the profiles with $b_i=a_i+k_i$ modulo $n+1$ for all $i$. Give a uniform, explicit bijection between $\{A\in C_\kappa:E(A)=j\}$ and the classical parking functions of length $n$. Its inverse should recover each ordered pair in the profile. This gives a bijective proof of the factorization $(n+1)^{n-1}n^n$ for the profiles leaving $j$ empty, with $n^n$ choices of $\kappa$.

## Source or original work

    Asma Recioui, Hacène Belbachir and Abdelhakim Ait-Zai, Circular s-choice parking functions: an exact closed formula via rotational symmetry, arXiv:2609.23607v1 (20 September 2026), §5, Open Problem 1, p. 4. DOI 10.48550/arXiv.2609.23607. [Original paper](https://arxiv.org/pdf/2609.23607v1#page=4)

## Definitions and assumptions

    A classical parking function of length $n$ is a list of $n$ preferences in $\{1,\ldots,n\}$ for which the cars park in order on the linear street, each taking the first free spot at or after its preference. The circular model has $s=2$ and $d=1$, so the clockwise gap from $a_i$ to $b_i$ and the return gap are both positive.
    
    The Lean target fixes the forward map as follows. In the one-choice circular run with anchors $(a_i)$, let $u$ be the vacancy. Rotate each anchor by $j-u$, then read its clockwise displacement from $j$ as the least nonnegative residue modulo $n+1$. The map must produce a classical parking function and be bijective on every specified fiber.
