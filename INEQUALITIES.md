# Two elementary arguments for the finite proof

These are the algebraic arguments used in Sections 2 and 3 of the [paper](paper/tree-extrema.pdf). See the [arithmetic checker](ARITHMETIC.md), the [supporting inequalities](lean/README.md) and the [complete finite proof](FINITE-PROOF.md).

## 1. Comparing increments without derivatives

Let $b>0$, $f(t)=t^b$ and $g(t)=f(t+1)-f(t)$. For $e>0$ with $e+1\le D\le 2e$, we claim

$$
g(e)<2g(D).
$$

In the paper $e$ and $D$ are integers. The gap $e+1\le D$ follows from $e<D$ in this setting. To see the claim, put $r=f(D+1)/f(D)>1$. The two comparisons we need are

$$
(e+1)D^2\le e(D+1)^2,\qquad e(D+1)<D^2.
$$

The first follows from $D^2\le 2eD$. The second follows from $e\le D-1$. Raising both comparisons to the power $b$ and dividing by positive quantities gives

$$
f(e+1)\le r^2 f(e),\qquad r f(e)< f(D).
$$

Since $f(e)<f(D)$ as well, we get

$$
g(e)\le (r-1)\big(r f(e)+f(e)\big)<2(r-1)f(D)=2g(D).
$$

The Lean proof clears the denominator $f(D)^2$ and uses the same two comparisons.

**Application to the leaf move.** Write $w=(s+1)^a>0$ for $s\ge 1$. Subtracting $2g(D)-g(e)$ from the lower estimate in Lemma 2.3 leaves

$$
(s-1)\big(f(D+1)-f(e+1)\big)+w\big(f(D)-f(e)\big)>0.
$$

This establishes the sign of the estimate once the tree argument has supplied it.

**Application to sorting positions.** In Theorem 2.4 take $p>q$, $\eta=(2+q)^a-(2+p)^a$ and $a<0$. The change in the advantage of placing the larger group when eccentricity increases from $e$ to $e+1$ equals

$$
(p-q)g(e+1)-\eta g(e).
$$

For integer $e\ge1$, apply the claim with $D=e+1$. Summing the paper's drop bound gives $\eta<(p-q)/4$. The change is therefore positive, yielding the same sorting rule as the one-leaf argument in the paper.

## 2. Balancing two degrees without a convexity theorem

Let $x>0$, $y>x+1$, $a<0$ and write

$$
A=x^a,\qquad B=y^a,\qquad C=(x+1)^a,\qquad E=(y-1)^a.
$$

The product increases before exponentiation because $(x+1)(y-1)-xy=y-x-1>0$. A negative power reverses this inequality, so $AB>CE$. Also $A>C$ and $A>E$. Consequently

$$
A(A+B-C-E)=(A-C)(A-E)+(AB-CE)>0.
$$

Dividing by $A$ proves the transfer inequality. For integer degrees the gap assumption means they differ by at least two. In a marked level the designated degree is excluded from the transfers.

Each transfer reduces the sum of the squared degrees by $2(y-x-1)>0$, so the process terminates. The final multiset of free degrees is determined by their count and sum. Applied to consecutive degrees, the same inequality also shows that successive drops in $d^a$ strictly decrease.
