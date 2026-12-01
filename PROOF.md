# A 16-Colour Upper Bound for Three-Variable Rado Boundedness

This note gives a self-contained mathematical proof of the uniform 16-colour upper bound for non-Rado homogeneous three-variable linear equations formalized in Lean 4 (`v4.35.0`) in this repository. Each result is annotated with its corresponding Lean declaration name in `RadoBoundedness`.

---

## 1. Statement and Context

Let $a = (a_0, a_1, a_2) \in \mathbb{Z}^3$. We say that $a$ satisfies **Rado's condition** (`RadoBoundedness.RadoCondition`) if some nonempty subset $I \subseteq \{0, 1, 2\}$ has $\sum_{i \in I} a_i = 0$. By Rado's regularity theorem (1933), for nonzero coefficients $a_0, a_1, a_2$, the homogeneous equation
$$a_0 x_0 + a_1 x_1 + a_2 x_2 = 0$$
is partition regular over $\mathbb{N}_{>0}$ if and only if $a$ satisfies Rado's condition.

When $a$ fails Rado's condition, let `AvoidsColoring a r` denote the existence of an $r$-colouring $\mathrm{col} : \mathbb{N} \to \{0, \dots, r-1\}$ with no monochromatic positive solution $(x_0, x_1, x_2) \in \mathbb{N}_{>0}^3$, and let
$$\mathrm{minColours}(a) := \inf \{r \in \mathbb{N} : \mathrm{AvoidsColoring}(a, r)\}.$$

**Theorem 1** (*Lean:* `RadoBoundedness.avoidsColoring_sixteen`, `RadoBoundedness.minColours_le_sixteen`).
*For every $a = (a_0, a_1, a_2) \in \mathbb{Z}^3$ failing Rado's condition, there exists a $16$-colouring of $\mathbb{N}$ avoiding monochromatic positive solutions to $a_0 x_0 + a_1 x_1 + a_2 x_2 = 0$. In particular, $\mathrm{minColours}(a) \le 16$.*

Fox and Kleitman (2006, Theorem 2) proved that every nonregular three-variable homogeneous linear equation avoids monochromatic solutions for some $24$-colouring of the positive integers (or even the nonzero rationals), giving $\mathrm{minColours}(a) \le 24$. Ben Green's Open Problem 21 (`Green21.green_21.variants.fox_kleitman_sharp`) asks for the sharp uniform upper bound on $\mathrm{minColours}(a)$ over homogeneous three-variable equations. Chang, De Loera, and Wesley (2022) noted in their introduction that it is not known whether $24$ is best possible, nor whether any nonregular homogeneous three-variable equation is $4$-regular. Theorem 1 reduces this homogeneous upper bound by $8$ colours, and immediately recovers $\mathrm{minColours}(a) \le 24$ (*Lean:* `RadoBoundedness.minColours_le_twentyFour`). Combined with Guy's lower bound $\mathrm{minColours}(1, 2, -5) \ge 4$ (Guy, *Unsolved Problems in Number Theory*, 1994, E14, cited in Fox–Kleitman 2006, p. 2: every $3$-colouring of $\{1, \dots, 45\}$ contains a monochromatic solution to $x + 2y - 5z = 0$; an external literature fact not formalized in Lean here), this narrows the known range for the sharp homogeneous three-variable threshold from $[4, 24]$ to $[4, 16]$. By contrast, Fox–Kleitman's Problem 1 (Section 6.3) concerns the general threshold $k(1, 3) \in [4, 36]$ including inhomogeneous equations (with $36$ from their Theorem 3(1)), whose upper bound $36$ is not changed by our homogeneous result. Note also that our logarithmic colourings in Section 4 colour $\mathbb{N}_{>0}$ rather than $\mathbb{Q} \setminus \{0\}$, matching `Green21.minColours`.

---

## 2. Reduction to Coprime Normalized Triples

Write `AvoidsThree a₁ a₂ a₃ r` for the unpacked form of `AvoidsColoring ![a₁, a₂, a₃] r` (*Lean:* `RadoBoundedness.avoidsColoring_iff_avoidsThree`, `RadoBoundedness.avoidsColoring_of_avoidsThree`). Failure of Rado's condition is equivalent to all seven nonempty subset sums being nonzero (*Lean:* `RadoBoundedness.NonRadoThree`, `RadoBoundedness.nonRadoThree_of_not_radoCondition`):
$$a_1,\, a_2,\, a_3,\, a_1+a_2,\, a_1+a_3,\, a_2+a_3,\, a_1+a_2+a_3 \neq 0.$$

Both `NonRadoThree` and `AvoidsThree` are preserved under:
1. **Nonzero scaling** (*Lean:* `avoidsThree_scale`, `nonRadoThree_of_scale`): dividing $(a_0, a_1, a_2)$ by $g = \gcd(|a_0|, |a_1|, |a_2|) > 0$ (*Lean:* `natAbs_ediv_gcd_coprime`) reduces to $\gcd(|a_1|, |a_2|, |a_3|) = 1$.
2. **Coordinate permutations** (*Lean:* `avoidsThree_swap₁₂`, `avoidsThree_swap₂₃`, `avoidsThree_swap₁₃`, `avoidsThree_sixteen_of_coprime`): sorting by absolute value gives $|a_1| \le |a_2| \le |a_3|$.
3. **Global negation** (*Lean:* `avoidsThree_neg`, `nonRadoThree_neg`, `avoidsThree_sixteen_of_sorted`): negating all three coefficients if $a_1 < 0$ gives $a_1 > 0$.

Setting $u_i := |a_i| > 0$, we have $0 < u_1 \le u_2 \le u_3$, $\gcd(u_1, u_2, u_3) = 1$, and $a_1 = u_1 > 0$. The signs of $a_2, a_3$ yield four regimes (*Lean:* `avoidsThree_sixteen_normalized`):

- **All positive** $(u_1, u_2, u_3)$: $u_1 x + u_2 y + u_3 z > 0$ for all $x, y, z > 0$, so $1$ colour suffices (*Lean:* `avoidsThree_of_pos`, `avoidsThree_mono`).
- **One positive, two negative** $(u_1, -u_2, -u_3)$: $a_1 + a_2 \neq 0$ forces $u_1 < u_2 \le u_3$.
- **Alternating signs** $(u_1, -u_2, u_3)$: $a_1 + a_2 \neq 0$ and $a_2 + a_3 \neq 0$ force $u_1 < u_2 < u_3$.
- **Two positive, one negative** $(u_1, u_2, -u_3)$: $a_2 + a_3 \neq 0$ and $a_1 + a_2 + a_3 \neq 0$ force $u_1 \le u_2 < u_3$ and $u_3 \neq u_1 + u_2$, splitting into the **sub-additive** case ($u_3 < u_1 + u_2$) and the **super-additive** case ($u_1 + u_2 < u_3$).

---

## 3. 3-Fold Circular $p$-adic Colourings

For a prime $p$ and nonzero $a \in \mathbb{Z}$, let $v_p(a)$ denote the $p$-adic valuation of $|a|$ (*Lean:* `RadoBoundedness.vp`).

### 3.1 Graph-colouring primitives and additive packing

Fox and Kleitman (2006) construct $p$-adic colourings as a direct product of a valuation colouring and a $3$-colouring of $(\mathbb{Z}/p^{e+1}\mathbb{Z})^\times$, multiplying the colour count by $3$. Our main $p$-adic improvement replaces this product with an **additive circular packing** of the $\mathrm{Fin}\,3$ Cayley colour into a valuation block colouring modulo $M$.

**Lemma 3.1 (Cayley 3-colouring)** (*Lean:* `RadoBoundedness.cayley_three_coloring`).
*If $G$ is a finite group and $g \in G \setminus \{1\}$, then there exists $C : G \to \{0, 1, 2\}$ such that $C(gu) \neq C(u)$ for every $u \in G$.*

*Proof.* Let $d = \mathrm{ord}(g) \ge 2$. Partition $G$ into left orbits $\{g^j r : 0 \le j < d\}$ of $\langle g \rangle$, and set $C(g^j r) = 2$ if $j = d-1$ and $d$ is odd, and $C(g^j r) = j \bmod 2$ otherwise. $\square$

**Lemma 3.2 (Greedy 4-colouring)** (*Lean:* `RadoBoundedness.diff_graph_four_coloring`).
*For any $d_1, d_2, d_3 \in \mathbb{N}$, there exists $\mathrm{col} : \mathbb{N} \to \mathrm{Fin}\,4$ such that $\mathrm{col}(m) \neq \mathrm{col}(n)$ whenever $m < n$ and $n - m \in \{d_1, d_2, d_3\}$.*

*Proof.* Colour $n = 0, 1, 2, \dots$ greedily; each $n$ has at most $3$ already-coloured neighbours $n - d_1, n - d_2, n - d_3$. $\square$

**Lemma 3.3 (Circular 3-fold modular gap)** (*Lean:* `circular_gap_ne`, `mod_ne_of_between`, `eq_of_add_mod_eq`).
*Let $M \ge 6$, $A > 0$, $B \in \mathbb{N}$ satisfy $3B \le (M - 3)A$, and let $c_1, c_2 \in \{0, 1, 2\}$.*
1. *If $v_1 + A \le v_2 \le v_1 + B$, then $(\lfloor 3v_1 / A \rfloor + c_1) \not\equiv (\lfloor 3v_2 / A \rfloor + c_2) \pmod M$.*
2. *If $v_1 = v_2$ and $(\lfloor 3v_1 / A \rfloor + c_1) \equiv (\lfloor 3v_2 / A \rfloor + c_2) \pmod M$, then $c_1 = c_2$.*

*Proof.* Set $q_i = \lfloor 3v_i / A \rfloor$. For (1), $q_1 A \le 3v_1 < (q_1 + 1)A$ and $3v_1 + 3A \le 3v_2 \le 3v_1 + 3B < (q_1 + 1)A + (M - 3)A = (q_1 + M - 2)A$, so $q_1 + 3 \le q_2 \le q_1 + M - 3$. Since $c_1, c_2 \in \{0, 1, 2\}$, we obtain $1 \le (q_2 + c_2) - (q_1 + c_1) \le M - 1$, ruling out congruence modulo $M$. Part (2) follows from $|c_1 - c_2| \le 2 < M$. $\square$

### 3.2 Three $p$-adic colouring lemmas

For any prime $p$ and $k \in \mathbb{N}$, define the unit part $u_p(n) := (n / p^{v_p(n)}) \bmod p^k \in (\mathbb{Z}/p^k\mathbb{Z})^\times$ for $n > 0$ (*Lean:* `natUnitPart`).

**Proposition 3.4 (Distinct valuations; Fox–Kleitman Lemma 4)** (*Lean:* `RadoBoundedness.avoidsThree_of_distinct_vp`).
*If $p$ is prime and $0 = v_p(a) < v_p(b) < v_p(c)$, then `AvoidsThree a b c 4`.*

*Proof.* Apply Lemma 3.2 with $\{d_1, d_2, d_3\} = \{v_p(b),\, v_p(c),\, v_p(c) - v_p(b)\}$ to obtain $C' : \mathbb{N} \to \mathrm{Fin}\,4$, and set $\mathrm{col}(n) := C'(v_p(n))$. In any monochromatic solution $ax + by + cz = 0$, the valuations $v_p(ax) = v_p(x)$, $v_p(by) = v_p(b) + v_p(y)$, and $v_p(cz) = v_p(c) + v_p(z)$ are pairwise distinct; hence $v_p(ax + by) = \min(v_p(ax), v_p(by)) \neq v_p(cz)$, contradicting $ax + by = -cz$. $\square$

**Proposition 3.5 (Two equal positive valuations; strengthened Lemma 5)** (*Lean:* `RadoBoundedness.avoidsThree_of_two_equal_vp`).
*Let $p$ be prime and $M \ge 6$. If $a, b, c, a+b \neq 0$, $0 = v_p(c) < d := v_p(a) = v_p(b)$, and*
$$3\, v_p(a + b) \le (M - 3)\, d,$$
*then `AvoidsThree a b c M`.*

*Proof.* Let $e := v_p(a + b) - d \ge 0$, $a_0 := a / p^d$, $b_0 := b / p^d$, and $Q := p^{e+1}$. Then $a_0, b_0$ are units modulo $Q$, and $g := -a_0 b_0^{-1} \neq 1$ in $(\mathbb{Z}/Q\mathbb{Z})^\times$ because $p^{e+1} \nmid (a_0 + b_0)$. Let $C_1 : (\mathbb{Z}/Q\mathbb{Z})^\times \to \{0, 1, 2\}$ be a Cayley $3$-colouring for $g$ (Lemma 3.1), and define
$$\mathrm{col}(n) := \bigl(\lfloor 3 v_p(n) / d \rfloor + C_1(u_p(n))\bigr) \bmod M.$$
Suppose $ax + by = -cz$ is a monochromatic positive solution, and write $v_x = v_p(x)$, $v_y = v_p(y)$, $v_z = v_p(z)$. Then $v_p(ax + by) = v_p(-cz) = v_z$.
- If $v_x < v_y$, then $v_z = d + v_x$, so $v_x + d \le v_z \le v_x + v_p(a+b)$, contradicting $\mathrm{col}(x) = \mathrm{col}(z)$ by Lemma 3.3(1) with $A = d$, $B = v_p(a+b)$. Symmetrically if $v_y < v_x$.
- If $v_x = v_y$, then $v_z \ge d + v_x$. If $v_z \le v_x + v_p(a+b)$, Lemma 3.3(1) again contradicts $\mathrm{col}(x) = \mathrm{col}(z)$. Otherwise $v_z \ge v_x + v_p(a+b) + 1 = d + v_x + e + 1$, so $Q \mid (a_0 u_p(x) + b_0 u_p(y))$. Hence $u_p(y) = g \cdot u_p(x)$ in $(\mathbb{Z}/Q\mathbb{Z})^\times$, so $C_1(u_p(y)) \neq C_1(u_p(x))$, contradicting $\mathrm{col}(x) = \mathrm{col}(y)$ via Lemma 3.3(2). $\square$

**Proposition 3.6 (One positive valuation; strengthened Lemma 6)** (*Lean:* `RadoBoundedness.avoidsThree_of_one_pos_vp`).
*Let $p$ be prime and $M \ge 6$. If $a, b, c, a+b \neq 0$, $0 = v_p(a) = v_p(b) < C := v_p(c)$, and*
$$(M - 3)\, v_p(a + b) \le (M - 6)\, C,$$
*then `AvoidsThree a b c M`.*

*Proof.* Set $e := v_p(a + b)$. The hypothesis implies $e < C$, so $A := C - e > 0$ and $3C \le (M - 3)A$. With $Q := p^{e+1}$, $g := -a b^{-1} \neq 1$ in $(\mathbb{Z}/Q\mathbb{Z})^\times$, and $C_1$ from Lemma 3.1, define
$$\mathrm{col}(n) := \bigl(\lfloor 3 v_p(n) / A \rfloor + C_1(u_p(n))\bigr) \bmod M.$$
In a monochromatic solution $ax + by = -cz$, we have $v_p(ax + by) = C + v_z$.
- If $v_x < v_y$, then $v_x = C + v_z$, so $v_z + A \le v_x \le v_z + C$, contradicting $\mathrm{col}(z) = \mathrm{col}(x)$ by Lemma 3.3(1) with $(A, B) = (C - e, C)$. Symmetrically if $v_y < v_x$.
- If $v_x = v_y$, then $v_x \le C + v_z$. If $v_z + A \le v_x$, Lemma 3.3(1) contradicts $\mathrm{col}(z) = \mathrm{col}(x)$. Otherwise $v_x < v_z + C - e$, so $C + v_z \ge v_x + e + 1$, giving $Q \mid (a u_p(x) + b u_p(y))$ and $u_p(y) = g \cdot u_p(x)$, contradicting $\mathrm{col}(x) = \mathrm{col}(y)$ via Lemma 3.3(2). $\square$

### 3.3 Prime-by-prime aggregation at $M = 16$

Suppose $(a_1, a_2, a_3)$ satisfies `NonRadoThree`, $\gcd(|a_1|, |a_2|, |a_3|) = 1$, and $\neg\,\mathrm{AvoidsThree}(a_1, a_2, a_3, 16)$. For each prime $p$, write $e_i := v_p(a_i)$, $s_{ij} := v_p(a_i + a_j)$, and $s_{123} := v_p(a_1 + a_2 + a_3)$. By coprimality, $\min(e_1, e_2, e_3) = 0$. Proposition 3.4 rules out two distinct positive valuations. Thus at each prime $p$:
- If two valuations are equal and positive ($0 = e_k < e_i = e_j$), failure of Proposition 3.5 at $M = 16$ forces $13 e_i < 3 s_{ij}$.
- If one valuation is positive ($0 = e_i = e_j < e_k$), failure of Proposition 3.6 at $M = 16$ forces $10 e_k < 13 s_{ij}$, and since $s_{123} \ge \min(s_{ij}, e_k)$ (*Lean:* `vp_sum_three_ge_of_one_pos`), also $10 e_k \le 13 s_{123}$.

Checking the seven possible valuation patterns verifies three linear inequalities at every prime $p$ (*Lean:* `prime_valuation_bounds_sixteen`):
$$\begin{aligned}
10 e_1 + 10 e_2 + 20 e_3 &\le 20 s_{12} + 7 s_{13} + 7 s_{23} + 6 s_{123}, \\
2 e_1 + 2 e_2 + e_3 &\le s_{12} + s_{13} + s_{23} + 2 s_{123}, \\
13 e_2 + 13 e_3 &\le 3 s_{12} + 3 s_{13} + 6 s_{23} + 14 s_{123}.
\end{aligned}$$
Since all seven subset sums are nonzero, $v_p(X) \le v_p(Y)$ for all primes $p$ implies $X \mid Y$ and hence $X \le Y$. Writing $A_i := |a_i|$, $S_{ij} := |a_i + a_j|$, and $S_{123} := |a_1 + a_2 + a_3|$, we obtain:

**Theorem 3.7 (Three $p$-adic product inequalities)** (*Lean:* `RadoBoundedness.three_inequalities_of_not_avoids_sixteen`).
*If a coprime non-Rado triple $(a_1, a_2, a_3)$ admits no $16$-colouring, then:*
$$\begin{aligned}
A_1^{10} A_2^{10} A_3^{20} &\le S_{12}^{20} S_{13}^{7} S_{23}^{7} S_{123}^{6}, \tag{I} \\
A_1^{2} A_2^{2} A_3 &\le S_{12}\, S_{13}\, S_{23}\, S_{123}^{2}, \tag{II} \\
A_2^{13} A_3^{13} &\le S_{12}^{3} S_{13}^{3} S_{23}^{6} S_{123}^{14}. \tag{III}
\end{aligned}$$

---

## 4. Multi-Scale Logarithmic 16-Colourings

For any real base $R > 1$, define the bucket index $b_R(n) := \lfloor \log_R n \rfloor$ (*Lean:* `RadoBoundedness.logBucket`) and the $16$-colouring $\mathrm{logCol}_{16}(R)(n) := b_R(n) \bmod 16$ (*Lean:* `RadoBoundedness.logCol16`). For positive $x, y$:
- $R^{b_R(n)} \le n < R^{b_R(n)+1}$, so $b_R(x) - b_R(y) \le t \implies x < R^{t+1} y$, and $b_R(x) - b_R(y) \ge t \implies y < R^{1-t} x$ (*Lean:* `ratio_lt_of_bucket_le`, `ratio_gt_of_bucket_ge`, `lt_mul_inv_rpow_of_bucket_ge`).
- If $\mathrm{logCol}_{16}(R)(x) = \mathrm{logCol}_{16}(R)(y)$, then $16 \mid (b_R(x) - b_R(y))$ (*Lean:* `dvd_logBucket_sub`). In particular, $x > R^{16k+1} y$ forces $b_R(x) - b_R(y) \ge 16(k+1)$, and hence $y < R^{1 - 16(k+1)} x$ (*Lean:* `bucket_sub_ge_of_gt`).

To avoid resonant gaps around powers of a fixed base, we choose $R$ adaptively using the following covering lemma:

**Lemma 4.1 (Overlapping-interval covering)** (*Lean:* `exists_covering_step`).
*If $1 < R_1 \le R_2$, $R_1^{s_0 + 16} \le R_2^{s_0}$, and $R_1^{s_0} < B$, then there exists $j \in \mathbb{N}$ such that $R_1^{s_0 + 16j} \le B \le R_2^{s_0 + 16j}$. In particular, $R := B^{1/(s_0 + 16j)}$ satisfies $R \in [R_1, R_2]$ and $R^{s_0 + 16j} = B$.*

*Proof.* Let $j$ be minimal with $B \le R_2^{s_0 + 16j}$. If $j = 0$, $R_1^{s_0} < B$; if $j = j' + 1$, then $R_1^{s_0 + 16(j'+1)} = R_1^{s_0+16}(R_1^{16})^{j'} \le R_2^{s_0}(R_2^{16})^{j'} = R_2^{s_0+16j'} < B$. $\square$

This yields three wide Archimedean $16$-colourable regimes:

### 4.1 One positive, two negative ($a_1 x = a_2 y + a_3 z$)

**Proposition 4.2** (*Lean:* `RadoBoundedness.avoidsThree_arch_one_pos_two_neg`).
*If $a_1, a_2, a_3 > 0$, $a_2 \le a_3$, and $11 a_1 \le 10 a_2$ (i.e., $A := a_2/a_1 \ge 11/10$), then `AvoidsThree a₁ (-a₂) (-a₃) 16`.*

*Proof.* Set $B := a_3/a_1 \ge A$. If $R > 1$ and $k \ge 1$ satisfy $R \le A$, $R^{16(k-1)+1} \le B$, and $A R^{-15} + B R^{1-16k} \le 1$, then $\mathrm{logCol}_{16}(R)$ avoids monochromatic solutions: $x = Ay + Bz$ gives $x > Ry$ and $x > R^{16(k-1)+1} z$, forcing $y < R^{-15} x$ and $z < R^{1-16k} x$, so $x < (A R^{-15} + B R^{1-16k}) x \le x$ (*Lean:* `avoidsThree_one_pos_two_neg_of_params`).

Let $c := 1 - A^{-14} \ge 1 - (11/10)^{-14} \ge 73/100$.
- If $B \le c A^{15}$: take $k = 1$, $R = A$; then $A R^{-15} + B R^{-15} \le A^{-14} + c = 1$.
- Otherwise let $k \ge 2$ be minimal with $B \le c A^{16k-1}$, so $c A^{N-2} < B \le c A^{16k-1}$ where $N := 16(k-1) + 1 \ge 17$.
  - If $A^N \le B$: take $R = A$ (again $A^{-14} + B A^{1-16k} \le A^{-14} + c = 1$).
  - If $B < A^N$: take $R = B^{1/N} \in (1, A]$. Then $A R^{-15} = A B^{-15/N} \le c^{-15/N} A^{-14 + 30/N} \le (73/100)^{-1}(11/10)^{-12}$ and $B R^{1-16k} = B^{-14/N} \le c^{-14/N} A^{-14 + 28/N} \le (73/100)^{-1}(11/10)^{-12}$, and $2 (73/100)^{-1}(11/10)^{-12} \le 1$. $\square$

### 4.2 Two positive, one large negative ($a_1 x + a_2 y = c z$)

**Proposition 4.3** (*Lean:* `RadoBoundedness.avoidsThree_arch_two_pos_large_neg`).
*If $0 < a_1 \le a_2$, $c > 0$, and $7(a_1 + a_2) \le 5c$ (i.e., $D := c/(a_1 + a_2) \ge 7/5$), then `AvoidsThree a₁ a₂ (-c) 16`.*

*Proof.* Set $A := c/a_2 \in (D, 2D]$ and $B := c/a_1$. If $R > 1$ and $k \ge 0$ satisfy $R \le D$, $A \le R^{15}$, $B \le R^{16k+15}$, and (when $k \ge 1$) $R^{16k+1}/B + R/A \le 1$, then $\mathrm{logCol}_{16}(R)$ avoids monochromatic solutions (*Lean:* `avoidsThree_two_pos_large_neg_of_params`): in $z = x/B + y/A$, we have $y < Az \le R^{15} z$, so $b_R(y) \le b_R(z)$ and $y < Rz$. Then $b_R(x) \le b_R(z)$ would give $z < (1/B + 1/A) Rz = (R/D)z \le z$, impossible. Hence $b_R(x) - b_R(z) = 16q$ with $q \ge 1$; since $x < Bz \le R^{16k+15} z$, we must have $q \le k$. This already contradicts $k = 0$, and for $k \ge 1$ gives $x < R^{16k+1} z$ and $z < (R^{16k+1}/B + R/A)z \le z$.

- If $B \le D^{15}$: take $k = 0$, $R = D$ (using $A \le 2D \le D^{15}$ for $D \ge 7/5$).
- If $B > D^{15}$: apply Lemma 4.1 with $s_0 = 31$, $R_1 = D^{15/31}$, $R_2 = D^{3/4}$ ($R_1^{31} = D^{15}$ and $R_1^{47} = D^{705/31} \le D^{93/4} = R_2^{31}$), giving $k = j + 1 \ge 1$, $s = 16k + 15 = 31 + 16j$, and $R = B^{1/s} \in [R_1, R_2]$. Then $R \le R_2 \le D$, $A \le 2D \le D^7 \le D^{225/31} = R_1^{15} \le R^{15}$, and $R^{16k+1}/B + R/A \le R^{-14} + R/D$. Splitting at $R_m := D^{5/8}$:
  - For $R \le R_m$: $R^{-14} \le R_1^{-14} \le (7/5)^{-20/3} < 1/9$ and $R/D \le (7/5)^{-3/8} < 8/9$.
  - For $R \ge R_m$: $R^{-14} \le R_m^{-14} \le (7/5)^{-17/2} < 1/16$ and $R/D \le R_2/D \le (7/5)^{-1/4} < 15/16$. $\square$

### 4.3 Alternating signs ($a_1 x + a_3 z = a_2 y$)

**Proposition 4.4** (*Lean:* `RadoBoundedness.avoidsThree_arch_alternating_signs`).
*If $a_1, a_2, a_3 > 0$, $7 a_1 \le 4 a_2$ ($A := a_2/a_1 \ge 7/4$), and $7 a_2 \le 5 a_3$ ($B := a_3/a_2 \ge 7/5$), then `AvoidsThree a₁ (-a₂) a₃ 16`.*

*Proof.* Rewrite the equation as $y = x/A + Bz$. Two symmetric parameter lemmas (*Lean:* `avoidsThree_alternating_small_lower_ratio_of_params` and `avoidsThree_alternating_small_upper_ratio_of_params`) show that $\mathrm{logCol}_{16}(R)$ succeeds whenever:
- *(Lower-ratio form)* $R > 1$, $k \ge 1$, $A \le R^{15}$, $R^{16(k-1)+1} \le B$, and $R/A + B R^{1-16k} \le 1$; or
- *(Upper-ratio form)* $R > 1$, $k \ge 0$, $R \le B$, $A \le R^{16k+15}$, and $R^{16k+1}/A + B R^{-15} \le 1$.

We split on whether $A \le B$ or $B \le A$:
- **Case $A \le B$** (using $A \ge 7/4$ and the lower-ratio form):
  - If $B \le A^{34/5}$: take $k = 1$, $R = A^{4/5}$. Then $R/A + B R^{-15} \le (7/4)^{-1/5} + (7/4)^{-5} < 9/10 + 1/10 = 1$.
  - If $B > A^{34/5}$: apply Lemma 4.1 with $s_0 = 17$, $R_1 = A^{2/5}$, $R_2 = A^{4/5}$ ($R_1^{17} = A^{34/5}$, $R_1^{33} = A^{66/5} \le A^{68/5} = R_2^{17}$), giving $k = j + 2 \ge 2$, $s = 16(k-1) + 1 = 17 + 16j$, and $R = B^{1/s} \in [R_1, R_2]$. Then $A \le R_1^{15} \le R^{15}$ and $R/A + B R^{1-16k} = R/A + R^{-14} \le (7/4)^{-1/5} + (7/4)^{-5} < 1$.
- **Case $B \le A$** (using $B \ge 7/5$ and the upper-ratio form):
  - If $A \le B^2$: take $k = 0$, $R = B^{1/2}$; then $R/A + B R^{-15} \le (7/5)^{-1/2} + (7/5)^{-6} < 6/7 + 1/7 = 1$.
  - If $B^2 < A \le B^{45/4}$: take $k = 0$, $R = B^{3/4}$; then $R/A + B R^{-15} \le (7/5)^{-5/4} + (7/5)^{-5} < 3/4 + 1/4 = 1$.
  - If $A > B^{45/4}$: apply Lemma 4.1 with $s_0 = 31$, $R_1 = B^{45/124}$, $R_2 = B^{3/4}$ ($R_1^{31} = B^{45/4}$, $R_1^{47} = B^{2115/124} \le B^{93/4} = R_2^{31}$), giving $k = j + 1 \ge 1$, $s = 16k + 15 = 31 + 16j$, and $R = A^{1/s} \in [R_1, R_2]$. Then $R^{16k+1}/A + B R^{-15} = R^{-14} + B R^{-15} \le (7/5)^{-5} + (7/5)^{-4} \le 1$. $\square$

---

## 5. Closing the Remaining Regimes (Pure Integer Contradictions)

For every normalized coprime triple $(a_1, a_2, a_3)$ not covered by Section 2 (all positive) or Section 4 (Propositions 4.2–4.4), suppose for contradiction that no $16$-colouring exists. Then the positive integers $u_i = |a_i|$ and subset-sum magnitudes $S_{ij} = |a_i + a_j|$, $S_{123} = |a_1 + a_2 + a_3|$ satisfy (I), (II), and (III) of Theorem 3.7. Each of the five remaining bounded-ratio regimes contradicts one of these three inequalities directly:

1. **One positive, two negative, small ratio** $(u_1, -u_2, -u_3)$ with $u_1 < u_2 \le u_3$ and $10 u_2 < 11 u_1$ (*Lean:* `contra_one_pos_two_neg_small_ratio`):
   Here $S_{12} = u_2 - u_1$, $S_{13} = u_3 - u_1 \le u_3$, $S_{23} = u_2 + u_3 \le 2u_3$, $S_{123} = u_3 + u_2 - u_1$. From $10 u_2 < 11 u_1$ we get $11 S_{12} \le u_2$ and $10 S_{123} \le 11 u_3$. Multiplying (I) by $11^{20} \cdot 10^{16}$ gives
   $$11^{20} \cdot 10^{16}\, u_1^{10} u_2^{10} u_3^{20} \le 10^{10} (11 S_{12})^{20} S_{13}^7 S_{23}^7 (10 S_{123})^6 \le 2^7 \cdot 11^6 (10 u_2)^{10} u_2^{10} u_3^{20} \le 2^7 \cdot 11^{16}\, u_1^{10} u_2^{10} u_3^{20},$$
   contradicting $2^7 \cdot 11^{16} < 11^{20} \cdot 10^{16}$.

2. **Alternating signs, small upper ratio** $(u_1, -u_2, u_3)$ with $u_1 < u_2 < u_3$ and $5 u_3 \le 7 u_2$ (*Lean:* `contra_alternating_small_upper_ratio`):
   Here $S_{12} = u_2 - u_1 \le u_2$, $S_{13} = u_3 + u_1 \le 2u_3$, $S_{23} = u_3 - u_2$ with $7 S_{23} \le 2u_3$, and $S_{123} = u_3 + u_1 - u_2 \le u_3$. Multiplying (III) by $7^6 \cdot 5^{10}$ gives
   $$7^6 \cdot 5^{10}\, u_2^{13} u_3^{13} \le 5^{10} S_{12}^3 S_{13}^3 (7 S_{23})^6 S_{123}^{14} \le 2^9 (5 u_3)^{10} u_2^3 u_3^{13} \le 2^9 \cdot 7^{10}\, u_2^{13} u_3^{13},$$
   contradicting $2^9 \cdot 7^{10} < 7^6 \cdot 5^{10}$ ($2^9 \cdot 7^4 = 1{,}229{,}312 < 9{,}765{,}625 = 5^{10}$).

3. **Alternating signs, small lower ratio** $(u_1, -u_2, u_3)$ with $u_1 < u_2 < u_3$ and $4 u_2 \le 7 u_1$ (*Lean:* `contra_alternating_small_lower_ratio`):
   Here $S_{12} = u_2 - u_1$ satisfies $7 S_{12} \le 3 u_2$, $S_{13} S_{23} = (u_3 + u_1)(u_3 - u_2) \le u_3^2$, and $S_{123} = u_3 + u_1 - u_2 \le u_3$. Multiplying (I) by $7^{20} \cdot 4^{10}$ gives
   $$7^{20} \cdot 4^{10}\, u_1^{10} u_2^{10} u_3^{20} \le 4^{10} (7 S_{12})^{20} (S_{13} S_{23})^7 S_{123}^6 \le 3^{20} (4 u_2)^{10} u_2^{10} u_3^{20} \le 3^{20} \cdot 7^{10}\, u_1^{10} u_2^{10} u_3^{20},$$
   contradicting $3^{20} \cdot 7^{10} < 7^{20} \cdot 4^{10}$ ($3^{20} < 28^{10}$).

4. **Two positive, sub-additive negative** $(u_1, u_2, -u_3)$ with $u_1 \le u_2 < u_3 < u_1 + u_2$ (*Lean:* `contra_two_pos_subadditive_neg`):
   Here $S_{12} = u_1 + u_2 \le 2 u_2$, $S_{13} = u_3 - u_1$, $S_{23} = u_3 - u_2$, $S_{123} = u_1 + u_2 - u_3$. Since $S_{23} + S_{123} = u_1$ and $S_{13} + S_{123} = u_2$, AM–GM gives $4 S_{23} S_{123} \le u_1^2$ and $4 S_{13} S_{123} \le u_2^2$. Multiplying (II) by $16$ gives
   $$16\, u_1^2 u_2^2 u_3 \le S_{12} (4 S_{23} S_{123})(4 S_{13} S_{123}) \le (2 u_2) u_1^2 u_2^2 \le 2\, u_1^2 u_2^2 u_3,$$
   a contradiction.

5. **Two positive, super-additive negative, small ratio** $(u_1, u_2, -u_3)$ with $u_1 \le u_2$, $u_1 + u_2 < u_3$, and $5 u_3 < 7(u_1 + u_2)$ (*Lean:* `contra_two_pos_superadditive_neg_small_ratio`):
   Here $S_{12} = u_1 + u_2 \le 2 u_2$, $S_{13} = u_3 - u_1 \le u_3$, $S_{23} = u_3 - u_2 \le u_3$, $S_{123} = u_3 - (u_1 + u_2)$. From $5 u_3 < 7(u_1 + u_2) \le 14 u_2$ we get $5 u_3 \le 14 u_2$ and $7 S_{123} \le 2 u_3$. Multiplying (III) by $7^{14} \cdot 5^{10}$ gives
   $$7^{14} \cdot 5^{10}\, u_2^{13} u_3^{13} \le 5^{10} S_{12}^3 S_{13}^3 S_{23}^6 (7 S_{123})^{14} \le 2^{17} (5 u_3)^{10} u_2^3 u_3^{13} \le 2^{17} \cdot 14^{10}\, u_2^{13} u_3^{13},$$
   contradicting $2^{17} \cdot 14^{10} < 7^{14} \cdot 5^{10}$ ($2^{27} < 7^4 \cdot 5^{10}$).

This exhausts all cases and completes the proof of Theorem 1. $\blacksquare$

---

## 6. Cross-Reference Table

| Mathematical Result | Lean File | Declaration (`RadoBoundedness.*`) |
|---|---|---|
| Core definitions & invariance | `RadoBoundedness/Defs.lean` | `RadoCondition`, `AvoidsColoring`, `minColours`, `AvoidsThree`, `NonRadoThree`, `avoidsThree_{neg,scale,swap₁₂,swap₂₃,swap₁₃,of_pos}` |
| Lemma 3.1 (Cayley 3-colouring) | `RadoBoundedness/PadicColoring.lean` | `cayley_three_coloring` |
| Lemma 3.2 (Greedy 4-colouring) | `RadoBoundedness/PadicColoring.lean` | `diff_graph_four_coloring` |
| Lemma 3.3 (Circular modular gap) | `RadoBoundedness/PadicColoring.lean` | `circular_gap_ne`, `mod_ne_of_between`, `eq_of_add_mod_eq` |
| Proposition 3.4 (Distinct $v_p$) | `RadoBoundedness/PadicColoring.lean` | `avoidsThree_of_distinct_vp` |
| Proposition 3.5 (Two equal $v_p$) | `RadoBoundedness/PadicColoring.lean` | `avoidsThree_of_two_equal_vp` |
| Proposition 3.6 (One positive $v_p$) | `RadoBoundedness/PadicColoring.lean` | `avoidsThree_of_one_pos_vp` |
| Theorem 3.7 (Three product inequalities) | `RadoBoundedness/PadicColoring.lean` | `prime_valuation_bounds_sixteen`, `three_inequalities_of_not_avoids_sixteen` |
| Lemma 4.1 (Overlapping-interval cover) | `RadoBoundedness/ArchimedeanColoring.lean` | `exists_covering_step` |
| Proposition 4.2 (1 pos, 2 neg, $A \ge 11/10$) | `RadoBoundedness/ArchimedeanColoring.lean` | `avoidsThree_arch_one_pos_two_neg` |
| Proposition 4.3 (2 pos, 1 neg, $D \ge 7/5$) | `RadoBoundedness/ArchimedeanColoring.lean` | `avoidsThree_arch_two_pos_large_neg` |
| Proposition 4.4 (Alternating, $A \ge 7/4, B \ge 7/5$) | `RadoBoundedness/ArchimedeanColoring.lean` | `avoidsThree_arch_alternating_signs` |
| Section 5 (Five integer contradictions) | `RadoBoundedness/MainBound.lean` | `contra_one_pos_two_neg_small_ratio`, `contra_alternating_small_upper_ratio`, `contra_alternating_small_lower_ratio`, `contra_two_pos_subadditive_neg`, `contra_two_pos_superadditive_neg_small_ratio` |
| Theorem 1 & Corollary ($\le 16$, $\le 24$) | `RadoBoundedness/MainBound.lean` | `avoidsColoring_sixteen`, `minColours_le_sixteen`, `minColours_le_twentyFour` |

---

## 7. References & Verification Note

- J. Fox and D. J. Kleitman, *On Rado's boundedness conjecture*, J. Combin. Theory Ser. A **113** (2006), 84–100. [DOI: 10.1016/j.jcta.2005.07.004](https://doi.org/10.1016/j.jcta.2005.07.004)
- Y. Chang, J. A. De Loera, and W. J. Wesley, *Rado Numbers and SAT Computations*, arXiv:2210.03262 (2022). [arXiv:2210.03262](https://arxiv.org/abs/2210.03262)
- B. Green, *Open Problem 21*, formalized in `google-deepmind/formal-conjectures` (`FormalConjectures/GreensOpenProblems/21.lean`).

**Verification & disclosure.** The complete formalization in `Challenge.lean`, `Solution.lean`, and `RadoBoundedness/*.lean` compiles sorry-free under Lean `v4.35.0` using only the standard axioms (`propext`, `Quot.sound`, `Classical.choice`) and is configured for 6-kernel verification via Palomar Comparator (`comparator.json`). The proof and Lean formalization were developed with AI assistance under human supervision and have been reviewed by automated agents; they have not yet undergone independent human peer review.
