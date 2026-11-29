# Chromatic Numbers of Diagonal Graphs Without Complete Mappings: Resolving the Dichotomy in Problem 8.3 of Bailey, Cameron, Praeger, and Schneider

**Author:** Linh V. H. Le  
**Date:** November 2026  
**MSC 2020:** 05C15, 20B25, 20D60, 05B15

> **Author & Methodology Note:** The author is not a professional mathematician and used AI-assisted computational search alongside GAP and Lean 4 to obtain these constructions, compiling these working notes (`NOTE.md` / `NOTE.pdf`) around the 49-line formal problem specification in Lean 4 (`BaileyCameron/Statement.lean`) and standalone GAP/Python verifiers. Table 1 in Section 1.2 records the exact boundary between theorems mechanically verified in the Lean 4 kernel (`leanchecker` replayed) and theorems established by written mathematical proofs with standalone finite-certificate scripts.

---

## Abstract

In their study of the geometry of diagonal groups (*Trans. Amer. Math. Soc.* **375**, 2022, 5259–5311, Problem 8.3), Bailey, Cameron, Praeger, and Schneider asked for the chromatic number $\chi(\Gamma_D(T, m))$ of the diagonal graph $\Gamma_D(T, m)$ when $m \ge 2$ is even and the finite group $T$ has no complete mapping—specifically, whether the upper bound $\chi(\Gamma_D(T, m)) \le \chi(\Gamma_D(T, 2))$ of their Theorem 7.5(b) is always attained (as holds for $T = C_2$), or whether it can be strictly improved; in a companion paper (*J. Ramanujan Math. Soc.* **36**, 2021, Section 6), Bailey and Cameron conjectured that equality holds for all even $m$. We resolve the dichotomy of Problem 8.3 in the direction of strict improvement (and refute the even-$m$ equality conjecture). Already for $T = C_4$ ($\chi(\Gamma_D(C_4, 2)) = 6$), an explicit $256$-entry proper $5$-coloring of $\Gamma_D(C_4, 4)$ combined with the homomorphism of Theorem 7.6 and an autotopy parity obstruction on $n$-ary quasigroups of order $4$ yields $\chi(\Gamma_D(C_4, m)) = 5$ for every even $m \ge 4$. More surprisingly, when $4 \mid |T|$ and $T \ncong C_4$, the Hall–Paige obstruction disappears altogether at $m = 4$: we prove the complete classification that for every finite group $T$ and every even $m \ge 4$,
$$\chi(\Gamma_D(T, m)) = |T| \quad \Longleftrightarrow \quad |T| \not\equiv 2 \pmod{4} \;\text{ and }\; T \ncong C_4.$$
When $|T| \equiv 2 \pmod{4}$, a parity-walk invariant forces $\chi(\Gamma_D(T, m)) \ge |T| + 1$ for all even $m \ge 2$; for both groups of order $6$ ($C_6$ and $S_3$), we determine $\chi(\Gamma_D(T, 2)) = 8$ and $\chi(\Gamma_D(T, m)) = 7$ for every even $m \ge 4$, leaving $|T| \equiv 2 \pmod{4}$ with $|T| \ge 10$ as the sole remaining open regime.

---

## 1. Introduction and Main Results

### 1.1 Background and Problem Statement

Let $T$ be a finite group and let $m \ge 2$ be an integer. Following Bailey, Cameron, Praeger, and Schneider [BCPS22, Section 7.1], the **diagonal graph** $\Gamma_D(T, m)$ has vertex set $T^m$, where two distinct $m$-tuples $t = (t_1, \dots, t_m)$ and $s = (s_1, \dots, s_m)$ are adjacent if and only if either:
1. $t$ and $s$ differ in a single coordinate ($t_j = s_j$ for all $j \ne i$, for some $1 \le i \le m$), or
2. $s = (x t_1, \dots, x t_m)$ for some non-identity element $x \in T \setminus \{1\}$.

Equivalently, $\Gamma_D(T, m)$ is the Latin-hypercube / diagonal-semilattice graph whose maximal cliques of size $|T|$ (when $(|T|, m) \ne (2, 2)$) are the **lines** in $m + 1$ directions: the $m$ coordinate-axis families and the left-diagonal cosets $\{ (x t_1, \dots, x t_m) : x \in T \}$. Every edge lies in a unique line, so a coloring of $T^m$ is proper if and only if every line is rainbow, and the clique bound gives $\chi(\Gamma_D(T, m)) \ge |T|$.

A **complete mapping** of $T$ [Pai51, HP55] is a bijection $\varphi : T \to T$ such that $x \mapsto x \varphi(x)$ is also a bijection. By Paige's theorem [Pai51; BCPS22, Section 7.2], $\chi(\Gamma_D(T, 2)) = |T|$ if and only if $T$ admits a complete mapping, and by the Hall–Paige theorem [HP55, Wil09, Eva09, BCCSZ20] a finite group admits a complete mapping if and only if its Sylow $2$-subgroups are trivial or non-cyclic. When $m$ is odd, the alternating-product coloring $(t_1, \dots, t_m) \mapsto t_1 t_2^{-1} t_3 \cdots t_m$ shows $\chi(\Gamma_D(T, m)) = |T|$ for *every* finite group $T$ [BCPS22, Theorem 7.5(a)]. Moreover, the folding map
$$f : T^m \longrightarrow T^{m-2}, \qquad (t_1, t_2, t_3, t_4, \dots, t_m) \longmapsto (t_1 t_2^{-1} t_3, t_4, \dots, t_m)$$
is a graph homomorphism $\Gamma_D(T, m) \to \Gamma_D(T, m - 2)$ for every $m \ge 4$ [BCPS22, Theorem 7.6], whence
$$\chi(\Gamma_D(T, m)) \le \chi(\Gamma_D(T, m - 2)) \le \dots \le \chi(\Gamma_D(T, 2)) \qquad (\text{$m \ge 2$ even})$$
[BCPS22, Theorem 7.5(b)]. For $T = C_2$, $\Gamma_D(C_2, m)$ is the folded $(m + 1)$-cube, and Payan [Pay92] proved that $\chi(\Gamma_D(C_2, m)) = 4 = \chi(\Gamma_D(C_2, 2))$ for every even $m \ge 2$. At $m = 2$, Goddyn, Halasz, and Mahmoodian [GHM19, Hal17] proved that $\chi(\Gamma_D(G, 2)) = |G| + 2$ for every finite abelian group $G$ with a nontrivial cyclic Sylow $2$-subgroup. This motivated Problem 8.3 of [BCPS22, Section 8, p. 5306] and the accompanying conjecture of Bailey and Cameron [BC21, Section 6, p. 360]:

> **Problem 8.3 ([BCPS22]).** *Investigate the chromatic number $\chi(T, m)$ of the diagonal graph $\Gamma_D(T, m)$ if $m$ is even and $T$ has no complete mapping. In particular, either show that the bound in Theorem 7.5(b) is always attained (as we noted, this is true for $T = C_2$) or improve this bound.*

> **Conjecture ([BC21, Section 6]).** *For a finite group $G$ with nontrivial cyclic Sylow $2$-subgroups, the bound $\chi(\Gamma_D(G, m)) \le \chi(\Gamma_D(G, 2))$ ($\le |G| + 2$ when $G$ is abelian) is attained for all even $m$.*

### 1.2 Summary of Results and Formal Verification Scope

We resolve the dichotomy in Problem 8.3 by strictly improving the bound $\chi(\Gamma_D(T, m)) \le \chi(\Gamma_D(T, 2))$ across every tested group $T \ncong C_2$ without a complete mapping, refuting the even-$m$ equality conjecture of [BC21].

1. **Theorem 1.1 (Minimal Counterexample on $C_4$ at $m = 4$, and All Even $m \ge 4$).** *The cyclic group $C_4$ has no complete mapping and satisfies $\chi(\Gamma_D(C_4, 2)) = 6$, whereas $\chi(\Gamma_D(C_4, 4)) = 5$. More generally, $\chi(\Gamma_D(C_4, m)) = 5$ for every even $m \ge 4$.*
2. **Theorem 1.2 (Dimension-Free Obstruction for $|T| \equiv 2 \pmod{4}$ and Exact Values at $|T| = 6$).** *If $|T| \equiv 2 \pmod{4}$, then $\chi(\Gamma_D(T, 2)) \ge |T| + 2$ and $\chi(\Gamma_D(T, m)) \ge |T| + 1$ for every even $m \ge 2$. For both groups of order $6$ ($T = C_6$ and non-abelian $T = S_3$), $\chi(\Gamma_D(T, 2)) = 8$ and $\chi(\Gamma_D(T, m)) = 7$ for every even $m \ge 4$.*
3. **Theorem 1.3 (Clique-Bound Collapse for $4 \mid |T|$, $T \ncong C_4$).** *Let $T$ be a finite group whose Sylow $2$-subgroups are cyclic of order $2^k \ge 4$, with $T \ncong C_4$ (so either $k = 2$ and $|T| \ge 12$, or $k \ge 3$). Although $T$ has no complete mapping and $\chi(\Gamma_D(T, 2)) > |T|$, one has $\chi(\Gamma_D(T, m)) = |T|$ for every integer $m \ge 3$ (both odd and even).*
4. **Theorem 1.4 (Characterization of Clique-Bound Attainment for Even $m \ge 4$).** *For every finite group $T$ and every even integer $m \ge 4$,*
   $$\chi(\Gamma_D(T, m)) = |T| \quad \Longleftrightarrow \quad |T| \not\equiv 2 \pmod{4} \;\text{ and }\; T \ncong C_4.$$

In particular, whenever $T$ has no complete mapping and $4 \mid |T|$, the bound of [BCPS22, Theorem 7.5(b)] is **never** attained for any even $m \ge 4$: the chromatic number drops from $\chi(\Gamma_D(T, 2)) \ge |T| + 1$ (equal to $|T| + 2$ for abelian $T$ [GHM19]) all the way to $|T|$ (or to $5 < 6$ when $T = C_4$). When $|T| \equiv 2 \pmod{4}$, equality holds at $T = C_2$ ($4 = 4$) and fails at $T = C_6, S_3$ ($7 < 8$); whether $\chi(\Gamma_D(T, m)) = |T| + 1$ holds for all even $m \ge 4$ when $|T| \equiv 2 \pmod{4}$ and $|T| \ge 10$ (beginning with $C_{10}$ and $D_{10}$) remains open.

To avoid any ambiguity between machine-checked formal proofs and human-written mathematical arguments, Table 1 lists the exact verification status of each result. Every Lean 4 file compiles against the shared definitions in `BaileyCameron/Statement.lean` (`leanprover/lean4:v4.33.1`, Mathlib `v4.33.1`), uses only the standard axioms `{propext, Classical.choice, Quot.sound}` (zero `sorry`, zero `native_decide`), and passes standalone C++ kernel replay via `leanchecker`.

| Result | Mathematical Statement | Lean 4 + `leanchecker` | Written Proof / Script |
| :--- | :--- | :--- | :--- |
| **Spec Anchors** | [BCPS22] Thms 7.5(a,b), 7.6, Paige ($\Rightarrow$), $C_2$, $C_3$, $\chi(C_4,2)=6$ | **Yes** (`SpecSanity.lean`) | Secs. 1–2; `verify_full.py` |
| **Dichotomy Target** | $\neg\mathrm{BoundAlwaysAttained}$ via $T = C_4, m = 4$ ($5 < 6$) | **Yes** (`Proof.lean`) | Sec. 2; GAP & Python |
| **$C_4$ Upper & $m=4$** | $\chi(C_4, m) \le 5$ (even $m \ge 4$) and $\chi(C_4, 4) = 5$ | **Yes** (`AllEven`, `ExactChi5`) | Secs. 2–3 (Clebsch proof) |
| **$C_4$ Lower ($m \ge 6$)** | $\chi(C_4, m) \ge 5$ for all even $m \ge 6$ | **No** (hand proof) | Sec. 4 ([KP09] parity) |
| **$|T| \equiv 2\;(4)$ & $|T|=6$** | $\chi(T, m) \ge |T|+1$ (even $m$); $\chi(C_6, m) = \chi(S_3, m) = 7$ ($m \ge 4$) | **Yes** (`AllEven`, `CompleteTheory`) | Sec. 5; `verify_full.py` |
| **$\mathrm{Syl}_2(T) \cong C_8$** | $\chi(C_8, 2) = 10$ and $\chi(T, m) = |T|$ for all $m \ge 3$ when $\mathrm{Syl}_2(T) \cong C_8$ | **Yes** (`CompleteTheory`) | Sec. 6.1; `verify_diagonal.py` |
| **$P \cong C_4,\; T \ncong C_4$** | $\chi(T, m) = |T|$ for $m \ge 3$ ($C_{12}$ in Lean; general $K \rtimes C_4$ by hand) | **$C_{12}$ Yes** (`CompleteTheory`) | Sec. 6.2 ($q=3,5$ lift) |
| **$P \cong C_{2^k}$ ($k \ge 4$)** | $\chi(T, m) = |T|$ for all $m \ge 3$ via $\mathbb{Z}_n \to \mathbb{Z}_{2n}$ doubling | **No** (hand proof) | Sec. 6.3 ($S_8 \to S_{16} \to \dots$) |

---

## 2. Sum Invariant at $m = 2$ and Explicit $5$-Coloring of $\Gamma_D(C_4, 4)$

Write $C_4 = \mathbb{Z}_4 = \{0, 1, 2, 3\}$ additively, and put $g := 0 + 1 + 2 + 3 \equiv 2 \not\equiv 0 \pmod{4}$.

**Lemma 2.1 ($C_4$ has no complete mapping, and $\alpha(\Gamma_D(C_4, 2)) = 3$).**

1. *If $\varphi : \mathbb{Z}_4 \to \mathbb{Z}_4$ and $\psi(x) = x + \varphi(x)$ were both bijections, summing over $x \in \mathbb{Z}_4$ would give $g = \sum_x \psi(x) = \sum_x x + \sum_x \varphi(x) = g + g \equiv 0 \pmod{4}$, contradicting $g = 2$.*
2. *Let $S \subseteq \mathbb{Z}_4^2$ be an independent set in $\Gamma_D(C_4, 2)$. Distinct vertices $(t_1, t_2), (s_1, s_2) \in S$ cannot agree in coordinate $1$, cannot agree in coordinate $2$, and cannot satisfy $t_2 - t_1 = s_2 - s_1$ (otherwise $s = (x + t_1, x + t_2)$ with $x = s_1 - t_1 \ne 0$). Thus $(t_1, t_2) \mapsto t_1$, $t_2$, and $t_2 - t_1$ are injective on $S$. If $|S| \ge 4$, then $|S| = 4$ and all three maps are bijections $S \to \mathbb{Z}_4$, forcing $g = \sum_{t \in S} (t_2 - t_1) = g - g = 0$, a contradiction. Hence $\alpha(\Gamma_D(C_4, 2)) \le 3$ (attained by $\{(0,0), (1,2), (2,1)\}$).*

*(The same argument applies verbatim to any finite group $T$ admitting a homomorphism $\rho : T \to A$ into an abelian group $A$ with $\prod_{x \in T} \rho(x) \ne 1$, giving $\alpha(\Gamma_D(T, 2)) \le |T| - 1$ and hence $\chi(\Gamma_D(T, 2)) \ge \lceil |T|^2 / (|T| - 1) \rceil = |T| + 2$ whenever $|T| \ge 3$; this is formalized as `not_colorable_card_add_one_m2_of_prod_hom_ne_one` in `CompleteTheory.lean`.)*

**Corollary 2.2.** *$\chi(\Gamma_D(C_4, 2)) = 6$.*

*Proof.* By Lemma 2.1(2), a $5$-coloring of the $16$ vertices of $\Gamma_D(C_4, 2)$ is impossible since $5 \cdot 3 < 16$. An explicit proper $6$-coloring on $\mathbb{Z}_4^2$ (rows $t_1 = 0,1,2,3$, columns $t_2 = 0,1,2,3$) is given by $(4,0,5,1;\; 0,1,4,2;\; 1,5,2,3;\; 2,4,3,0)$, in which every row, column, and diagonal $t_2 - t_1 = \text{const}$ is rainbow. (Indeed, $\Gamma_D(C_4, 2)$ is the complement of the $(16, 6, 2, 2)$ Shrikhande graph [BCPS22, p. 5306].) $\square$

**Lemma 2.3 (Proper $5$-coloring of $\Gamma_D(C_4, 4)$).** *The function $c : \mathbb{Z}_4^4 \to \{0, 1, 2, 3, 4\}$ given by the $16 \times 16$ table below (rows $(t_1, t_2)$ and columns $(t_3, t_4)$ in lexicographic order $00, 01, \dots, 33$) is a proper $5$-coloring of $\Gamma_D(C_4, 4)$:*

```text
(t1,t2) | 00 01 02 03  10 11 12 13  20 21 22 23  30 31 32 33
--------+---------------------------------------------------
 (0,0)  |  0  3  4  2   3  1  2  0   4  2  0  3   2  0  3  1
 (0,1)  |  3  2  1  4   2  0  4  1   1  4  3  2   4  1  2  0
 (0,2)  |  4  1  3  0   1  3  0  2   3  0  4  1   0  2  1  3
 (0,3)  |  2  4  0  1   4  2  1  3   0  1  2  4   1  3  4  2
 (1,0)  |  3  4  1  0   4  3  0  2   1  0  3  4   0  2  4  3
 (1,1)  |  4  0  2  1   0  2  1  3   2  1  4  0   1  3  0  2
 (1,2)  |  2  3  0  4   3  1  4  0   0  4  2  3   4  0  3  1
 (1,3)  |  1  2  4  3   2  0  3  1   4  3  1  2   3  1  2  0
 (2,0)  |  1  2  0  4   2  0  3  1   0  4  1  2   3  1  2  0
 (2,1)  |  0  1  4  3   3  4  2  0   4  3  0  1   2  0  3  4
 (2,2)  |  3  4  2  1   0  2  1  3   2  1  3  4   1  3  0  2
 (2,3)  |  4  0  3  2   1  3  0  4   3  2  4  0   0  4  1  3
 (3,0)  |  4  1  2  3   0  2  1  4   2  3  4  1   1  4  0  2
 (3,1)  |  2  4  3  0   1  3  0  2   3  0  2  4   0  2  1  3
 (3,2)  |  1  0  4  2   2  4  3  1   4  2  1  0   3  1  2  4
 (3,3)  |  0  3  1  4   3  1  2  0   1  4  0  3   2  0  3  1
```

*Proof.* Each of the $256$ vertices in $\mathbb{Z}_4^4$ has $4 \cdot 3 = 12$ coordinate-change neighbors and $3$ diagonal-shift neighbors $t + (x, x, x, x)$ ($x \in \{1, 2, 3\}$), giving $1{,}920$ undirected edges ($320$ lines of size $4$). Direct inspection (mechanically checked by the Lean kernel in `BaileyCameron/Proof.lean` and by the $8$-line GAP script `platter/verify_gap.g`) shows that all $320$ lines are rainbow. The five color classes have cardinalities $(52, 52, 52, 52, 48)$, and $c$ is invariant under translation by $(0, 0, 2, 2)$. $\square$

Combining Lemma 2.1(1), Corollary 2.2, and Lemma 2.3 yields $\chi(\Gamma_D(C_4, 4)) \le 5 < 6 = \chi(\Gamma_D(C_4, 2))$, proving `bound_not_always_attained` (`BaileyCameron/Proof.lean`). Pulling back $c$ along the iterated folding homomorphism $f : \Gamma_D(T, m) \to \Gamma_D(T, m - 2)$ of [BCPS22, Theorem 7.6] (`foldHom` in `BaileyCameron/AllEven.lean`) immediately gives $\chi(\Gamma_D(C_4, m)) \le 5 < 6 = \chi(\Gamma_D(C_4, 2))$ for **every** even $m \ge 4$.

---

## 3. Exact Value $\chi(\Gamma_D(C_4, 4)) = 5$ via the Clebsch Graph

Call a subset $S \subseteq T^m$ **perfect** if it intersects every line of $\Gamma_D(T, m)$ in a single vertex. Because every line is a $|T|$-clique, the color classes of a proper $|T|$-coloring are perfect sets; conversely, we record a basic equivalence used throughout Sections 5–6:

**Lemma 3.1 (Perfect sets and $|T|$-colorings).** *For any finite group $T$ and $m \ge 1$, $\chi(\Gamma_D(T, m)) = |T|$ if and only if $\Gamma_D(T, m)$ admits a perfect set $S \subseteq T^m$.*

*Proof.* Necessity is immediate. Conversely, if $S \subseteq T^m$ is perfect, put $S_y := \{(t_1 y, t_2, \dots, t_m) : t \in S\}$ for $y \in T$. Right multiplication of the first coordinate by $y$ commutes with changing any single coordinate and with left-multiplying all coordinates by $x \in T$, so it permutes the lines of $\Gamma_D(T, m)$; hence each $S_y$ is perfect and therefore independent. For every $t \in T^m$, the direction-$1$ line through $t$ meets $S$ in a unique vertex $(t_1 y^{-1}, t_2, \dots, t_m)$, so $t$ lies in $S_y$ for a unique $y \in T$. Thus $\{S_y\}_{y \in T}$ is a proper $|T|$-coloring. $\square$

**Proposition 3.2.** *$\Gamma_D(C_4, 4)$ has no perfect set, hence is not $4$-colorable, and $\chi(\Gamma_D(C_4, 4)) = 5$.*

*Proof.* (In `BaileyCameron/ExactChi5.lean`, `not_c4_four_colorable_four` is also proved in Lean via a kernel-checked exact-cover refutation tree; we give an elementary self-contained proof.) Write $G = \mathbb{Z}_4^4$, let $\varepsilon_1, \dots, \varepsilon_4$ be the standard unit vectors, and put $\varepsilon_5 = (1, 1, 1, 1)$. Using the same symbols for their images in $\mathbb{Z}_2^4$, we have $\varepsilon_1 + \dots + \varepsilon_5 = 0$ in $\mathbb{Z}_2^4$, and any four of $\{\varepsilon_1, \dots, \varepsilon_5\}$ form a basis of $\mathbb{Z}_2^4$. Every $t \in \mathbb{Z}_4^4$ decomposes uniquely as $t = p + 2h$ with $p \in \{0, 1\}^4$ and $h \in \mathbb{Z}_2^4$; write $t = [p, h]$ and $S_p := \{h \in \mathbb{Z}_2^4 : [p, h] \in S\}$ for a putative perfect set $S \subseteq G$.

For $1 \le i \le 4$, the direction-$i$ line through $[p, h]$ is $\{[p, h], [p, h + \varepsilon_i], [p + \varepsilon_i, h], [p + \varepsilon_i, h + \varepsilon_i]\}$ (with $p + \varepsilon_i$ reduced in $\{0, 1\}^4$). For $i = 5$, since $p + (1,1,1,1) = (p + \varepsilon_5) + 2p$ in $\mathbb{Z}_4^4$, the diagonal line is $\{[p, h], [p, h + \varepsilon_5], [p + \varepsilon_5, h + p], [p + \varepsilon_5, h + p + \varepsilon_5]\}$. Writing $\pi_i : \mathbb{Z}_2^4 \to Q_i := \mathbb{Z}_2^4 / \langle \varepsilon_i \rangle$ ($|Q_i| = 8$) and $\tau_i(p) = 0$ ($i \le 4$), $\tau_5(p) = p$, $S$ is perfect if and only if for every $p \in \mathbb{Z}_2^4$ and $1 \le i \le 5$:
$$(\star) \qquad \pi_i \text{ is injective on } S_p \text{ and } S_{p + \varepsilon_i}, \quad\text{and}\quad \pi_i(S_{p + \varepsilon_i}) = \bigl(Q_i \setminus \pi_i(S_p)\bigr) + \pi_i(\tau_i(p)).$$

1. *Fiber size $|S_p| = 4$.* By $(\star)$, $|S_p| + |S_{p + \varepsilon_i}| = 8$. Walking around the $5$-cycle $\varepsilon_1, \dots, \varepsilon_5$ (since $\sum_{i=1}^5 \varepsilon_i = 0$ has odd length $5$) gives $|S_p| = 8 - |S_p|$, so $|S_p| = 4$ for all $p$.
2. *Independent $4$-sets in the Clebsch graph.* Injectivity of $\pi_i$ for $1 \le i \le 5$ means each $S_p$ is an independent $4$-set of the folded $5$-cube $\mathrm{Cay}(\mathbb{Z}_2^4, \{\varepsilon_1, \dots, \varepsilon_5\})$ (the Clebsch graph). Identifying $\mathbb{Z}_2^4$ with the even-weight subspace of $\mathbb{Z}_2^5$ via $\varepsilon_i \mapsto \mathbf{1} + e_i$, adjacency is Hamming distance $4$, so an independent $4$-set consists of four even-weight vectors pairwise at Hamming distance $2$. Translating one vector to $0$, the other three are $2$-subsets of $\{1, \dots, 5\}$ pairwise intersecting in $1$ element—hence either a **star** (type $A_j(v) = v + \{\varepsilon_a : a \ne j\}$, element sum $\varepsilon_j$) or a **triangle** (type $B_T(v) = v + W_T$ with $W_T = \{0, \varepsilon_a + \varepsilon_b, \varepsilon_a + \varepsilon_c, \varepsilon_b + \varepsilon_c\}$ for $|T| = 3$, element sum $0$).
3. *Uniform type across $p$.* Let $\sigma(p) := \sum_{h \in S_p} h \in \{0, \varepsilon_1, \dots, \varepsilon_5\}$. Summing $(\star)$ in $Q_i \cong \mathbb{Z}_2^3$ (whose total sum is $0$, and $4\tau_i(p) = 0$) gives $\pi_i(\sigma(p + \varepsilon_i)) = \pi_i(\sigma(p))$, so $\sigma(p + \varepsilon_i) - \sigma(p) \in \{0, \varepsilon_i\}$. If $\sigma(p) = \varepsilon_j$ for some $p$, then for every $i \ne j$, $\varepsilon_j + \varepsilon_i \notin \{0, \varepsilon_1, \dots, \varepsilon_5\}$ forces $\sigma(p + \varepsilon_i) = \varepsilon_j$; since $\{\varepsilon_i : i \ne j\}$ spans $\mathbb{Z}_2^4$, $\sigma \equiv \varepsilon_j$ everywhere. Note also that $S_5$ acts on $\mathbb{Z}_4^5 / \langle (1,\dots,1) \rangle \cong G$ permuting the five line directions and types.
4. *Eliminating type $A$.* By $S_5$-symmetry assume $\sigma \equiv \varepsilon_5$, so $S_p = v_p + \{\varepsilon_1, \varepsilon_2, \varepsilon_3, \varepsilon_4\}$. For $i \le 4$, $\pi_i(S_p)$ is a Hamming $1$-ball in $Q_i \cong \mathbb{Z}_2^3$, whose complement is the $1$-ball centered at $\pi_i(v_p + \varepsilon_5)$, forcing $v_{p + \varepsilon_i} = v_p + \varepsilon_5 + c_i(p)\varepsilon_i$. Commutativity of $+ \varepsilon_i$ and $+ \varepsilon_k$ ($k \ne i$) together with involution along $+ \varepsilon_i$ forces each $c_i$ to be constant, so $v_{p + \varepsilon_5} = v_p + c$ with $c = (c_1, c_2, c_3, c_4)$. At $i = 5$, $\pi_5(S_p)$ and its complement are the odd- and even-weight cosets relative to $\pi_5(v_p)$, so $(\star)$ requires $v_{p + \varepsilon_5} + v_p + p = c + p$ to have odd weight for *all* $p \in \mathbb{Z}_2^4$, failing at $p = c$.
5. *Eliminating type $B$.* Now every $S_p = v_p + W_{T(p)}$. Since $\pi_i(S_p)$ is an affine hyperplane of $Q_i$, $(\star)$ forces $W_{T(p + \varepsilon_i)} + \langle \varepsilon_i \rangle = W_{T(p)} + \langle \varepsilon_i \rangle$ and $v_{p + \varepsilon_i} + \tau_i(p) \notin v_p + W_{T(p)} + \langle \varepsilon_i \rangle$. Distinctness of the projected hyperplanes implies $T(p)$ is constant; by $S_5$-symmetry let $T = \{1, 2, 3\}$, so $W_T = \{h : h_1 + h_2 + h_3 = 0, h_4 = 0\}$. Setting $(x(p), y(p)) := (v_{p,1} + v_{p,2} + v_{p,3}, v_{p,4}) \in \mathbb{Z}_2^2$, the complement conditions read $y(p + \varepsilon_i) = y(p) + 1$ ($i = 1, 2, 3$), $x(p + \varepsilon_4) = x(p) + 1$, and $x(p + \varepsilon_5) + y(p + \varepsilon_5) = x(p) + y(p) + 1 + \sum_{r=1}^4 p_r$. Using $\varepsilon_5 = \varepsilon_1 + \varepsilon_2 + \varepsilon_3 + \varepsilon_4$ gives
   $$\bigl[x(p + \varepsilon_1 + \varepsilon_2 + \varepsilon_3) + x(p)\bigr] + \bigl[y(p + \varepsilon_4) + y(p)\bigr] = 1 + p_1 + p_2 + p_3 + p_4.$$
   Replacing $p$ by $p + \varepsilon_4$ leaves both bracketed expressions invariant (the first flips $x$ in both summands; the second swaps its two summands) while flipping the right-hand side by $1$, a contradiction. $\square$

---

## 4. All Even $m \ge 4$ on $C_4$ via Autotopies of Order-$4$ Quasigroups

To establish $\chi(\Gamma_D(C_4, m)) = 5$ for *every* even $m \ge 4$ (Theorem 1.1), it remains to prove that $\Gamma_D(C_4, m)$ has no perfect set when $m \ge 2$ is even.

An **MDS code of order $4$ and length $N \ge 1$** is a subset $M \subseteq X_1 \times \dots \times X_N$ ($|X_i| = 4$) meeting every axis-parallel line in exactly one point; for $N \ge 2$, these are the graphs of $(N - 1)$-ary quasigroups of order $4$. An **autotopy** of $M$ is a tuple $\pi = (\pi_1, \dots, \pi_N) \in \prod_{i=1}^N \mathrm{Sym}(X_i)$ satisfying $\pi(M) = M$ (for general cycle-structure and enumeration results on autotopies and transversals of Latin squares and order-$4$ multiary quasigroups, see [SVW12, Tar18, GKP20]).

**Lemma 4.1 ($4$-cycle parity for order-$4$ MDS codes).** *For every autotopy $\pi = (\pi_1, \dots, \pi_N)$ of an MDS code $M$ of order $4$ and length $N \ge 1$, the number of coordinates $i \in \{1, \dots, N\}$ such that $\pi_i$ is a $4$-cycle is even.*

*Proof.* We induct on $N$. For $N = 1$, $|M| = 1$ forces $\pi_1$ to have a fixed point ($0$ four-cycles); for $N = 2$, $M$ is the graph of a bijection $\theta$ and $\pi_2 = \theta \pi_1 \theta^{-1}$ ($0$ or $2$ four-cycles). For $N \ge 3$, by Theorem 1 of Krotov and Potapov [KP09], every $(N - 1)$-ary quasigroup of order $4$ is either **permutably reducible** or **semilinear**:

* *Case 1 (Permutably reducible).* There exist a partition $\{1, \dots, N\} = A \sqcup B$ with $|A|, |B| \ge 2$, a $4$-element set $Y$, and maps $f : X_A \to Y$, $g : X_B \to Y$ whose graphs $M_f \subseteq X_A \times Y$ and $M_g \subseteq X_B \times Y$ are MDS codes, such that $M = \{x : f(x_A) = g(x_B)\} = \bigsqcup_{u \in Y} f^{-1}(u) \times g^{-1}(u)$. Since $\pi(M) = M$ and each fiber is nonempty, for $x_A \in f^{-1}(u)$ and $x_B \in g^{-1}(u)$ the common value $f(\pi_A x_A) = g(\pi_B x_B)$ depends only on $u$; calling it $\pi_Y(u)$ defines a bijection $\pi_Y \in \mathrm{Sym}(Y)$ making $(\pi_A, \pi_Y)$ and $(\pi_B, \pi_Y)$ autotopies of $M_f$ and $M_g$ (lengths $|A| + 1, |B| + 1 < N$). By the induction hypothesis, both have an even number of $4$-cycles; adding modulo $2$ cancels the contribution of $\pi_Y$, so $\pi = (\pi_A, \pi_B)$ has an even number of $4$-cycles.
* *Case 2 (Semilinear).* There exist balanced maps $\chi_i : X_i \to \mathbb{Z}_2$ ($|\chi_i^{-1}(0)| = |\chi_i^{-1}(1)| = 2$) and $\kappa \in \mathbb{Z}_2$ with $M \subseteq \{\sum_{i=1}^N \chi_i(x_i) = \kappa\}$. Since $\pi^{-1}(M) = M$, the functions $\omega_i := \chi_i + \chi_i \circ \pi_i^{-1}$ satisfy $\sum_{i=1}^N \omega_i(x_i) = 0$ on $M$, and each $\omega_i$ is either constant or balanced. Let $J := \{i : \omega_i \text{ is balanced}\}$. If $\emptyset \ne J \ne \{1, \dots, N\}$, picking $j \notin J$ and using that $M$ projects bijectively onto $\prod_{i \ne j} X_i$ makes $\sum_{i \in J} \omega_i(x_i)$ non-constant on $M$, impossible.
  - If $J = \emptyset$, each $\pi_i$ preserves the pair-partition of $\chi_i$. Choosing balanced $\eta_i : X_i \to \mathbb{Z}_2$ transverse to $\chi_i$ identifies $X_i \cong \mathbb{Z}_2^2$ via $(a_i, e_i) = (\chi_i, \eta_i)$, under which $\pi_i(a_i, e_i) = (a_i + s_i, e_i + t_i + u_i a_i)$ ($\omega_i \equiv s_i$, $\sum_i s_i = 0$), and $\pi_i^2(a_i, e_i) = (a_i, e_i + u_i s_i)$ so $\pi_i$ is a $4$-cycle iff $u_i s_i = 1$. On each $\chi$-box $\{a\} \times \mathbb{Z}_2^N$ ($\sum_i a_i = \kappa$), $M$ meets every hypercube edge once and hence has the form $\sum_i e_i = \mu(a)$. Invariance gives $\mu(a + s) = \mu(a) + \sum_i t_i + \sum_i u_i a_i$; iterating twice gives $\mu(a) = \mu(a + 2s) = \mu(a) + \sum_i u_i s_i$, so $\sum_{i=1}^N u_i s_i = 0$ in $\mathbb{Z}_2$.
  - If $J = \{1, \dots, N\}$, then $(\chi_i, \omega_i) : X_i \to \mathbb{Z}_2^2$ is a bijection and cardinality ($|M| = 4^{N-1}$) forces $M = \{x \in (\mathbb{Z}_2^2)^N : \sum_i x_i = (\kappa, 0)\}$. Writing $\pi_i(x) = A_i x + c_i \in \mathrm{AGL}(2, 2)$, invariance forces $A_1 = \dots = A_N =: A$ and $\sum_i c_i = (A + I)(\kappa, 0)$. If $A$ has order $1$ or $3$, no $\pi_i$ is a $4$-cycle; if $A$ has order $2$, then $K := \ker(A + I) = \mathrm{im}(A + I)$ has order $2$, $\pi_i$ is a $4$-cycle iff $c_i \notin K$, and $\sum_i c_i \in K$ forces an even number of $c_i \notin K$. $\square$

**Proof of Theorem 1.1.** If $S \subseteq \mathbb{Z}_4^m$ were a perfect set of $\Gamma_D(C_4, m)$, then $M := \{x \in \mathbb{Z}_4^{m+1} : (x_1 - x_{m+1}, \dots, x_m - x_{m+1}) \in S\}$ would be an MDS code of order $4$ and length $N = m + 1$ admitting the autotopy $(+1, \dots, +1)$, all $m + 1$ of whose components are $4$-cycles; by Lemma 4.1, $m + 1$ is even, so $m$ cannot be even. Thus $\chi(\Gamma_D(C_4, m)) \ge 5$ for all even $m \ge 2$, and Lemma 2.3 with [BCPS22, Theorem 7.6] gives $\chi(\Gamma_D(C_4, m)) = 5$ for all even $m \ge 4$. *(Compare Krebs and Sankar [KS24], who proved that no Cayley graph on an abelian group of exponent dividing $4$ is $3$-chromatic.)* $\square$

---

## 5. Groups of Order $|T| \equiv 2 \pmod{4}$ and Exact Values on $C_6$ and $S_3$

**Proposition 5.1 (`not_colorable_card_of_two_mul_odd` in `BaileyCameron/AllEven.lean`).** *Let $T$ be a finite group of order $2k$ with $k$ odd, and let $m \ge 2$ be even. Then $\Gamma_D(T, m)$ has no perfect set, so $\chi(\Gamma_D(T, m)) \ge |T| + 1$; moreover, $\chi(\Gamma_D(T, 2)) \ge |T| + 2$.*

*Proof.* By Cauchy's theorem, $T$ contains an involution $z$, which acts on $T$ by left multiplication as $k$ disjoint transpositions—an odd permutation. Composing the left regular representation with the sign homomorphism yields an index-$2$ normal subgroup $K \triangleleft T$ and a homomorphism $\phi : T \to \mathbb{Z}_2$ with kernel $K$. For a putative perfect set $S \subseteq T^m$ and $p \in \mathbb{Z}_2^m$, let $s_p := |\{t \in S : (\phi(t_1), \dots, \phi(t_m)) = p\}|$. For $1 \le i \le m$ put $\varepsilon_i = e_i$, and put $\varepsilon_{m+1} = (1, \dots, 1) \in \mathbb{Z}_2^m$. The $k^{m-1}$ lines of direction $i$ meeting pattern $p$ partition the vertices of patterns $p$ and $p + \varepsilon_i$, and each contains one vertex of $S$, so $s_p + s_{p + \varepsilon_i} = k^{m-1}$. Walking around $\varepsilon_1, \dots, \varepsilon_m, \varepsilon_{m+1}$ (length $m + 1$, which is odd since $m$ is even, with sum $0$ in $\mathbb{Z}_2^m$) yields $s_p = k^{m-1} - s_p$, contradicting that $k^{m-1}$ is odd. At $m = 2$, $\prod_{x \in T} (-1)^{\phi(x)} = (-1)^k = -1$ gives $\chi(\Gamma_D(T, 2)) \ge |T| + 2$ by the remark after Lemma 2.1 (when $k = 1$, $\Gamma_D(C_2, 2) = K_4$ also has $\chi = 4 = |C_2| + 2$). $\square$

**Proof of Theorem 1.2 ($C_6$ and $S_3$).** Both $C_6$ and $S_3$ have order $6 = 2 \cdot 3$, so Proposition 5.1 gives $\chi(\Gamma_D(T, 2)) \ge 8$ and $\chi(\Gamma_D(T, m)) \ge 7$ for all even $m \ge 2$. Conversely, explicit $8$-colorings at $m = 2$ and quotient-invariant $7$-colorings at $m = 4$ (a $108$-coset table on $C_6^4$ factoring through $(t_1 + t_2 + t_3 \bmod 6,\, t_1 + t_2 \bmod 3,\, t_4)$ and a $324$-entry table on $S_3^4$) are verified by the Lean kernel in `BaileyCameron/CompleteTheory.lean` (`chromaticNumber_C6_m2`, `chromaticNumber_C6_even_ge_four`, `chromaticNumber_S3_m2`, `chromaticNumber_S3_even_ge_four`) and in `scripts/verify_full.py`, establishing $\chi(\Gamma_D(T, 2)) = 8$ and $\chi(\Gamma_D(T, m)) = 7$ for every even $m \ge 4$. $\square$

---

## 6. Clique-Bound Collapse When $4 \mid |T|$ and $T \ncong C_4$

### 6.1 Normal-Subgroup Submultiplicativity and $C_8$ (`CompleteTheory.lean`)

Extending Lemma 3.1 of Goddyn, Halasz, and Mahmoodian [GHM19] from $m = 2$ to arbitrary $m \ge 1$:

**Lemma 6.1 (`colorable_mul_of_normal` in `CompleteTheory.lean`).** *If $K \triangleleft T$ is a normal subgroup of a finite group $T$, then $\chi(\Gamma_D(T, m)) \le \chi(\Gamma_D(T/K, m)) \cdot \chi(\Gamma_D(K, m))$ for all $m \ge 1$.*

*Proof.* Let $\pi : T \to T/K$ be the quotient map and fix a set-theoretic section $\sigma : T/K \to T$ ($\pi(\sigma(q)) = q$), writing each $t \in T$ uniquely as $t = \kappa(t)\sigma(\pi(t))$ with $\kappa(t) \in K$. Given proper colorings $c_Q$ of $\Gamma_D(T/K, m)$ and $c_K$ of $\Gamma_D(K, m)$, assign to $t \in T^m$ the pair $\bigl(c_Q(\pi(t_1), \dots, \pi(t_m)),\, c_K(\kappa(t_1), \dots, \kappa(t_m))\bigr)$. Changing a single coordinate $t_i \to s_i \ne t_i$ either changes $\pi(t_i)$ (changing $c_Q$) or fixes $\pi(t_i)$ and changes $\kappa(t_i)$ while fixing all other $\kappa(t_j)$ (changing $c_K$). Left-multiplying all coordinates by $x \ne 1$ either has $\pi(x) \ne 1$ (diagonal shift in $T/K$, changing $c_Q$) or $x \in K \setminus \{1\}$, in which case $\pi(x t_j) = \pi(t_j)$ and $\kappa(x t_j) = x \kappa(t_j)$ for all $j$ (diagonal shift in $K$, changing $c_K$). $\square$

For $T = C_8 = \mathbb{Z}_8$, $\chi(\Gamma_D(C_8, 2)) = 10$ [GHM19] (`chromaticNumber_C8_m2` in `CompleteTheory.lean`). Yet at $m = 4$, let $\psi_\tau \in \mathrm{Sym}(\mathbb{Z}_8)$ for $\tau \in \mathbb{Z}_2 \times \mathbb{Z}_4$ be the eight permutations (written as words $\psi_\tau(0)\dots\psi_\tau(7)$):
$$\begin{aligned}
\psi_{(0,0)} &= 03642517, & \psi_{(0,1)} &= 02165437, & \psi_{(0,2)} &= 32501467, & \psi_{(0,3)} &= 51420367, \\
\psi_{(1,0)} &= 03642517, & \psi_{(1,1)} &= 06125437, & \psi_{(1,2)} &= 32105467, & \psi_{(1,3)} &= 51420367.
\end{aligned}$$
Then $S_8 := \{t \in \mathbb{Z}_8^4 : t_2 + t_3 + t_4 \equiv \psi_{(t_2 \bmod 2,\, t_4 \bmod 4)}(t_1) \pmod{8}\}$ ($512$ vertices) meets every one of the $2{,}560$ lines of $\Gamma_D(C_8, 4)$ in a single vertex, yielding $\chi(\Gamma_D(C_8, 4)) = 8 = |C_8|$ (`C8CliqueBound.lean`). If $\mathrm{Syl}_2(T) \cong C_8$, $\mathrm{Aut}(C_8)$ is a $2$-group, so Burnside's normal $2$-complement theorem [Bur11, §243; Isa08, Corollary 5.14] (cf. [GHM19, Lemma 3.2]) gives $K \triangleleft T$ of odd order with $T/K \cong C_8$; since $\chi(\Gamma_D(K, m)) = |K|$ by [BCPS22, Theorem 7.5(a)], Lemma 6.1 gives $\chi(\Gamma_D(T, m)) = |T|$ for all $m \ge 3$ (`chromaticNumber_of_syl2_C8` in `CompleteTheory.lean`).

### 6.2 Groups with $\mathrm{Syl}_2(T) \cong C_4$ and $T \ncong C_4$: Odd-Complement Rescue

Suppose $\mathrm{Syl}_2(T) \cong C_4$ and $T \ncong C_4$. By Burnside's normal $2$-complement theorem, $T = K \rtimes \langle z \rangle$ with $K \triangleleft T$ of odd order $q = |T|/4 \ge 3$ and $z$ of order $4$ acting on $K$ via $\theta(b) = z b z^{-1}$ ($\theta^4 = \mathrm{id}_K$). Writing elements as $b z^a$ ($b \in K$, $a \in \mathbb{Z}_4$) with $(b z^a)(b' z^{a'}) = b \theta^a(b') z^{a + a'}$, vertices of $\Gamma_D(T, 4)$ lie in $K^4 \times \mathbb{Z}_4^4$, and direction-$5$ lines have the form $\{(y \theta^x(b), a + x \mathbf{1}) : x \in \mathbb{Z}_4, y \in K\}$.

Call a pair of $q$-tuples $(P_x)_{x \in I}, (Q_y)_{y \in J}$ of subsets of $\mathbb{Z}_4^4$ ($|I| = |J| = q$) an **admissible family of size $q$** if:

* (a) each $P_x$ meets every line of $\mathbb{Z}_4^4$ in directions $2, 3, 4$ exactly once;
* (b) each $Q_y$ meets every line of $\mathbb{Z}_4^4$ in directions $1$ and $5$ exactly once; and
* (c) every $a \in \mathbb{Z}_4^4$ belongs to the same number of $P_x$'s as $Q_y$'s: $|\{x : a \in P_x\}| = |\{y : a \in Q_y\}|$.

**Lemma 6.2.** *Admissible families of size $q$ exist for every odd integer $q \ge 3$.*

*Proof.* For $q = 4$, take $P_x = \{a : a_2 + a_3 + a_4 = x\}$ and $Q_y = \{a : a_1 = y\}$ ($x, y \in \mathbb{Z}_4$). Since disjoint unions add sizes and every odd $q \ge 3$ has the form $3 + 4j$ or $5 + 4j$, it suffices to exhibit base families for $q = 3$ and $q = 5$. Below, each $P_x = \{a : a_4 = L^x_{a_1}(a_2, a_3)\}$ is given by four $4 \times 4$ Latin squares ($a_1 = 0,1,2,3$; rows $a_2 = 0..3$ separated by `/`, column $a_3$), and each $Q_y = \{a : a_1 = g_y(a_2, a_3, a_4)\}$ by four $4 \times 4$ blocks ($a_2 = 0,1,2,3$; rows $a_3 = 0..3$, column $a_4$):

```text
q = 3:
P_0: 0321/1032/3210/2103  3210/2301/1032/0123  1203/0312/3120/2031  3012/2103/0321/1230
P_1: 2301/0213/1032/3120  2103/3012/1230/0321  3012/1230/0123/2301  0321/2103/3012/1230
P_2: 1032/3120/2301/0213  1230/0321/2103/3012  2130/3021/0213/1302  0123/1230/2301/3012
Q_0: 0121/3110/2231/2301  1210/1001/3110/0123  2032/0120/3030/0301  1320/2032/0012/3221
Q_1: 3013/0313/1332/1032  0331/2331/1223/2113  2103/3213/0221/1012  1301/1032/2103/0210
Q_2: 3202/2220/0100/1023  2032/0322/3002/3200  3110/1203/1321/2332  0223/3101/2313/3130

q = 5:
P_0: 0213/2031/1320/3102  2130/0312/3201/1023  2103/1230/0312/3021  1320/2013/3102/0231
P_1: 1302/3021/0213/2130  0213/1032/3120/2301  3021/2103/1230/0312  2301/3210/0132/1023
P_2: 0231/1320/2103/3012  3102/2310/1023/0231  3210/1302/2031/0123  0312/1203/3021/2130
P_3: 1023/0231/3102/2310  0231/3102/1320/2013  1032/0123/2301/3210  2013/3102/1230/0321
P_4: 3120/2013/0231/1302  2031/3120/0312/1203  3102/0321/2013/1230  1320/0231/2013/3102
Q_0: 0212/3113/0331/1120  2100/0220/2101/1312  0030/2002/2212/1000  3130/0322/1022/2101
Q_1: 1031/1203/2122/3032  2231/3131/3322/0012  1321/3121/3103/1211  3103/1330/0131/2132
Q_2: 0032/2123/2000/3300  3223/1202/3010/2033  3123/1300/0310/2220  2000/2210/3023/0321
Q_3: 1320/0003/3331/2123  1011/0332/1303/3213  2203/3331/1013/3333  1212/1023/1213/3303
Q_4: 3312/2210/1201/0211  0303/0131/2120/1020  0121/2012/0232/0132  2312/3011/0230/0201
```

Finite verification (`scripts/verify_full.py`) confirms (a), (b), and (c) for both $q = 3$ and $q = 5$. $\square$

**Lemma 6.3 (Semidirect lifting).** *Index an admissible family of size $q = |K|$ by $K$, fix bijections $\beta_a : X_a \to Y_a$ between $X_a = \{x \in K : a \in P_x\}$ and $Y_a = \{y \in K : a \in Q_y\}$ for each $a \in \mathbb{Z}_4^4$, and set $Y(b) := b_2^{-1} b_3 b_2^{-1} b_4 \in K$. Then*
$$S := \bigl\{(b, a) \in K^4 \times \mathbb{Z}_4^4 : b_1 \in X_a \;\text{ and }\; \beta_a(b_1) = \theta^{-a_2}(Y(b))\bigr\}$$
*is a perfect set of $\Gamma_D(T, 4)$.*

*Proof.* First, $b_3 \mapsto Y(b)$ and $b_4 \mapsto Y(b)$ are bijections of $K$ for fixed other coordinates, and so is $b_2 \mapsto Y(b)$ because $w b_3 w b_4 = w' b_3 w' b_4$ ($w = b_2^{-1}$) implies $(w b_3)^2 = (w' b_3)^2$, whence $w b_3 = w' b_3$ as $|K|$ is odd. Moreover, $Y(y \theta^x(b)) = \theta^x(Y(b))$ for all $y \in K, x \in \mathbb{Z}_4$ since $y^{-1} y = 1$ cancels and $\theta^x \in \mathrm{Aut}(K)$. Now check each line through $(b, a)$:

* *Direction $1$:* $a_2$ and $Y(b)$ remain fixed; put $y_0 = \theta^{-a_2}(Y(b))$. By (b), a unique $a'$ on the direction-$1$ line of $\mathbb{Z}_4^4$ lies in $Q_{y_0}$ ($y_0 \in Y_{a'}$), and for that $a'$ there is a unique $b_1' = \beta_{a'}^{-1}(y_0)$.
* *Directions $2, 3, 4$:* $b_1 =: x_0$ remains fixed. By (a), a unique $a'$ on the direction-$i$ line of $\mathbb{Z}_4^4$ lies in $P_{x_0}$, and bijectivity of $b_i' \mapsto Y(b')$ yields a unique $b_i' \in K$ with $Y(b') = \theta^{a_2'}(\beta_{a'}(x_0))$.
* *Direction $5$:* Along $(b', a') = (y \theta^x(b), a + x\mathbf{1})$, we have $\theta^{-a_2'}(Y(b')) = \theta^{-a_2 - x}\theta^x(Y(b)) = \theta^{-a_2}(Y(b)) =: y_0$. By (b), a unique $x \in \mathbb{Z}_4$ satisfies $a + x\mathbf{1} \in Q_{y_0}$, and then $y = \beta_{a + x\mathbf{1}}^{-1}(y_0)\,\theta^x(b_1)^{-1} \in K$ is uniquely determined. $\square$

By Lemma 3.1, [BCPS22, Theorems 7.5(a) & 7.6], and Lemmas 6.2–6.3, $\chi(\Gamma_D(T, m)) = |T|$ for all $m \ge 3$. *(For $T = C_{12}$, a compact $192$-entry perfect-set coloring is also formally verified in Lean in `CompleteTheory.lean`.)*

### 6.3 Cyclic $2$-Groups of Order $2^k \ge 8$: Doubling Induction

Finally, let $n \ge 8$ be even, write $t \in \mathbb{Z}_{2n}^4$ as $t = \bar{t} + n h(t)$ ($\bar{t} \in \{0, \dots, n-1\}^4$, $h(t) \in \{0, 1\}^4$, $|h| = \sum_{a=1}^4 h_a$), and let $S \subseteq \mathbb{Z}_n^4$ be perfect and $0 \ne c \in \mathbb{Z}_n$. Set $P := S \sqcup (S + c e_1)$, let $y : P \to \{0, 1\}$ be the indicator of $S + c e_1$, and for $p \in S$ let $\delta(p) \in S$ and $j(p) \in \{1, \dots, n - 1\}$ be uniquely defined by $p + j(p)\mathbf{1} \equiv \delta(p) + c e_1 \pmod{n}$, with carry count $\kappa(p) := |\{a \in \{1,2,3,4\} : p_a + j(p) \ge n\}|$. A **sign function** for $(S, c)$ is a map $\xi : S \to \mathbb{Z}_2$ satisfying $\xi(\delta(p)) \equiv \xi(p) + 1 + \kappa(p) \pmod{2}$ (which exists iff $\sum_{p \in C}(1 + \kappa(p))$ is even on every cycle $C$ of the bijection $\delta$), extended to $P$ via $\xi(p + c e_1) = \xi(p)$.

**Lemma 6.4 (Doubling).**

1. *$D(S, c, \xi) := \{t \in \mathbb{Z}_{2n}^4 : \bar{t} \in P,\; h_1(t) = y(\bar{t}),\; |h(t)| \equiv \xi(\bar{t}) \pmod{2}\}$ is a perfect set of $\Gamma_D(\mathbb{Z}_{2n}, 4)$.*
2. *When $c = n/2$, $\delta$ is a fixed-point-free involution and a sign function exists if and only if for every $p \in S$, exactly one of $p_1, \delta(p)_1$ is $\ge n/2$.*
3. *Every doubled set $S' = D(S_0, c_0, \xi_0) \subseteq \mathbb{Z}_{2n}^4$ automatically satisfies the criterion of (2) at shift $n$, hence can be doubled indefinitely.*

*Proof.*

1. Each $\bar{t} \in P$ lifts to $4$ vertices of $D := D(S, c, \xi)$, so $|D| = 4 \cdot 2n^3 = (2n)^3$; it suffices to check no two distinct $t, t' \in D$ share a line. Along directions $2, 3, 4$ ($t' = t + \lambda e_i$), $h_1(t') = h_1(t)$ forces $\bar{t}, \bar{t}'$ into the same half of $P$, whence $\bar{t}' = \bar{t}$, $\lambda = n$, and $|h(t')| \equiv |h(t)| + 1$, contradicting $|h| \equiv \xi(\bar{t})$. Along direction $1$ ($t' = t + \lambda e_1$), either $\bar{t}' = \bar{t}$ ($\lambda = n$, flipping $h_1$ while $y(\bar{t})$ is fixed) or $\{\bar{t}, \bar{t}'\} = \{p, p + c e_1\}$ (fixing $h_2, h_3, h_4$ and $\xi$ while flipping $h_1 = y$, contradicting $|h| \equiv \xi$). Along direction $5$ ($t' = t + \lambda \mathbf{1}$), $\bar{t}' = \bar{t}$ gives $\lambda = n$ and flips $h_1$; otherwise we may assume $\bar{t} = p \in S$ and $\bar{t}' = \delta(p) + c e_1$, so $\lambda \in \{j(p), j(p) + n\}$. Adding $j(p)\mathbf{1}$ flips $\kappa(p)$ top bits (and $+ n\mathbf{1}$ flips all $4$), giving $|h(t')| \equiv |h(t)| + \kappa(p) \equiv \xi(p) + \kappa(p) \not\equiv \xi(\delta(p)) \pmod{2}$, contradiction.
2. For $c = n/2$ and $u = \delta(p)$, $j = j(p)$, we have $\delta(u) = p$ and $j(u) = n - j$. In coordinates $a \in \{2, 3, 4\}$, $u_a = p_a + j - n[p_a + j \ge n]$ gives $[p_a + j \ge n] + [u_a \ge j] = 1$. In coordinate $1$, checking the four intervals $[0, n/2), [n/2, n), [n, 3n/2), [3n/2, 2n)$ for $v = p_1 + j$ shows $[v \ge n] + [u_1 \ge j] \equiv [p_1 \ge n/2] + [u_1 \ge n/2] \pmod{2}$. Hence $(1 + \kappa(p)) + (1 + \kappa(u)) \equiv 1 + [p_1 \ge n/2] + [u_1 \ge n/2] \pmod{2}$, which vanishes iff $p_1$ and $u_1$ lie on opposite sides of $n/2$.
3. For $t \in S' = D(S_0, c_0, \xi_0)$ and $u = \delta_{S', n}(t) = t + J\mathbf{1} + n e_1$ ($0 < J < 2n$), $J = n$ would give $\bar{u} = \bar{t}$ and $|h(u)| \equiv |h(t)| + 3 \not\equiv |h(t)| \pmod{2}$; hence $\bar{u} = \bar{t} + J\mathbf{1} \ne \bar{t}$ in $P_0$, so $\bar{t}$ and $\bar{u}$ lie in opposite halves of $P_0$, meaning $h_1(u) = y_0(\bar{u}) \ne y_0(\bar{t}) = h_1(t)$, i.e., $[u_1 \ge n] \ne [t_1 \ge n]$. $\square$

**Proof of Theorems 1.3 and 1.4.** For the base perfect set $S_8 \subseteq \mathbb{Z}_8^4$ of Section 6.1 and shift $c = 1$, $\delta$ decomposes into $64$ cycles of length $8$, each with $\sum(1 + \kappa)$ even (`scripts/verify_full.py`); thus $S_{16} := D(S_8, 1, \xi_0) \subseteq \mathbb{Z}_{16}^4$ is a doubled perfect set, and Lemma 6.4(3) produces perfect sets $S_{2^k} \subseteq \mathbb{Z}_{2^k}^4$ for every $k \ge 3$. Burnside's normal $2$-complement theorem and Lemma 6.1 extend $\chi(\Gamma_D(T, m)) = |T|$ ($m \ge 3$) to all finite groups with $\mathrm{Syl}_2(T) \cong C_{2^k}$ ($k \ge 3$), completing Theorem 1.3. Theorem 1.4 then follows by partitioning finite groups according to their Sylow $2$-subgroup $P$: if $|T|$ is odd or $P$ is non-cyclic, $T$ has a complete mapping [HP55, Wil09, Eva09, BCCSZ20] so $\chi(\Gamma_D(T, m)) = |T|$; if $|P| = 2$ ($|T| \equiv 2 \pmod{4}$), Proposition 5.1 gives $\chi > |T|$; if $P \cong C_4$, Theorem 1.1 gives $\chi = 5 > 4$ for $T = C_4$ and Section 6.2 gives $\chi = |T|$ for $T \ncong C_4$; and if $P \cong C_{2^k}$ ($k \ge 3$), Theorem 1.3 gives $\chi = |T|$. $\square$

---

## References

* **[BC21]** R. A. Bailey and P. J. Cameron, *The diagonal graph*, J. Ramanujan Math. Soc. **36** (2021), 353–361 (`arXiv:2101.02451`).
* **[BCPS22]** R. A. Bailey, P. J. Cameron, C. E. Praeger, and C. Schneider, *The geometry of diagonal groups*, Trans. Amer. Math. Soc. **375** (2022), 5259–5311 (`doi:10.1090/tran/8507`, `arXiv:2007.10726`).
* **[BCCSZ20]** J. N. Bray, Q. Cai, P. J. Cameron, P. Spiga, and H. Zhang, *The Hall–Paige conjecture, and synchronization for affine and diagonal groups*, J. Algebra **545** (2020), 27–42.
* **[Bur11]** W. Burnside, *Theory of Groups of Finite Order*, 2nd ed., Cambridge Univ. Press, 1911.
* **[Eva09]** A. B. Evans, *The admissibility of sporadic simple groups*, J. Algebra **321** (2009), 105–116.
* **[GHM19]** L. Goddyn, K. Halasz, and E. S. Mahmoodian, *The chromatic number of finite group Cayley tables*, Electron. J. Combin. **26**(1) (2019), #P1.36 (`arXiv:1805.06979`).
* **[GKP20]** E. V. Gorkunov, D. S. Krotov, and V. N. Potapov, *On the number of autotopies of an $n$-ary quasigroup of order $4$*, Discrete Math. **343**(2) (2020), 111661 (`arXiv:1903.00188`).
* **[Hal17]** K. Halasz, *Coloring Cayley tables of finite groups*, M.Sc. thesis, Simon Fraser University, 2017.
* **[HP55]** M. Hall and L. J. Paige, *Complete mappings of finite groups*, Pacific J. Math. **5** (1955), 541–549.
* **[Isa08]** I. M. Isaacs, *Finite Group Theory*, Grad. Stud. Math. **92**, Amer. Math. Soc., 2008.
* **[KP09]** D. S. Krotov and V. N. Potapov, *$n$-Ary quasigroups of order $4$*, SIAM J. Discrete Math. **23**(2) (2009), 561–570 (`arXiv:math/0701519`).
* **[KS24]** M. Krebs and M. Sankar, *Abelian groups without $3$-chromatic Cayley graphs*, preprint, 2024 (`arXiv:2410.11028`).
* **[Pai51]** L. J. Paige, *Complete mappings of finite groups*, Pacific J. Math. **1** (1951), 111–116.
* **[Pay92]** C. Payan, *On the chromatic number of cube-like graphs*, Discrete Math. **103** (1992), 271–277.
* **[SVW12]** D. S. Stones, P. Vojtěchovský, and I. M. Wanless, *Cycle structure of autotopisms of quasigroups and Latin squares*, J. Combin. Des. **20**(5) (2012), 227–263 (`arXiv:1509.05655`).
* **[Tar18]** A. A. Taranenko, *Transversals in completely reducible multiary quasigroups and in multiary quasigroups of order $4$*, Discrete Math. **341**(9) (2018), 2634–2645 (`arXiv:1612.01797`).
* **[Wil09]** S. Wilcox, *Reduction of the Hall–Paige conjecture to sporadic simple groups*, J. Algebra **321** (2009), 1407–1428.
