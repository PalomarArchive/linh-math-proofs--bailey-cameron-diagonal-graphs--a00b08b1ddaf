#!/usr/bin/env python3
"""
Standalone verification script (`scripts/verify_full.py`) for (Problem 8.3 of Bailey, Cameron, Praeger,
Schneider, "The geometry of diagonal groups", Trans. Amer. Math. Soc. 375 (2022), 5259-5311;
arXiv:2007.10726v2, Section 8, PDF p. 48).

Independently rebuilds all definitions from Sections 7.1-7.2 of the paper using multiplicative
group tables (abelian and non-abelian), cross-checks against `BaileyCameron/Statement.lean`'s `fromRel`
predicate and `BaileyCameron/Proof.lean`'s base-5 packed table `tblN`, and verifies:
  1. Source-paper anchors: Gamma_D(C_2,2) = K_4; Gamma_D(C_4,2) complement is strongly regular
     (16, 6, 2, 2) (Shrikhande graph); Theorem 7.5(a) odd-m colouring on non-abelian S_3;
     Theorem 7.6 homomorphism Gamma_D(T, m) -> Gamma_D(T, m-2) on both S_3 and C_4.
  2. Complete mappings (Definition 7.3): C_2 (0/2), C_3 (3/6), C_2 x C_2 (8/24), C_4 (0/24),
     S_3 (0/720).
  3. Lower bound at m = 2: Gamma_D(C_4, 2) has |V| = 16, |E| = 72, valency 9, independence
     number alpha = 3, no proper 5-colouring, and an explicit proper 6-colouring (chi = 6).
  4. Counterexample at m = 4: explicit 256-entry 5-colouring of Gamma_D(C_4, 4) (|V| = 256,
     |E| = 1920, valency 15) has 0 monochromatic edges, all 320 maximal cliques (lines) of
     size 4 rainbow, class sizes 52/52/52/52/48, and exact entrywise agreement with `tblN`
     in `BaileyCameron/Proof.lean`.
  5. Scaling pullback (Theorem 7.6): pulling back the 5-colouring gives a proper 5-colouring
     of Gamma_D(C_4, 6) (4,096 vertices, 43,008 undirected edges, 0 monochromatic).
  6. Order-6 siblings (Theorem 6): explicit proper 7-colourings of Gamma_D(C_6, 4) (108-entry
     quotient table) and non-abelian Gamma_D(S_3, 4) (324-entry right-quotient table), 0/16,200
     monochromatic edges each.
  7. Clique-bound collapses (Theorems 5 & 7): explicit proper 8-colouring of Gamma_D(C_8, 4)
     (512-entry quotient table, 0/71,680 bad edges) and proper 12-colouring of Gamma_D(C_12, 4)
     (192-entry perfect-set table, all 8,640 lines of size 12 rainbow).
"""
import itertools
from collections import Counter


class FiniteGroup:
    """Explicit finite group given by elements 0..n-1 with identity 0 and Cayley table `mul`."""

    def __init__(self, name: str, mul: list[list[int]]):
        self.name = name
        self.n = len(mul)
        self.mul = mul
        self.inv = [0] * self.n
        for x in range(self.n):
            assert mul[0][x] == x and mul[x][0] == x, f"0 not identity in {name}"
            invs = [y for y in range(self.n) if mul[x][y] == 0 and mul[y][x] == 0]
            assert len(invs) == 1, f"Missing/nonunique inverse in {name}"
            self.inv[x] = invs[0]
        for a in range(self.n):
            for b in range(self.n):
                for c in range(self.n):
                    assert mul[mul[a][b]][c] == mul[a][mul[b][c]], f"Non-associative {name}"


def cyclic_group(n: int) -> FiniteGroup:
    return FiniteGroup(f"C_{n}", [[(a + b) % n for b in range(n)] for a in range(n)])


def klein_four_group() -> FiniteGroup:
    return FiniteGroup("C_2xC_2", [[a ^ b for b in range(4)] for a in range(4)])


def symmetric_group_s3() -> FiniteGroup:
    perms = list(itertools.permutations(range(3)))
    idx = {p: i for i, p in enumerate(perms)}
    mul = [[idx[tuple(p[q[k]] for k in range(3))] for q in perms] for p in perms]
    return FiniteGroup("S_3", mul)


def count_complete_mappings(G: FiniteGroup) -> int:
    """Definition 7.3 (PDF p. 45): bijection phi : G -> G with x |-> x * phi(x) bijective."""
    cnt = 0
    for perm in itertools.permutations(range(G.n)):
        orth = {G.mul[x][perm[x]] for x in range(G.n)}
        if len(orth) == G.n:
            cnt += 1
    return cnt


def tuple_to_idx(t: tuple[int, ...], n: int) -> int:
    acc = 0
    for v in t:
        acc = acc * n + v
    return acc


def idx_to_tuple(idx: int, n: int, m: int) -> tuple[int, ...]:
    out = [0] * m
    for pos in range(m - 1, -1, -1):
        out[pos] = idx % n
        idx //= n
    return tuple(out)


def build_paper_diag_edges(G: FiniteGroup, m: int) -> set[tuple[int, int]]:
    """Section 7.1 (PDF p. 42): change one coordinate, or left-multiply all coordinates by x != 1."""
    edges: set[tuple[int, int]] = set()
    for u in itertools.product(range(G.n), repeat=m):
        ui = tuple_to_idx(u, G.n)
        for pos in range(m):
            for val in range(G.n):
                if val != u[pos]:
                    v = u[:pos] + (val,) + u[pos + 1 :]
                    vi = tuple_to_idx(v, G.n)
                    edges.add((ui, vi) if ui < vi else (vi, ui))
        for x in range(1, G.n):
            v = tuple(G.mul[x][c] for c in u)
            vi = tuple_to_idx(v, G.n)
            edges.add((ui, vi) if ui < vi else (vi, ui))
    return edges


def build_lean_fromrel_edges(G: FiniteGroup, m: int) -> set[tuple[int, int]]:
    """BaileyCameron/Statement.lean `SimpleGraph.fromRel` definition."""
    verts = list(itertools.product(range(G.n), repeat=m))

    def rel(t: tuple[int, ...], s: tuple[int, ...]) -> bool:
        c1 = any(all(t[j] == s[j] for j in range(m) if j != i) for i in range(m))
        c2 = any(all(s[i] == G.mul[x][t[i]] for i in range(m)) for x in range(G.n))
        return c1 or c2

    edges: set[tuple[int, int]] = set()
    for ui, t in enumerate(verts):
        for vi in range(ui + 1, len(verts)):
            s = verts[vi]
            if rel(t, s) or rel(s, t):
                edges.add((ui, vi))
    return edges


FLAT256 = (
    "0342312042032031"
    "3214204114324120"
    "4130130230410213"
    "2401421301241342"
    "3410430210340243"
    "4021021321401302"
    "2304314004234031"
    "1243203143123120"
    "1204203104123120"
    "0143342043012034"
    "3421021321341302"
    "4032130432400413"
    "4123021423411402"
    "2430130230240213"
    "1042243142103124"
    "0314312014032031"
)

TBL_N = (
    27999667615316816264247461632387067000582211886755242205811406463193990779284958403733301648761803138260380551532286462857289333986829917782588852960347374530865035329944487927240
)

TBL_C6_4 = 8328221566642765834967844866951492582838926180983562033262122874455723012613780068055645955
TBL_S3_4 = (
    4912814906015198032556263763200495039307904882534584019055793741613475121702390931355162572859357663371929098915097458236455984828941121104346092379494517227710987320660079719519102308524752723732847033852206010064185385485990018304644681391241635376633684854605320471473383
)
TBL_C8_4 = (
    44149168737471488578377572613660444525181282364482558739430478244400450993526743533906329277982343503918842605987397142433548205996836394345369356218096204892496931474762399283220909195003738511037840648777912788891275801349261257005374832816769631855642436017342779245351095337624133257659397894172277764183941763837760446377997656529445380346156128229194950204721334289523313108068745736781711732712130607201906599181429621227111944997899919508229880994188480
)
TBL_C12_F = (
    234213427833583950690545130573613793608906157710184330255028289761914523818394817026156815411719394506738877826831140583832647761723894586815749460098991311297519800236531354309806873571921046414115908386160
)


def unpack_digits(val: int, base: int, length: int) -> list[int]:
    out = [0] * length
    for i in range(length):
        out[i] = val % base
        val //= base
    assert val == 0, "Unexpected high digits in packed integer"
    return out


def main() -> None:
    c2 = cyclic_group(2)
    c3 = cyclic_group(3)
    v4 = klein_four_group()
    c4 = cyclic_group(4)
    s3 = symmetric_group_s3()

    # 1. Exact agreement between paper Section 7.1 and BaileyCameron/Statement.lean `fromRel`
    for G, m in [(c2, 2), (c3, 2), (v4, 2), (c4, 2), (c4, 3), (c4, 4), (s3, 2), (s3, 3)]:
        ep = build_paper_diag_edges(G, m)
        el = build_lean_fromrel_edges(G, m)
        assert ep == el, f"Paper vs Lean edge mismatch on ({G.name}, {m})"
        expected_deg = (m + 1) * (G.n - 1) if not (G.n == 2 and m == 2) else 3
        deg = Counter()
        for u, v in ep:
            deg[u] += 1
            deg[v] += 1
        assert set(deg.values()) == {expected_deg}, f"Unexpected degree on ({G.name}, {m})"
    print("[OK] Paper Sec. 7.1 and BaileyCameron/Statement.lean diagGraph agree on abelian & non-abelian groups.")

    # 2. Anchor checks: Gamma_D(C_2, 2) = K_4; complement of Gamma_D(C_4, 2) is SRG(16, 6, 2, 2)
    assert len(build_paper_diag_edges(c2, 2)) == 6
    e_c4_2 = build_paper_diag_edges(c4, 2)
    assert len(e_c4_2) == 72
    comp_adj = [set() for _ in range(16)]
    for u in range(16):
        for v in range(u + 1, 16):
            if (u, v) not in e_c4_2:
                comp_adj[u].add(v)
                comp_adj[v].add(u)
    assert all(len(comp_adj[u]) == 6 for u in range(16))
    for u in range(16):
        for v in range(u + 1, 16):
            common = len(comp_adj[u] & comp_adj[v])
            assert common == 2, f"Complement of Gamma_D(C_4,2) failed SRG(16,6,2,2) at {(u,v)}"
    print("[OK] Gamma_D(C_2,2) = K_4 and complement of Gamma_D(C_4,2) is SRG(16,6,2,2) (Shrikhande).")

    # 3. Theorem 7.5(a) odd-m colouring & Theorem 7.6 homomorphism on non-abelian S_3
    e_s3_3 = build_paper_diag_edges(s3, 3)
    col_s3_3 = [
        s3.mul[s3.mul[t[0]][s3.inv[t[1]]]][t[2]]
        for t in itertools.product(range(s3.n), repeat=3)
    ]
    assert all(col_s3_3[u] != col_s3_3[v] for u, v in e_s3_3)

    e_s3_4 = build_paper_diag_edges(s3, 4)
    e_s3_2 = build_paper_diag_edges(s3, 2)
    for u, v in e_s3_4:
        tu = idx_to_tuple(u, s3.n, 4)
        tv = idx_to_tuple(v, s3.n, 4)
        fu = tuple_to_idx((s3.mul[s3.mul[tu[0]][s3.inv[tu[1]]]][tu[2]], tu[3]), s3.n)
        fv = tuple_to_idx((s3.mul[s3.mul[tv[0]][s3.inv[tv[1]]]][tv[2]], tv[3]), s3.n)
        edge_f = (fu, fv) if fu < fv else (fv, fu)
        assert edge_f in e_s3_2
    print("[OK] Theorem 7.5(a) (m=3) and Theorem 7.6 homomorphism verified on non-abelian S_3.")

    # 4. Complete mappings (Definition 7.3)
    assert count_complete_mappings(c2) == 0
    assert count_complete_mappings(c3) == 3
    assert count_complete_mappings(v4) == 8
    assert count_complete_mappings(c4) == 0
    assert count_complete_mappings(s3) == 0
    print("[OK] Complete mapping counts verified: C_2->0, C_3->3, V_4->8, C_4->0, S_3->0.")

    # 5. Gamma_D(C_4, 2) independence number = 3 => chi >= ceil(16/3) = 6, plus explicit 6-colouring
    adj_mask = [0] * 16
    for u, v in e_c4_2:
        adj_mask[u] |= 1 << v
        adj_mask[v] |= 1 << u
    for comb in itertools.combinations(range(16), 4):
        m = 0
        indep = True
        for v in comb:
            if adj_mask[v] & m:
                indep = False
                break
            m |= 1 << v
        assert not indep, f"Found unexpected independent 4-set {comb} in Gamma_D(C_4,2)"
    col6 = [4, 0, 5, 1, 0, 1, 4, 2, 1, 5, 2, 3, 2, 4, 3, 0]
    assert all(0 <= c < 6 for c in col6)
    assert all(col6[u] != col6[v] for u, v in e_c4_2)
    print("[OK] alpha(Gamma_D(C_4, 2)) = 3 (no 5-colouring) and explicit 6-colouring verified (chi = 6).")

    # 6. Counterexample witness on Gamma_D(C_4, 4) & cross-check against BaileyCameron/Proof.lean `tblN`
    assert len(FLAT256) == 256
    w = [int(ch) for ch in FLAT256]
    for idx, c in enumerate(w):
        packed_c = (TBL_N // (5**idx)) % 5
        assert packed_c == c, f"tblN mismatch at index {idx}: {packed_c} != {c}"
    assert sorted(Counter(w).items()) == [(0, 52), (1, 52), (2, 52), (3, 52), (4, 48)]
    e_c4_4 = build_paper_diag_edges(c4, 4)
    assert len(e_c4_4) == 1920
    assert all(w[u] != w[v] for u, v in e_c4_4)
    # Check all 320 lines of size 4 are rainbow
    for pos in range(4):
        for fixed in itertools.product(range(4), repeat=3):
            vals = {w[tuple_to_idx(fixed[:pos] + (a,) + fixed[pos:], 4)] for a in range(4)}
            assert len(vals) == 4
    for b, c, d in itertools.product(range(4), repeat=3):
        vals = {w[tuple_to_idx((x, (x + b) % 4, (x + c) % 4, (x + d) % 4), 4)] for x in range(4)}
        assert len(vals) == 4
    print("[OK] Gamma_D(C_4, 4) 5-colouring verified: 0/1920 monochromatic edges, all 320 lines rainbow.")

    # 7. Theorem 7.6 scaling pullback to m = 6 (4,096 vertices, 43,008 undirected edges)
    e_c4_6 = build_paper_diag_edges(c4, 6)
    assert len(e_c4_6) == 43008
    w6 = []
    for t in itertools.product(range(4), repeat=6):
        img = ((t[0] - t[1] + t[2]) % 4, t[3], t[4], t[5])
        w6.append(w[tuple_to_idx(img, 4)])
    assert all(w6[u] != w6[v] for u, v in e_c4_6)
    print("[OK] Pullback 5-colouring on Gamma_D(C_4, 6) verified: 0/43,008 monochromatic edges.")

    # 8. Exact sibling colourings on Gamma_D(C_6, 4) (k=7) and non-abelian Gamma_D(S_3, 4) (k=7)
    c6 = cyclic_group(6)
    e_c6_4 = build_paper_diag_edges(c6, 4)
    assert len(e_c6_4) == 16200
    qtbl_c6 = unpack_digits(TBL_C6_4, 7, 108)
    col_c6_4 = [
        qtbl_c6[18 * ((a + b + c) % 6) + 6 * ((a + b) % 3) + d]
        for a, b, c, d in itertools.product(range(6), repeat=4)
    ]
    assert all(col_c6_4[u] != col_c6_4[v] for u, v in e_c6_4)

    perms_s3 = list(itertools.permutations(range(3)))
    sbit_s3 = [
        sum(1 for i in range(3) for j in range(i + 1, 3) if p[i] > p[j]) % 2 for p in perms_s3
    ]
    u2_s3 = [p[2] for p in perms_s3]
    enc_s3 = [2 * u2_s3[i] + sbit_s3[i] for i in range(6)]
    qtbl_s3 = unpack_digits(TBL_S3_4, 7, 324)
    col_s3_4 = [
        qtbl_s3[
            (((enc_s3[a] * 3 + u2_s3[b]) * 3 + u2_s3[c]) * 3 + u2_s3[d]) * 2
            + ((sbit_s3[b] + sbit_s3[c] + sbit_s3[d]) & 1)
        ]
        for a, b, c, d in itertools.product(range(6), repeat=4)
    ]
    assert len(e_s3_4) == 16200
    assert all(col_s3_4[u] != col_s3_4[v] for u, v in e_s3_4)
    print("[OK] Gamma_D(C_6, 4) and non-abelian Gamma_D(S_3, 4) 7-colourings verified (0/16,200 each).")

    # 9. Clique-bound collapses: Gamma_D(C_8, 4) (k=8) and Gamma_D(C_12, 4) (k=12)
    c8 = cyclic_group(8)
    e_c8_4 = build_paper_diag_edges(c8, 4)
    assert len(e_c8_4) == 71680
    qtbl_c8 = unpack_digits(TBL_C8_4, 8, 512)
    col_c8_4 = [
        qtbl_c8[(((a * 8 + ((b + c + d) % 8)) * 2 + (b % 2)) * 4 + (d % 4))]
        for a, b, c, d in itertools.product(range(8), repeat=4)
    ]
    assert all(col_c8_4[u] != col_c8_4[v] for u, v in e_c8_4)

    ftbl_c12 = unpack_digits(TBL_C12_F, 12, 192)

    def col_c12_fn(t: tuple[int, int, int, int]) -> int:
        a, b, c, d = t
        return (a - ftbl_c12[16 * ((b + c + d) % 12) + 4 * (b % 4) + (c % 4)]) % 12

    for pos in range(4):
        for fixed in itertools.product(range(12), repeat=3):
            vals = {col_c12_fn(fixed[:pos] + (x,) + fixed[pos:]) for x in range(12)}
            assert len(vals) == 12
    for b, c, d in itertools.product(range(12), repeat=3):
        vals = {col_c12_fn((x, (x + b) % 12, (x + c) % 12, (x + d) % 12)) for x in range(12)}
        assert len(vals) == 12
    print("[OK] Gamma_D(C_8, 4) 8-colouring (71,680 edges) & Gamma_D(C_12, 4) 12-colouring (8,640 lines) verified.")

    # 10. Admissible families (q = 3, 5) on Z_4^4 for K x| C_4 semidirect lifting
    FAMILIES = {
        3: (
            [
                "0321/1032/3210/2103  3210/2301/1032/0123  1203/0312/3120/2031  3012/2103/0321/1230",
                "2301/0213/1032/3120  2103/3012/1230/0321  3012/1230/0123/2301  0321/2103/3012/1230",
                "1032/3120/2301/0213  1230/0321/2103/3012  2130/3021/0213/1302  0123/1230/2301/3012",
            ],
            [
                "0121/3110/2231/2301  1210/1001/3110/0123  2032/0120/3030/0301  1320/2032/0012/3221",
                "3013/0313/1332/1032  0331/2331/1223/2113  2103/3213/0221/1012  1301/1032/2103/0210",
                "3202/2220/0100/1023  2032/0322/3002/3200  3110/1203/1321/2332  0223/3101/2313/3130",
            ],
        ),
        5: (
            [
                "0213/2031/1320/3102  2130/0312/3201/1023  2103/1230/0312/3021  1320/2013/3102/0231",
                "1302/3021/0213/2130  0213/1032/3120/2301  3021/2103/1230/0312  2301/3210/0132/1023",
                "0231/1320/2103/3012  3102/2310/1023/0231  3210/1302/2031/0123  0312/1203/3021/2130",
                "1023/0231/3102/2310  0231/3102/1320/2013  1032/0123/2301/3210  2013/3102/1230/0321",
                "3120/2013/0231/1302  2031/3120/0312/1203  3102/0321/2013/1230  1320/0231/2013/3102",
            ],
            [
                "0212/3113/0331/1120  2100/0220/2101/1312  0030/2002/2212/1000  3130/0322/1022/2101",
                "1031/1203/2122/3032  2231/3131/3322/0012  1321/3121/3103/1211  3103/1330/0131/2132",
                "0032/2123/2000/3300  3223/1202/3010/2033  3123/1300/0310/2220  2000/2210/3023/0321",
                "1320/0003/3331/2123  1011/0332/1303/3213  2203/3331/1013/3333  1212/1023/1213/3303",
                "3312/2210/1201/0211  0303/0131/2120/1020  0121/2012/0232/0132  2312/3011/0230/0201",
            ],
        ),
    }
    for q, (p_rows, q_rows) in FAMILIES.items():
        P_sets, Q_sets = [], []
        for s in p_rows:
            blks = [[list(map(int, r)) for r in b.split("/")] for b in s.split()]
            pts = {(a1, a2, a3, blks[a1][a2][a3]) for a1, a2, a3 in itertools.product(range(4), repeat=3)}
            for pos in (1, 2, 3):
                for fx in itertools.product(range(4), repeat=3):
                    assert sum((fx[:pos] + (v,) + fx[pos:]) in pts for v in range(4)) == 1
            P_sets.append(pts)
        for s in q_rows:
            blks = [[list(map(int, r)) for r in b.split("/")] for b in s.split()]
            pts = {(blks[a2][a3][a4], a2, a3, a4) for a2, a3, a4 in itertools.product(range(4), repeat=3)}
            for fx in itertools.product(range(4), repeat=3):
                assert sum(((v,) + fx) in pts for v in range(4)) == 1
                assert sum((((v,) + tuple((v + c) % 4 for c in fx)) in pts) for v in range(4)) == 1
            Q_sets.append(pts)
        for a in itertools.product(range(4), repeat=4):
            assert sum(a in s for s in P_sets) == sum(a in s for s in Q_sets)
    print("[OK] Admissible base families (q = 3, 5) verified on all lines and point multiplicities.")

    # 11. Doubling chain S_8 (c = 1) -> S_16 -> S_32 (c = 8)
    PSI8 = ["03642517", "02165437", "32501467", "51420367", "03642517", "06125437", "32105467", "51420367"]
    S8 = {
        (t1, t2, t3, t4)
        for t1, t2, t3, t4 in itertools.product(range(8), repeat=4)
        if (t2 + t3 + t4) % 8 == int(PSI8[4 * (t2 % 2) + (t4 % 4)][t1])
    }
    assert len(S8) == 512

    def double_perfect_set(S: set[tuple[int, int, int, int]], n: int, c: int) -> set[tuple[int, int, int, int]]:
        delta, kappa = {}, {}
        for p in S:
            hits = [
                (((p[0] + j - c) % n, (p[1] + j) % n, (p[2] + j) % n, (p[3] + j) % n), j)
                for j in range(1, n)
                if ((p[0] + j - c) % n, (p[1] + j) % n, (p[2] + j) % n, (p[3] + j) % n) in S
            ]
            assert len(hits) == 1
            delta[p], j = hits[0]
            kappa[p] = sum(p[a] + j >= n for a in range(4))
        xi = {}
        for start in S:
            if start in xi:
                continue
            cur, val = start, 0
            while cur not in xi:
                xi[cur] = val
                val = (val + 1 + kappa[cur]) % 2
                cur = delta[cur]
            assert xi[cur] == val, "Cycle parity obstruction in sign function"
        D = set()
        for p in S:
            for half, tbar in [(0, p), (1, ((p[0] + c) % n, p[1], p[2], p[3]))]:
                for h2, h3, h4 in itertools.product((0, 1), repeat=3):
                    if (half + h2 + h3 + h4) % 2 == xi[p]:
                        D.add((tbar[0] + n * half, tbar[1] + n * h2, tbar[2] + n * h3, tbar[3] + n * h4))
        for pos in range(4):
            for fx in itertools.product(range(2 * n), repeat=3):
                assert sum((fx[:pos] + (v,) + fx[pos:]) in D for v in range(2 * n)) == 1
        for fx in itertools.product(range(2 * n), repeat=3):
            assert sum(((v, (v + fx[0]) % (2 * n), (v + fx[1]) % (2 * n), (v + fx[2]) % (2 * n)) in D) for v in range(2 * n)) == 1
        return D

    S16 = double_perfect_set(S8, 8, 1)
    assert len(S16) == 4096
    S32 = double_perfect_set(S16, 16, 8)
    assert len(S32) == 32768
    print("[OK] Doubling chain S_8 (512) -> S_16 (4,096) -> S_32 (32,768) verified on all lines.")

    print("ALL FULL VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
