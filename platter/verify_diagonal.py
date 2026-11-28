#!/usr/bin/env python3
"""Zero-dependency verifier for Problem 8.3 on C_4 (m=2 vs 4) and C_8 (m=4)."""
import itertools as it

# 1. C_4 has no complete mapping; Gamma_D(C_4, 2) has alpha = 3 and chi = 6
assert sum(len({(x + p[x]) % 4 for x in range(4)}) == 4 for p in it.permutations(range(4))) == 0
adj2 = lambda u, v: u != v and (u[0] == v[0] or u[1] == v[1] or (u[0] - v[0]) % 4 == (u[1] - v[1]) % 4)
V2, C6 = list(it.product(range(4), repeat=2)), [4,0,5,1, 0,1,4,2, 1,5,2,3, 2,4,3,0]
assert not any(all(not adj2(u, v) for u, v in it.combinations(S, 2)) for S in it.combinations(V2, 4))
assert all(C6[i] != C6[j] for i, j in it.combinations(range(16), 2) if adj2(V2[i], V2[j]))

# 2. Explicit 256-entry 5-coloring of Gamma_D(C_4, 4): 0 monochromatic edges among all 1,920 edges
W4 = [int(c) for c in (
    "0342312042032031321420411432412041301302304102132401421301241342"
    "3410430210340243402102132140130223043140042340311243203143123120"
    "1204203104123120014334204301203434210213213413024032130432400413"
    "4123021423411402243013023024021310422431421031240314312014032031")]
nbrs = lambda u, n: ({u[:p] + ((u[p] + s) % n,) + u[p+1:] for p in range(4) for s in range(1, n)}
                     | {tuple((x + c) % n for c in u) for x in range(1, n)})
assert all(W4[64*u[0]+16*u[1]+4*u[2]+u[3]] != W4[64*v[0]+16*v[1]+4*v[2]+v[3]]
           for u in it.product(range(4), repeat=4) for v in nbrs(u, 4))

# 3. Clique-bound collapse on C_8: explicit 8-coloring of Gamma_D(C_8, 4) (4,096 vertices, 71,680 edges)
PSI = ["03642517", "02165437", "32501467", "51420367", "03642517", "06125437", "32105467", "51420367"]
c8 = lambda u: (u[0] - PSI[4*(u[1]%2) + (u[3]%4)].index(str((u[1] + u[2] + u[3]) % 8))) % 8
assert all(c8(u) != c8(v) for u in it.product(range(8), repeat=4) for v in nbrs(u, 8))
print("PYTHON VERIFIED: chi(C_4,4) <= 5 < 6 = chi(C_4,2), and chi(C_8,4) = 8 = |C_8|.")
