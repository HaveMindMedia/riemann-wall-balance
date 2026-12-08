# Exact check of CLAIM rh-wall-balance (a),(b) and closure-sign construction to X.
import math, sys
X = 10**6
# closure sign: walk blocks r, each closes multiples (wall law for r>=5 is r | n)
cnt = [0]*(X+1); twice = [False]*(X+1)
comp = bytearray(X+1)
blocks = []
for r in range(2, X+1):
    if comp[r]: continue
    blocks.append(r)
    for m in range(r*r, X+1, r): comp[m] = 1
    for m in range(r, X+1, r): cnt[m] += 1
    rr = r*r
    for m in range(rr, X+1, rr): twice[m] = True
s = [0]*(X+1)
for n in range(1, X+1):
    s[n] = 0 if twice[n] else (-1)**cnt[n]
# wall-law check for r>=5 on wing seats: r=6kr+fr closes 6k+f iff k = f*fr*kr mod r
bad = 0
for r in blocks[2:60]:
    fr = 1 if r % 6 == 1 else -1; kr = (r - fr)//6
    for n in range(1, min(X, 200000)+1):
        if n % 6 not in (1, 5): continue
        f = 1 if n % 6 == 1 else -1; k = (n - f)//6
        if ((k - f*fr*kr) % r == 0) != (n % r == 0): bad += 1
print("wall-law closure mismatches (r from", blocks[2], "to", blocks[59], ", n<=2e5):", bad)
# independent factored sign
def mu(n):
    res, p = 1, 2
    while p*p <= n:
        if n % p == 0:
            n //= p
            if n % p == 0: return 0
            res = -res
        p += 1
    return -res if n > 1 else res
badmu = sum(1 for n in range(1, 200001) if s[n] != mu(n))
print("closure sign vs factored sign mismatches (n<=2e5):", badmu)
wing = lambda n: n % 6 in (1, 5)
W = [0]*(X+1); M = [0]*(X+1)
for n in range(1, X+1):
    M[n] = M[n-1] + s[n]
    W[n] = W[n-1] + (s[n] if wing(n) else 0)
ks = sorted(2**a*3**b for a in range(21) for b in range(13) if 2**a*3**b <= X)
fa = fb = 0
for x in range(1, X+1):
    if M[x] != W[x] - W[x//2] - W[x//3] + W[x//6]: fa += 1
    if W[x] != sum(M[x//k] for k in ks if k <= x): fb += 1
print("identity (a) failures, x=1..1e6:", fa)
print("identity (b) failures, x=1..1e6:", fb)
for e in range(1, 7):
    lo, hi = 10**(e-1), 10**e
    mw = max(abs(W[x])/math.sqrt(x) for x in range(lo, hi+1))
    mm = max(abs(M[x])/math.sqrt(x) for x in range(lo, hi+1))
    print(f"x in [1e{e-1},1e{e}]: max|W|/sqrt x = {mw:.6f}  max|M|/sqrt x = {mm:.6f}  W={W[hi]} M={M[hi]}")
for x in (1,2,3,5,6,7,10,11,12,13,25,35,36,49,77,100):
    print("x", x, "W", W[x], "M", M[x])
