# Worked example for the wall balance paper v1.4: seats n = 1..49, closing blocks by the wall law,
# wall sign, running W, and identity A at x = 36 and x = 49. Exact integers, standard library only.
N = 49
blocks = [r for r in range(2, N + 1) if all(r % q for q in range(2, r))]

def seat(n):  # n = 6k + f, f = +1 or -1
    f = 1 if n % 6 == 1 else -1
    return (n - f) // 6, f

def closes(r, n):
    if r < 5 or n % 6 not in (1, 5):
        return n % r == 0
    fr = 1 if r % 6 == 1 else -1
    kr = (r - fr) // 6
    k, f = seat(n)
    return (k - f * fr * kr) % r == 0  # wall law

def sign(n):
    c = [r for r in blocks if closes(r, n)]
    assert c == [r for r in blocks if n % r == 0]  # self-check: wall law agrees with closure
    twice = any(n % (r * r) == 0 for r in c)
    return c, twice, 0 if twice else (-1) ** len(c)

W = [0] * (N + 1); M = [0] * (N + 1)
rows = []
for n in range(1, N + 1):
    c, twice, s = sign(n)
    M[n] = M[n - 1] + s
    isseat = n % 6 in (1, 5)
    W[n] = W[n - 1] + (s if isseat else 0)
    if isseat:
        k, f = seat(n)
        rows.append((n, k, "+1" if f == 1 else "-1", ",".join(map(str, c)) or "none",
                     "yes" if twice else "no", s, W[n]))

print("seats n=1..49: n k f closing_blocks closed_twice wall_sign running_W")
for r in rows:
    print(*r)
for x in (36, 49):
    a, b, c, d = W[x], W[x // 2], W[x // 3], W[x // 6]
    rhs = a - b - c + d
    assert rhs == M[x]
    print(f"identity A at x={x}: W({x})={a} W({x//2})={b} W({x//3})={c} W({x//6})={d} "
          f"W-W-W+W={rhs} M({x})={M[x]}")
for n in (35, 49):  # the wall law read at two seats
    k, f = seat(n)
    for r in (5, 7):
        fr = 1 if r % 6 == 1 else -1; kr = (r - fr) // 6
        print(f"wall law: block {r}=6*{kr}{fr:+d}, seat {n}=6*{k}{f:+d}: k mod {r} = {k % r}, "
              f"f*fr*kr = {f*fr*kr} = {(f*fr*kr) % r} mod {r}, closes: {closes(r, n)}")
