# Figure for the wall balance paper v1.4: W(x)/sqrt(x) and M(x)/sqrt(x), every integer x to 10^6.
# The wall sign is built from block closures exactly as in wall_balance_check_v1.1_12-07-2026.py.
import math
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

X = 10**6
cnt = [0] * (X + 1); twice = bytearray(X + 1); comp = bytearray(X + 1)
for r in range(2, X + 1):
    if comp[r]: continue
    for m in range(r * r, X + 1, r): comp[m] = 1
    for m in range(r, X + 1, r): cnt[m] += 1
    for m in range(r * r, X + 1, r * r): twice[m] = 1
W = [0] * (X + 1); M = [0] * (X + 1)
for n in range(1, X + 1):
    s = 0 if twice[n] else (-1) ** cnt[n]
    M[n] = M[n - 1] + s
    W[n] = W[n - 1] + (s if n % 6 in (1, 5) else 0)
assert (W[X], M[X]) == (-113, 212)  # values printed by the check script

xs = range(1, X + 1)
w = [W[x] / math.sqrt(x) for x in xs]; m = [M[x] / math.sqrt(x) for x in xs]
plt.rcParams.update({"font.family": "serif", "font.size": 9, "mathtext.fontset": "cm"})
fig, ax = plt.subplots(figsize=(6.0, 3.2))
ax.axhline(0, color="0.6", lw=0.6)
ax.plot(xs, w, color="black", lw=0.5, label=r"$W(x)/\sqrt{x}$ (two wings)", rasterized=True)
ax.plot(xs, m, color="0.55", lw=0.5, label=r"$M(x)/\sqrt{x}$ (whole line)", rasterized=True)
ax.set_xscale("log"); ax.set_xlim(1, X)
ax.set_xlabel(r"$x$"); ax.set_ylabel("balance over $\\sqrt{x}$")
ax.legend(frameon=False, loc="lower center", bbox_to_anchor=(0.5, 1.0), ncol=2)
for s in ("top", "right"): ax.spines[s].set_visible(False)
fig.tight_layout()
fig.savefig("figure-balance_v1.0_12-07-2026.pdf", dpi=300)
fig.savefig("figure-balance_v1.0_12-07-2026.png", dpi=200)
print("W(1e6)", W[X], "M(1e6)", M[X], "min W/sqrt", f"{min(w):.6f}", "max W/sqrt", f"{max(w):.6f}")
