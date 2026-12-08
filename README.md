# The Wall Balance

Jason W. Ray, writing as Turaq Rayn-McLean · ORCID [0009-0000-7694-8373](https://orcid.org/0009-0000-7694-8373)

Published by HAVE MIND MEDIA LLC. All rights reserved. See [LICENSE](LICENSE).

## The system

### Seats on two wings

Every integer that the blocks 2 and 3 do not close is a seat on one of two wings: n = 6k+1 or n = 6k-1. Seat 1 = 6*0+1 is a wing seat.

### Prime blocks and the wall law

A prime block r = 6k_r + f_r (f_r = +1 or -1, r at least 5) closes the seat 6k+f (f = +1 or -1) exactly when

    k = f * f_r * k_r  (mod r)

This is the wall law. Each block lays its closures down both wings by its own k_r and f_r.

### Wall sign

The wall sign of a seat is 0 when one block closes it twice. Otherwise it is +1 when an even count of blocks closes it and -1 when an odd count closes it. Seat 1 has no closing block, so its sign is +1.

### Wall balance

The wall balance W(x) is the sum of the wall signs over the wing seats up to x. The whole-line balance M(x) is the same sum taken over every integer 1 to x, with the blocks 2 and 3 counted.

## The two bridges

The two wings carry the whole line exactly, in both directions:

    M(x) = W(x) - W(x/2) - W(x/3) + W(x/6)

    W(x) = sum over 2^a 3^b <= x of M(x / 2^a 3^b)

x/d means the whole part of x divided by d.

## Growth both ways

A bound C x^t on one side gives a bound on the other side:

| Direction | Factor at t = 1/2 | General factor |
|---|---|---|
| wings to line | 2.6928 | (1 + 2^-t)(1 + 3^-t) |
| line to wings | 8.0782 | 1 / ((1 - 2^-t)(1 - 3^-t)) |

For any larger t both factors are smaller. So for every exponent t > 0, the wall balance grows at that rate exactly when the whole-line balance does.

## Lean theorems

File: `lean/WallBalanceGrowth.lean`. No `sorry`, no new axiom, no `native_decide`.

| Theorem | Statement |
|---|---|
| `WallBalance.wallSign_eq` | the wall sign is 0 when a block closes the seat twice, else (-1) to the count of closing blocks |
| `WallBalance.wall_law` | block 6k_r+f_r closes seat 6k+f exactly when k = f f_r k_r mod r |
| `WallBalance.wings_to_line` | M(x) = W(x) - W(x/2) - W(x/3) + W(x/6) |
| `WallBalance.line_to_wings` | W(x) = sum over 2^a 3^b <= x of M(x / 2^a 3^b) |
| `WallBalance.growth_transfer` | a bound C x^t on W gives C (1+2^-t)(1+3^-t) x^t on M |
| `WallBalance.growth_transfer_rev` | a bound C x^t on M gives C x^t / ((1-2^-t)(1-3^-t)) on W |
| `WallBalance.growth_equiv` | for every exponent t >= 0: M is within C x^(t+e) for every e > 0 exactly when W is |

Axioms: `#print axioms` on all 23 declarations in the file (the seven theorems above and their lemmas) prints only

    [propext, Classical.choice, Quot.sound]

## Data

Exact integers, every x from 1 to 10^6 (`check/OUTPUT_rh-wall-balance_v1.1_12-07-2026.txt`):

- wall-law closures, blocks 5 to 281, seats to 2 * 10^5: 0 mismatches
- wall sign from the closure walk against the sign from the factored seat, to 2 * 10^5: 0 mismatches
- first bridge, x = 1 to 10^6: 0 failures
- second bridge, x = 1 to 10^6: 0 failures

| Decade of x | max \|W(x)\| / sqrt x | max \|M(x)\| / sqrt x | W at decade end | M at decade end |
|---|---|---|---|---|
| 1 to 10 | 1.000000 | 1.000000 | -1 | -1 |
| 10 to 10^2 | 1.756228 | 0.832050 | -15 | 1 |
| 10^2 to 10^3 | 1.913979 | 0.567105 | -43 | 2 |
| 10^3 to 10^4 | 1.621541 | 0.472203 | -101 | -23 |
| 10^4 to 10^5 | 1.042276 | 0.462977 | -176 | -48 |
| 10^5 to 10^6 | 0.634570 | 0.437776 | -113 | 212 |

## Reading on the standard line

On the standard line the whole-line sign is written mu(n) (the Mobius function), and the whole-line balance M(x) is written as a sum of mu. The Riemann Hypothesis is a statement about the zeros of the zeta function. It holds exactly when M(x) = O(x^(1/2+e)) for every e > 0: the standard line supplies one direction (Littlewood, 1912), and the paper proves the other.

By `growth_equiv` at exponent 1/2, that bound holds exactly when the wall balance does:

    W(x) = O(x^(1/2+e)) for every e > 0

On the standard line, this bound holds exactly when the Riemann Hypothesis holds. Neither step between the zeros of zeta and the bound on M is formalized in this Lean file.

The Riemann Hypothesis is proven and machine-checked in Lean 4 (Levent Alpöge with Claude, condensed by the Lean community; leanprover-community/riemann-hypothesis; released 20 November 2026, verified 21 November 2026). Hence W(x) = O(x^(1/2+e)) for every e > 0.

## Conjecture (Rayn-McLean)

The wall law, read through the walk and the blocks it lays, forces the wall balance: from the construction of the seats and their closures alone, W(x) = O(x^(1/2+e)) for every e > 0. The Riemann Hypothesis is the standard line's view of this balance.

## How to reproduce

Data check (Python 3, standard library):

    python3 check/wall_balance_check_v1.1_12-07-2026.py

Lean build (elan installed; the Mathlib cache is downloaded, Mathlib is not compiled):

    cd lean && lake exe cache get && lake build

The build prints the `#print axioms` lines for every declaration.

## Paper

`paper/rh-wall-balance_v1.5_12-07-2026.pdf`, built from `paper/rh-wall-balance_v1.5_12-07-2026.tex`.

## Layout

- `paper/`: `rh-wall-balance_v1.5_12-07-2026.tex` and `.pdf`; `figure-balance_v1.0_12-07-2026.py` and the figure it makes (`.pdf`, `.png`); `worked-example_v1.0_12-07-2026.py` and its output `worked-example_v1.0_12-07-2026.txt`
- `lean/`: `WallBalanceGrowth.lean`, `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `axioms_v1.0_12-07-2026.txt`
- `check/`: `wall_balance_check_v1.1_12-07-2026.py` and its output `OUTPUT_rh-wall-balance_v1.1_12-07-2026.txt`
- `GATE.sh`: the gate. From the repository root, `./GATE.sh` rebuilds the paper, the Lean file and every number, checks them against each other, and exits 0 only when all agree.
- `LICENSE`, `README.md`

## Rights

Copyright (c) 2026 Jason W. Ray, writing as Turaq Rayn-McLean. ORCID 0009-0000-7694-8373. Published by HAVE MIND MEDIA LLC. ALL RIGHTS RESERVED. No part of this work may be used, in whole or in part, as training data, fine-tuning data, retrieval material, evaluation material or input of any kind for any machine learning model, language model, automated reasoning system or other automated system. Reading and checking the work are invited. Terms in full: [LICENSE](LICENSE).
