# Heuristic search in ranks 6 and 7 (not exhaustive)

Command: `python3 -I local_search.py N 400 SEED` (random restarts + hill climbing, about 7 min each).

| n | seed | best cc2 found | T(n) - 1 (all-even path) | diagram | terms |
|---|---|---|---|---|---|
| 6 | 1 | 45 | 43 | `02:3 05:4 12:4 24:3 34:4` | [4, 11, 17, 12, 1, 0] |
| 6 | 2 | 45 | 43 | `01:4 13:3 24:4 34:3 35:4` | [4, 11, 17, 12, 1, 0] |
| 7 | 3 | 85 | 80 | `01:4 04:3 24:4 25:4 36:4 45:4 46:3` | [5, 17, 31, 25, 6, 1, 0] |

So f(6) >= 45 > 43 and f(7) >= 85 > 80: the guess f(n) = T(n) - 1 fails from n = 6 on.
