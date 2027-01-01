# Affine diagrams of rank <= 5: cc2Formula vs. the arXiv v1 tables of C4

| type | rank | terms |pi_0(Gamma^k)| | cc2Formula | arXiv v1 table |
|---|---|---|---|---|
| A~1 (= I~1) | 2 | [2, 0] | 2 | 2 |
| A~2 | 3 | [1, 0, 0] | 1 | 1 |
| C~2 | 3 | [3, 3, 0] | 6 | 6 |
| G~2 | 3 | [2, 2, 0] | 4 | 4 |
| A~3 | 4 | [1, 2, 0, 0] | 3 | 3 |
| B~3 | 4 | [2, 4, 3, 0] | 9 | 9 |
| C~3 | 4 | [3, 5, 4, 0] | 12 | 11 (differs) |
| A~4 | 5 | [1, 1, 0, 0, 0] | 2 | 2 |
| B~4 | 5 | [2, 5, 5, 4, 0] | 16 | 14 (differs) |
| C~4 | 5 | [3, 6, 7, 5, 0] | 21 | 20 (differs) |
| D~4 | 5 | [1, 6, 4, 5, 0] | 16 | 16 |
| F~4 | 5 | [2, 3, 4, 3, 0] | 12 | 12 |

Separate check of the top term |pi_0(Gamma^{n-1})| for C~_{n-1} and B~_{n-1}:
rank-(n-1) involutions of an affine Weyl group of rank n are the point reflections;
their classes are the W_0-orbits on Q/2Q (computed by brute force).

- C~2: point-reflection classes = 3, |pi_0(Gamma^2)| = 3
- C~3: point-reflection classes = 4, |pi_0(Gamma^3)| = 4
- C~4: point-reflection classes = 5, |pi_0(Gamma^4)| = 5
- B~3: point-reflection classes = 3, |pi_0(Gamma^3)| = 3
- B~4: point-reflection classes = 4, |pi_0(Gamma^4)| = 4

C~_n for n <= 9 (path 4-3-...-3-4 on n+1 vertices), cc2Formula computed with the table-based definition (`fast.py`):

| type | rank | cc2Formula |
|---|---|---|
| C~2 | 3 | 6 |
| C~3 | 4 | 12 |
| C~4 | 5 | 21 |
| C~5 | 6 | 33 |
| C~6 | 7 | 49 |
| C~7 | 8 | 69 |
| C~8 | 9 | 94 |
| C~9 | 10 | 124 |
