# Replaying A25.upper53

Run `sh a25-replay/replay.sh` from the root of this commit on Linux with elan, Python 3, Git and sha256sum installed. The script creates a temporary build directory, fetches the pinned dependencies and the Mathlib cache, and removes the working copy on exit.

The script checks source hashes, runs the Python controls, and builds each of the 398 Lean modules listed in `modules.txt`. It checks the axioms of 1,514 declarations and runs the repository's checker on both the singleton positive request and 25 negative requests. The audit requires the positive result to be an empty JSON object and each negative request to have its expected type mismatch.

The statement, checker, Lean toolchain, Lake configuration and dependency manifest match [upstream at 2c31a22](https://github.com/daniel-munro/leaps-in-bounds/tree/2c31a220eb37ba71a8dc1e6a85135c487e6c778a). The Python controls do not supply any Lean hypotheses.

## Proof map

* `Normalize.lean` selects 54 different words from any counterexample and replaces one coordinate by parity. The minimum distance remains at least 12; the original distance distribution need not be preserved. `Result.lean` provides `upper54_of_excluded`, whose input is the **54-word exclusion** and whose conclusion is the 53 ceiling.
* `Upper54.lean` is a separate 55-word argument using weighted paths of length two and column residuals.
* For 54 rows work throughout with the same normalized sign matrix. `N x d` counts **ordered** pairs at distance d. Moment inequalities alone do not suffice. Use the geometry of the distance-18 neighborhoods, the matching on far edges, and sums of squared sign-vector combinations. In each coordinate, analyze the rows on one side of the split (a bank); sets separated from other rows of the bank by distance 12 have orthogonal sums after puncturing that coordinate. The proof counts how often these local configurations can occur together across the same 25 columns.
* `MirrorResult4.lean` summarizes the reduction to ordered distance-18 totals 238, 240, 242, 244, 246 or 248. `ZeroFare4.lean` forces positive slack. `CashLimit4`, `BlueLimit4`, `SlimResult4`, `PlainResult4` and `GlassResult4` successively rule out the first five totals by combining row costs, matched-pair incidence and column constraints. `fix248` forces the last total.
* In `Glass4` and `GlassEven4`, when the column Gram discrepancy is zero, a majority bank with 28 rows has punctured squared sum at most 4(k−1), where k counts active columns. If an orthogonal split had two odd parts, each would contribute at least 24. For k ≤ 11 this is impossible. `A25.EvenCase.glassPressure` in `GlassCost4` counts the resulting forced incidences over the active columns.
* `Frame2484` eliminates slack 14. `Narrow2484` reduces slack 4 to two alternatives. With a 22-edge the ordered counts (N14,N18,N20,N22) are (20,248,4,2) and k=7; `glassPressure` with t=2 contradicts `litLow`. Without a 22-edge they are (30,248,8,0) and k=11; a distance-20 pair with five incident 18-neighbors forces `slimMask`, contradicting the available incidence budget. `Upper53.lean` joins the branches in `no248`, proves `exclude54`, and applies the unrestricted reduction.

