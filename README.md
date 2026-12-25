# Logarithmic bounds for sets with few two-sum representations

AI-assisted partial results for Juan Sebastian Prieto · 24 December 2026

Let $r(s)$ count **ordered** pairs from $A$ summing to $s$. The new estimates use the split-angle data of [Abraham Ledesma Márquez](https://doi.org/10.5281/zenodo.25400557) and a polynomial frequency test on the logarithmic scale. They do not assume regular growth of $A$.

| Eventual bound on $r$ | Previous sumset density ceiling, rounded up | Proposed ceiling | Proposed upper bound for the logarithmic mean of $r$ |
|---|---:|---:|---:|
| 5 | 0.746870021 | 0.746782 | 2.897361 |
| 7 | 0.992946912 | 0.992893 | — |

The density column controls lower natural density and upper logarithmic density, **not upper natural density**. The earlier [bounds](https://github.com/AbrahamCete/erdos-749-lean/blob/8ad2d86b326912eac1c285a03500aa89319acfb0/Erdos749/Angular.lean) are close: the changes are small. As in the earlier work, the estimates apply also to moving logarithmic intervals whose endpoint ratio tends to infinity. We make no new mean-count claim at cap seven.

* [Erdős #749](https://erdosproblemaday.com/problem/749) allows arbitrarily large caps depending on the desired density. These estimates cover two fixed caps, not that general question.
* [Erdős #158](https://erdosproblemaday.com/problem/158) allows at most two **unordered** representations. The first row implies that the lower limit of $|A\cap[1,X]|/\sqrt X$ is at most **1.920686**, not necessarily zero. In fact this bounds the upper limit of its logarithmic averages on the same growing windows. This is an infinite-set result, not a new finite cardinality bound.

## Read and reproduce

* [Proof and certificate specification](PROOF.md)
* [Source comparison and research log](RESEARCH.md)
* [Exact verifier](check.py) and [input data](angles.json)

Run `python3 -I check.py` (Python 3.10 or later, assertions enabled). It uses standard-library arithmetic and a local data file; no network, solver or external packages. It checks the finite polynomial inequalities over their entire domains, not just a mesh. The analytic steps require separate review.

## Attribution and status

The unmodified numerical input is from `angles.json` in the notes archive of [Ledesma Márquez, Zenodo 25400557](https://doi.org/10.5281/zenodo.25400557), licensed [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The paper adapts the crossed rows, smoothing and reversal argument in that work. The adjusted parameters are in the new verifier, not in the source data. The previous Lean verification does **not** cover these changes. AI assistants developed this extension, wrote the note and verifier, and performed internal checks. No human mathematical verification, external acceptance or guarantee of priority is claimed.
