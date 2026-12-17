# A Counterexample to Xie and Luo's Tightness Conjecture for B1[4](2r) at r = 59 and Exact M4(118) = 25 (arXiv:1903.01148 v1)

Self-contained zero-Mathlib pure-kernel Lean 4 (`v4.35.0`) formalization disproving the Section V
tightness conjecture of D. Xie and J. Luo, *Asymmetric Single Magnitude Four Error Correcting Codes*,
[arXiv:1903.01148v1](https://arxiv.org/abs/1903.01148v1) (March 2019; published version in *IEEE Trans. Inf.
Theory* **66**(9), 5322–5334, September 2020, doi:10.1109/TIT.2020.2977625; Crossref DOI metadata only,
paywalled full text not inspected): "The lower bound of $M_4(2r)$ deduced from Theorems 3–8 are tight
for all $\gcd(r, 6) = 1$." In addition to disproving the conjecture at $r = 59$ ($q = 118$), this package
proves the unconditional exact determination $M_4(118) = 25$ (all lifts, no parity restriction) and the
odd-lift circulant layer criterion (Lemma 4.1).

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Definitions

A finite subset $B \subseteq \mathbb{Z}_q$ (represented as a duplicate-free list `B : List (Fin q)`
of cardinality `B.length`) is a **$B_1[4](q)$ set** (`IsB14Set`) if all $4|B|$ syndromes
$e \cdot b \pmod q$ ($b \in B$, $e \in \{1, 2, 3, 4\}$) are nonzero and pairwise distinct.
For a prime $p \ge 5$, no multiple of $p$ can lie in a $B_1[4](2p)$ set, so $M_4(2p) = M_4'(2p)$.

In the Theorem 8(2) regime (`arXiv:1903.01148v1`, Section V.2) for a prime $p \ge 5$ (`IsPrime p`)
with $n = \mathrm{ord}_p(3)$ odd, $2 \notin \langle 3 \rangle_p$, even index
$t = |\langle 2, 3 \rangle_p| / n$, $|\Lambda_p| = (p - 1)/(nt)$, and $s < n$ satisfying
$(p - 2)^t \cdot 3^s \equiv 1 \pmod p$, `xieLuoThm8Part2Bound p n t s` encodes the Theorem 8(2)
lower bound $L(p)$. For $\varepsilon \in \{0, 1\}$, `oddLayer eps B` computes the exponent layer
$A_\varepsilon = \{a \in \mathbb{Z}_{29} : \exists b \in B,\, b \equiv 2^\varepsilon 3^a \pmod{59}\}$.

## Results (7 of 7 Compared Theorems)

1. **`XieLuoB14AsymmetricCode.xie_luo_b14_thm8_tight_false`:** The Xie–Luo tightness conjecture
   fails in the Theorem 8(2) regime: it is false that every $B_1[4](2p)$ set $B \subseteq \mathbb{Z}_{2p}$
   under the Theorem 8(2) hypotheses satisfies $|B| \le L(p)$.
2. **`XieLuoB14AsymmetricCode.witness59_19_valid`:** The explicit 19-element set `witness59_19`
   (`{9, 13, 15, 17, 19, 21, 23, 25, 29, 31, 33, 35, 43, 53, 55, 61, 67, 71, 73} ⊆ ℤ/118ℤ`) is a
   valid $B_1[4](118)$ set of cardinality $19$, strictly exceeding $L(59) = 18$.
3. **`XieLuoB14AsymmetricCode.witness59_25_valid`:** The explicit 25-element set `witness59_25`
   (`{3, 5, 7, 11, 13, 19, 23, 27, 37, 45, 49, 53, 55, 61, 71, 75, 77, 79, 87, 89, 93, 101, 103, 109, 117} ⊆ ℤ/118ℤ`)
   is a valid $B_1[4](118)$ set of cardinality $25$, beating $L(59) = 18$ by $7$.
4. **`XieLuoB14AsymmetricCode.prime59_satisfies_thm8_part2_hyps`:** Certifies that $p = 59$ with
   $(n, t, s) = (29, 2, 22)$ satisfies the adopted Theorem 8(2) specification
   ($(p - 2)^t \cdot 3^s \equiv 1 \pmod p$), matching Table 2 of `arXiv:1903.01148v1` (noting
   that the source's first displayed congruence $4 (p - 2)^{t-1} 3^s \equiv 2 \pmod{2p}$ fails at
   $p = 59$ with $116 \not\equiv 2 \pmod{118}$).
5. **`XieLuoB14AsymmetricCode.m4_118_upper_bound`:** Every $B_1[4](118)$ set $B \subseteq \mathbb{Z}_{118}$
   (covering all even and odd lifts, with no parity restriction) satisfies $|B| \le 25$, proved by
   cyclic 9-window double counting over $\mathbb{Z}_{58}$.
6. **`XieLuoB14AsymmetricCode.m4_118_exact`:** Exact determination $M_4(118) = 25$: existence of a
   25-element $B_1[4](118)$ set together with the unconditional upper bound $|B| \le 25$.
7. **`XieLuoB14AsymmetricCode.odd_layer_criterion`:** Odd-lift layer criterion (Lemma 4.1): for any
   duplicate-free set $B \subseteq \mathbb{Z}_{118}$ of odd residues other than $59$,
   $|B| = |A_0| + |A_1|$ and $B$ is a $B_1[4](118)$ set iff neither $A_0$ nor $A_1$ contains
   adjacent exponents $a, a + 1 \in \mathbb{Z}_{29}$ and $A_0 \cap A_1 = A_0 \cap (A_1 + 7) = \emptyset$.

All 7 compared theorems are proved with `0 sorry` outside `Challenge.lean`, `0 native_decide`,
and standard axioms (`propext`, `Classical.choice`, `Quot.sound`) only.

## Scope

- Xie and Luo wrote that numerical results indicate tightness of Theorems 3–8 for $r \le 53$
  ($q \le 106$). $p = 59$ ($q = 118$) is the first prime beyond that range. This package proves
  $M_4(118) = 25$ unconditionally in pure-kernel Lean 4 (`witness59_25_valid`, `m4_118_upper_bound`,
  and `m4_118_exact`).
- The value 18 of the Theorems 3–8 bound at $r = 59$ is taken from the source's Table 2
  (cited, not formalized; Lean computes only the Theorem 8(2) value, `xieLuoThm8Part2Bound 59 29 2 22 = 18`).
- Source congruence discrepancy (Section V.2, p. 14): `arXiv:1903.01148v1` writes both $4 b^{t-1} 3^s \equiv 2 \pmod{2p}$ and $b^t 3^s \equiv 1 \pmod p$ ($b = p - 2$) as equivalent; at $(p, n, t, s) = (59, 29, 2, 22)$, the first fails ($116 \not\equiv 2 \pmod{118}$) while the second holds ($57^2 \cdot 3^{22} \equiv 1 \pmod{59}$). This formalization adopts the second congruence, matching Table 2.
- Depth: the prior-work assessment rated the non-triviality of this counterexample as modest.
- The package refutes the conjecture as stated in `arXiv:1903.01148v1`; all claims refer to
  `arXiv:1903.01148v1` only. For the published version (*IEEE Trans. Inf. Theory* **66**(9),
  5322–5334, September 2020), Crossref DOI metadata only, paywalled full text not inspected.

## Prior Work

- **D. Xie and J. Luo**, *Asymmetric Single Magnitude Four Error Correcting Codes*,
  arXiv:1903.01148v1 (2019) (`https://arxiv.org/abs/1903.01148v1`); published in
  *IEEE Trans. Inf. Theory* **66**(9), 5322–5334 (2020), doi:10.1109/TIT.2020.2977625,
  Zbl 1448.94280 (Crossref DOI metadata only, paywalled full text not inspected; all claims refer to
  arXiv:1903.01148v1 only): proves Theorems 3–8, lists $p = 59$ ($M_4(118) \ge 18$, Theorem 8(2)) in
  Table 2, and conjectures tightness of Theorems 3–8 for all $\gcd(r, 6) = 1$.
- **D. Xie and J. Luo**, *Further results on asymmetric single correcting codes of magnitude
  four*, arXiv:1905.02570v2 (2019), read in part: abstract, Section IV, and summary; published as
  *New Results on Asymmetric Single Correcting Codes of Magnitude Four*, *IEEE Trans. Inf. Theory*
  **67**(8), 5079–5087 (2021), doi:10.1109/TIT.2021.3085754, Zbl 1486.94175 (Crossref DOI metadata
  only, paywalled full text not inspected): studies $B_1[4](2^a 3^b r)$ sets and refers to
  `arXiv:1903.01148` for $M_4(2r)$ without revising Theorem 8(2).
- **Z. Yuan, T. Chen, R. Feng, and G. Ge**, *New Results on Limited Magnitude Error Correcting
  Codes*, arXiv:2607.05026v1 (2026), read in part: abstract and Section I: cites Xie and Luo
  (2019, 2020) as background and studies $B[0, 3](n)$, $B[0, 6](q)$, and $B[-4, 4](2p)$ splitter
  sets.
- **Z. Ye, T. Zhang, X. Zhang, and G. Ge**, *Some New Results on Splitter Sets*,
  *IEEE Trans. Inf. Theory* **66**(5), 2765–2776 (2020), doi:10.1109/TIT.2019.2952370:
  studies nonsingular $B[-k_1, 4](p)$ splitter sets over prime modulus $p$ and their
  Cayley-graph / independent-set connection. Preprint arXiv:1911.01722v1 (2019), read in part:
  abstract, Sections I–II, Theorem III.3, and Section V.
- **Z. Yuan, R. Feng, and G. Ge**, *On the Existence and Nonexistence of Splitter Sets*,
  arXiv:2507.06578v1 (2025), read in part: abstract and Section I: perfect and quasi-perfect
  splitter sets.
- **J. M. Carraher, D. Galvin, S. G. Hartke, A. J. Radcliffe, and D. Stolee**, *On the
  Independence Ratio of Distance Graphs*, arXiv:1401.7183v1 (2014); *Discrete Math.*
  **339**(12), 3058–3072 (2016), doi:10.1016/j.disc.2016.05.018, read in part: abstract, Section 1,
  and Theorem 12 (Section 2): circulant-graph and distance-graph independence framework; Theorem 12
  records $\alpha(\{1, 2k\}) = k/(2k + 1)$ (crediting Chang, Huang, and Zhu 1998 and Collins 1998),
  giving $\alpha(\{1, 8\}) = 4/9$ and hence $|B| \le \lfloor 58 \cdot 4/9 \rfloor = 25$ for odd-only
  lifts in $C_{58}(1, 8)$.
- **G. J. Chang, L. Huang, and X. Zhu**, *Circular Chromatic Numbers and Fractional Chromatic
  Numbers of Distance Graphs*, *European J. Combin.* **19**(4), 423–431 (1998),
  doi:10.1006/eujc.1997.0199 (cited indirectly via Carraher et al., arXiv:1401.7183v1, Theorem 12;
  bibliographic metadata verified via Crossref DOI, paywalled full text not inspected): primary
  antecedent for the odd-only distance-graph bound $\alpha(\{1, 8\}) = 4/9$ (giving $|B| \le 25$
  for odd-only sets); our Lean proof of `m4_118_upper_bound` handles unrestricted mixed-parity lifts
  and is independent of this source.
- **K. L. Collins**, *Circulants and Sequences*, *SIAM J. Discrete Math.* **11**(2), 330–339
  (1998), doi:10.1137/S0895480193252136 (cited indirectly via Carraher et al., arXiv:1401.7183v1,
  Theorem 12; bibliographic metadata verified via Crossref DOI, paywalled full text not inspected):
  primary antecedent for the odd-only distance-graph bound $\alpha(\{1, 8\}) = 4/9$ (giving
  $|B| \le 25$ for odd-only sets); our Lean proof of `m4_118_upper_bound` handles unrestricted
  mixed-parity lifts and is independent of this source.

The Lean proofs take none of the works above as hypotheses. The last four entries are
credited as background only, at the read depth stated in each entry.

Companion page and verification archive:
<https://mathdiscoveries.org/results/arxiv-1903-01148-b14-asymmetric-code>

## Package Layout

- `Challenge.lean`: standalone zero-Mathlib statement-first specification declaring all 6 domain
  definitions and all 7 compared theorems (7 intentional `sorry` placeholders per the Palomar
  Comparator interface).
- `Solution.lean`: re-exports all 7 proved theorems from `XieLuoB14AsymmetricCode`.
- `comparator.json`: Comparator manifest listing all 7 theorems and the standard permitted axioms.
- `XieLuoB14AsymmetricCode.lean`: library root importing `Defs`, `Basic`, `UpperBound`, and `Layers`.
- `XieLuoB14AsymmetricCode/Defs.lean`: verbatim copies of the 6 definitions in `Challenge.lean`.
- `XieLuoB14AsymmetricCode/Basic.lean`: zero-Mathlib pure-kernel proofs of the counterexample,
  witness validity, and `p = 59` Theorem 8(2) parameter certification.
- `XieLuoB14AsymmetricCode/UpperBound.lean`: zero-Mathlib pure-kernel double-counting proof of
  `m4_118_upper_bound` (`M_4(118) <= 25`) and `m4_118_exact` (`M_4(118) = 25`).
- `XieLuoB14AsymmetricCode/Layers.lean`: zero-Mathlib pure-kernel proof of `odd_layer_criterion`
  (Lemma 4.1).
- `XieLuoB14AsymmetricCode/Sanity.lean`: affirmative and negative tests for every domain
  definition, Table 2 baseline checks (`p = 11`, `p = 13`, and the 18-element `p = 59` set),
  branch tests for `xieLuoThm8Part2Bound`, `oddLayer` tests, and hypothesis-satisfiability
  witnesses for binder-bearing compared theorems.
- `XieLuoB14AsymmetricCode/Verify.lean`: `#print axioms` audit for all 7 compared theorems.
- `formalization.yaml`, `CITATION.cff`, `.zenodo.json`: package and archival metadata.

## Building

```bash
lake build XieLuoB14AsymmetricCode Challenge Solution XieLuoB14AsymmetricCode.Sanity XieLuoB14AsymmetricCode.Verify
```

To compare `Challenge` and `Solution` with the external Palomar `comparator` binary, run
`comparator comparator.json` in this directory.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
