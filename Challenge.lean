/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

/-!
# Palomar Challenge: Disproof of Xie–Luo Conjecture, Exact $M_4(118) = 25$, and Odd-Lift Layer Criterion (`arXiv:1903.01148v1`)

Self-contained zero-Mathlib Lean 4 specification matching `XieLuoB14AsymmetricCode/Defs.lean`
and matched by `Solution.lean` via `comparator.json`.

Source: D. Xie and J. Luo, *Asymmetric Single Magnitude Four Error Correcting Codes*,
arXiv:1903.01148v1 (March 2019), Sections II, III, and V (Theorem 8(2), Table 2, and Conjecture);
published in *IEEE Trans. Inf. Theory* 66(9), 5322–5334 (September 2020),
doi:10.1109/TIT.2020.2977625 (Crossref DOI metadata only, paywalled full text not inspected).
-/

@[expose] public section

namespace XieLuoB14AsymmetricCode

/-- Standard primality predicate over `Nat`: `p ≥ 2` with only divisors `1` and `p`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- A finite subset `B ⊆ ℤ/qℤ` (represented as a duplicate-free list `B : List (Fin q)` of
cardinality `B.length`) is a `B₁[4](q)` set if all `4 * |B|` syndromes `e * b (mod q)` for
`b ∈ B` and `e ∈ {1, 2, 3, 4}` are nonzero and pairwise distinct. -/
def IsB14Set (q : Nat) (B : List (Fin q)) : Prop :=
  B.Nodup ∧
  (∀ b ∈ B, ∀ e : Fin 4, ((e.val + 1) * b.val) % q ≠ 0) ∧
  (∀ b₁ ∈ B, ∀ b₂ ∈ B, ∀ e₁ e₂ : Fin 4,
    ((e₁.val + 1) * b₁.val) % q = ((e₂.val + 1) * b₂.val) % q →
    b₁ = b₂ ∧ e₁ = e₂)

/-- The Theorem 8(2) lower-bound formula `L(p)` in `arXiv:1903.01148v1` (Section V.2, Theorem 8(2))
for a prime `p ≥ 5` with `n = ord_p(3)` odd, `2 ∉ ⟨3⟩_p`, even index `t = |⟨2, 3⟩_p| / n`,
`|Λ_p| = (p - 1) / (n * t)`, and `s < n` satisfying `(p - 2)^t * 3^s ≡ 1 (mod p)`. -/
def xieLuoThm8Part2Bound (p n t s : Nat) : Nat :=
  let lam := (p - 1) / (n * t)
  if s = 0 then
    lam * ((n - 1) * t) / 2
  else if s % 2 = 1 then
    lam * ((n - 1) * (t - 1) + s + 1) / 2
  else
    lam * ((n - 1) * (t - 1) + (n - s) + 1) / 2

/-- The explicit 19-element counterexample set in `ℤ/118ℤ` verified by `witness59_19_valid`,
strictly exceeding the Theorem 8(2) bound `L(59) = 18`. -/
def witness59_19 : List (Fin 118) :=
  [9, 13, 15, 17, 19, 21, 23, 25, 29, 31, 33, 35, 43, 53, 55, 61, 67, 71, 73]

/-- An explicit 25-element `B₁[4](118)` set in `ℤ/118ℤ`, exceeding the Theorem 8(2) bound
`L(59) = 18` by `7`. -/
def witness59_25 : List (Fin 118) :=
  [3, 5, 7, 11, 13, 19, 23, 27, 37, 45, 49, 53, 55, 61, 71, 75, 77, 79, 87, 89, 93, 101, 103, 109, 117]

/-- Exponent layer `A_ε = {a ∈ ℤ/29ℤ : ∃ b ∈ B, b ≡ 2^ε * 3^a (mod 59)}` for `ε ∈ {0, 1}`,
returned as a duplicate-free list over `Fin 29` in canonical order `0, 1, ..., 28`. -/
def oddLayer (eps : Fin 2) (B : List (Fin 118)) : List (Fin 29) :=
  (List.finRange 29).filter fun a =>
    B.any fun b => b.val % 59 == (2 ^ eps.val * 3 ^ a.val) % 59

/-- **Disproof of Xie–Luo Conjecture (Theorem 8(2) Tightness, `arXiv:1903.01148v1`):**
It is false that for every prime `p ≥ 5` satisfying the Theorem 8(2) hypotheses
(`n = ord_p(3)` odd, `2 ∉ ⟨3⟩_p`, even index `t = |⟨2, 3⟩_p| / n`, and `s < n` with
`(p - 2)^t * 3^s ≡ 1 (mod p)`), every `B₁[4](2p)` set `B ⊆ ℤ/(2p)ℤ` has cardinality
at most `xieLuoThm8Part2Bound p n t s`. -/
theorem xie_luo_b14_thm8_tight_false :
    ¬ (∀ (p : Nat) (_hp : IsPrime p) (_hp5 : 5 ≤ p)
      (n t s : Nat)
      (_hn_pos : 0 < n) (_hn_odd : n % 2 = 1)
      (_hn_ord : (3 ^ n) % p = 1 ∧ ∀ k : Nat, 0 < k → k < n → (3 ^ k) % p ≠ 1)
      (_h2_not : ∀ k : Nat, (3 ^ k) % p ≠ 2)
      (_ht_pos : 0 < t) (_ht_even : t % 2 = 0)
      (_ht_idx : (∃ k : Nat, (2 ^ t) % p = (3 ^ k) % p) ∧
        ∀ j : Nat, 0 < j → j < t → ∀ k : Nat, (2 ^ j) % p ≠ (3 ^ k) % p)
      (_hs_lt : s < n)
      (_hs_eq : ((p - 2) ^ t * 3 ^ s) % p = 1)
      (B : List (Fin (2 * p))) (_hB : IsB14Set (2 * p) B),
      B.length ≤ xieLuoThm8Part2Bound p n t s) := by
  sorry

/-- The 19-element set `witness59_19` is a valid `B₁[4](118)` set of cardinality `19`,
strictly exceeding `xieLuoThm8Part2Bound 59 29 2 22 = 18`. -/
theorem witness59_19_valid :
    IsB14Set 118 witness59_19 ∧
    witness59_19.length = 19 ∧
    xieLuoThm8Part2Bound 59 29 2 22 = 18 := by
  sorry

/-- The 25-element set `witness59_25` is a valid `B₁[4](118)` set of cardinality `25`,
exceeding `xieLuoThm8Part2Bound 59 29 2 22 = 18` by `7`. -/
theorem witness59_25_valid :
    IsB14Set 118 witness59_25 ∧
    witness59_25.length = 25 ∧
    xieLuoThm8Part2Bound 59 29 2 22 = 18 := by
  sorry

/-- Parameter certification at `p = 59` (Table 2 of `arXiv:1903.01148v1`): `p = 59` with
`(n, t, s) = (29, 2, 22)` satisfies the adopted Theorem 8(2) specification (`(p - 2)^t * 3^s ≡ 1 (mod p)`),
matching Table 2 (note: the source's first displayed congruence `4 * (p - 2)^(t-1) * 3^s ≡ 2 (mod 2p)`
fails at `p = 59` with `4 * 57 * 3^22 ≡ 116 ≠ 2 (mod 118)`). -/
theorem prime59_satisfies_thm8_part2_hyps :
    IsPrime 59 ∧ 5 ≤ 59 ∧
    0 < 29 ∧ 29 % 2 = 1 ∧
    ((3 ^ 29) % 59 = 1 ∧ ∀ k : Nat, 0 < k → k < 29 → (3 ^ k) % 59 ≠ 1) ∧
    (∀ k : Nat, (3 ^ k) % 59 ≠ 2) ∧
    0 < 2 ∧ 2 % 2 = 0 ∧
    ((∃ k : Nat, (2 ^ 2) % 59 = (3 ^ k) % 59) ∧
      ∀ j : Nat, 0 < j → j < 2 → ∀ k : Nat, (2 ^ j) % 59 ≠ (3 ^ k) % 59) ∧
    22 < 29 ∧ ((59 - 2) ^ 2 * 3 ^ 22) % 59 = 1 := by
  sorry

/-- **Unconditional Upper Bound `M₄(118) ≤ 25` (all lifts, no parity restriction):**
Every `B₁[4](118)` set `B ⊆ ℤ/118ℤ` has cardinality at most `25`. -/
theorem m4_118_upper_bound (B : List (Fin 118)) (hB : IsB14Set 118 B) :
    B.length ≤ 25 := by
  sorry

/-- **Exact Determination `M₄(118) = 25`:**
There exists a `B₁[4](118)` set of cardinality `25`, and every `B₁[4](118)` set in `ℤ/118ℤ`
has cardinality at most `25`. -/
theorem m4_118_exact :
    (∃ B : List (Fin 118), IsB14Set 118 B ∧ B.length = 25) ∧
    (∀ B : List (Fin 118), IsB14Set 118 B → B.length ≤ 25) := by
  sorry

/-- **Odd-Lift Layer Criterion (Lemma 4.1):**
For any duplicate-free list `B : List (Fin 118)` of odd residues other than `59`, letting
`A₀ = oddLayer 0 B` and `A₁ = oddLayer 1 B`, we have `|B| = |A₀| + |A₁|`, and `B` is a
`B₁[4](118)` set if and only if:
(1) neither `A₀` nor `A₁` contains both `a` and `a + 1` in `ℤ/29ℤ`, and
(2) `A₀ ∩ A₁ = ∅` and `A₀ ∩ (A₁ + 7) = ∅`. -/
theorem odd_layer_criterion (B : List (Fin 118))
    (hnd : B.Nodup) (hodd : ∀ b ∈ B, b.val % 2 = 1 ∧ b.val ≠ 59) :
    let A0 := oddLayer 0 B
    let A1 := oddLayer 1 B
    B.length = A0.length + A1.length ∧
    (IsB14Set 118 B ↔
      ((∀ a : Fin 29, a ∈ A0 → (a + 1) ∉ A0) ∧
       (∀ a : Fin 29, a ∈ A1 → (a + 1) ∉ A1)) ∧
      ((∀ a : Fin 29, a ∈ A0 → a ∉ A1) ∧
       (∀ a : Fin 29, a ∈ A1 → (a + 7) ∉ A0))) := by
  sorry

end XieLuoB14AsymmetricCode
