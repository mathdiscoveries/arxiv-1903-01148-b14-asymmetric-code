/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

/-!
# Definitions for Xie–Luo $B_1[4](2p)$ Asymmetric Error-Correcting Sets (`arXiv:1903.01148v1`)

Verbatim copies of the trusted definitions in `Challenge.lean`.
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

end XieLuoB14AsymmetricCode
