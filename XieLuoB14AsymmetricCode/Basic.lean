/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XieLuoB14AsymmetricCode.Defs

/-!
# Pure-Kernel Zero-Mathlib Disproof of Xie–Luo Conjecture (`arXiv:1903.01148v1`)

Proves four of the seven compared theorems in `Challenge.lean` / `comparator.json` with
zero `sorry`, zero `native_decide`, and standard axioms only.
-/

@[expose] public section

namespace XieLuoB14AsymmetricCode

/-- Soundness helper: a `Bool`-checked condition on a list of pairs yields `IsB14Set`. -/
private def allFin4 (P : Fin 4 → Bool) : Bool :=
  P ⟨0, by decide⟩ && P ⟨1, by decide⟩ && P ⟨2, by decide⟩ && P ⟨3, by decide⟩

private theorem allFin4_true {P : Fin 4 → Bool} (h : allFin4 P = true) :
    ∀ e : Fin 4, P e = true := by
  intro ⟨v, hv⟩
  unfold allFin4 at h
  simp only [Bool.and_eq_true] at h
  match v, hv with
  | 0, _ => exact h.1.1.1
  | 1, _ => exact h.1.1.2
  | 2, _ => exact h.1.2
  | 3, _ => exact h.2

/-- Computable pairwise check for `List.Nodup` on `List (Fin q)`. -/
private def nodupBool {q : Nat} : List (Fin q) → Bool
  | [] => true
  | x :: xs => xs.all (fun y => decide (x ≠ y)) && nodupBool xs

private theorem nodup_of_nodupBool {q : Nat} :
    ∀ (l : List (Fin q)), nodupBool l = true → l.Nodup
  | [], _ => List.Pairwise.nil
  | x :: xs, h => by
    unfold nodupBool at h
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact List.Pairwise.cons h.1 (nodup_of_nodupBool xs h.2)

/-- Computable verifier for `IsB14Set q B` using pure kernel reduction (no `native_decide`). -/
private def checkB14 (q : Nat) (B : List (Fin q)) : Bool :=
  nodupBool B &&
  B.all (fun b => allFin4 (fun e => ((e.val + 1) * b.val) % q != 0)) &&
  B.all (fun b₁ => B.all (fun b₂ =>
    allFin4 (fun e₁ => allFin4 (fun e₂ =>
      (((e₁.val + 1) * b₁.val) % q != ((e₂.val + 1) * b₂.val) % q) ||
      (decide (b₁ = b₂) && decide (e₁ = e₂))))))

private theorem isB14Set_of_checkB14 {q : Nat} {B : List (Fin q)} (h : checkB14 q B = true) :
    IsB14Set q B := by
  unfold checkB14 at h
  simp only [Bool.and_eq_true] at h
  refine ⟨nodup_of_nodupBool B h.1.1, ?_, ?_⟩
  · intro b hb e
    have h1 := List.all_eq_true.mp h.1.2 b hb
    have h2 := allFin4_true h1 e
    simpa [bne_iff_ne] using h2
  · intro b₁ hb₁ b₂ hb₂ e₁ e₂ heq
    have h1 := List.all_eq_true.mp h.2 b₁ hb₁
    have h2 := List.all_eq_true.mp h1 b₂ hb₂
    have h3 := allFin4_true (allFin4_true h2 e₁) e₂
    simp only [Bool.or_eq_true, bne_iff_ne, Bool.and_eq_true, decide_eq_true_eq] at h3
    rcases h3 with hne | hres
    · exact absurd heq hne
    · exact hres

/-- Primality check for `59`. -/
private theorem isPrime_59 : IsPrime 59 := by
  refine ⟨by decide, ?_⟩
  intro d hd
  have hd_le : d ≤ 59 := Nat.le_of_dvd (by decide) hd
  have hcheck : ∀ x : Nat, x ≤ 59 → x ∣ 59 → x = 1 ∨ x = 59 := by
    intro x hx hxd
    have : (List.range 60).all (fun k => !(59 % k == 0) || k == 1 || k == 59) = true := by
      decide
    have hmem : x ∈ List.range 60 := List.mem_range.mpr (Nat.lt_succ_of_le hx)
    have hx' := List.all_eq_true.mp this x hmem
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne] at hx'
    rcases hx' with (hnd | h1) | h59
    · exact absurd (Nat.mod_eq_zero_of_dvd hxd) hnd
    · exact Or.inl h1
    · exact Or.inr h59
  exact hcheck d hd_le hd

/-- Modular exponentiation `(a ^ k) % m` computed iteratively for fast kernel evaluation. -/
private def modPow (a k m : Nat) : Nat :=
  match k with
  | 0 => 1 % m
  | k + 1 => (a * modPow a k m) % m

private theorem modPow_eq (a k m : Nat) : modPow a k m = (a ^ k) % m := by
  induction k with
  | zero => simp [modPow]
  | succ k ih =>
    simp only [modPow, ih, Nat.pow_succ, Nat.mul_comm]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_comm]

private theorem three_pow_29_mod_59 : (3 ^ 29) % 59 = 1 := by
  rw [← modPow_eq]
  decide

private theorem three_pow_mod_29_eq (k : Nat) : (3 ^ k) % 59 = (3 ^ (k % 29)) % 59 := by
  have hdiv : k = 29 * (k / 29) + k % 29 := (Nat.div_add_mod k 29).symm
  have hpow : ∀ q : Nat, ((3 ^ 29) ^ q) % 59 = 1 := by
    intro q
    induction q with
    | zero => decide
    | succ q ih =>
      rw [Nat.pow_succ, Nat.mul_mod, ih, three_pow_29_mod_59]
  calc (3 ^ k) % 59
      = (3 ^ (29 * (k / 29) + k % 29)) % 59 := by rw [← hdiv]
    _ = ((3 ^ 29) ^ (k / 29) * 3 ^ (k % 29)) % 59 := by rw [Nat.pow_add, Nat.pow_mul]
    _ = ((((3 ^ 29) ^ (k / 29)) % 59) * (3 ^ (k % 29) % 59)) % 59 := Nat.mul_mod _ _ _
    _ = (1 * (3 ^ (k % 29) % 59)) % 59 := by rw [hpow (k / 29)]
    _ = (3 ^ (k % 29)) % 59 := by rw [Nat.one_mul, Nat.mod_mod]

private theorem three_pow_ne_one_lt_29 :
    ∀ k : Nat, 0 < k → k < 29 → (3 ^ k) % 59 ≠ 1 := by
  intro k hk1 hk2
  have hall : (List.range 29).all (fun r => (r == 0) || (modPow 3 r 59 != 1)) = true := by
    decide
  have hmem : k ∈ List.range 29 := List.mem_range.mpr hk2
  have hk := List.all_eq_true.mp hall k hmem
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hk
  rcases hk with rfl | hne
  · omega
  · rw [← modPow_eq]; exact hne

private theorem three_pow_ne_two_59 : ∀ k : Nat, (3 ^ k) % 59 ≠ 2 := by
  intro k
  rw [three_pow_mod_29_eq k]
  have hr : k % 29 < 29 := Nat.mod_lt k (by decide)
  have hall : (List.range 29).all (fun r => modPow 3 r 59 != 2) = true := by
    decide
  have hmem : k % 29 ∈ List.range 29 := List.mem_range.mpr hr
  have hk := List.all_eq_true.mp hall (k % 29) hmem
  simp only [bne_iff_ne] at hk
  rw [← modPow_eq]
  exact hk

private theorem s_eq_59 : ((59 - 2) ^ 2 * 3 ^ 22) % 59 = 1 := by
  rw [Nat.mul_mod, ← modPow_eq 3 22 59]
  decide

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
  refine ⟨isPrime_59, by decide, by decide, by decide,
    ⟨three_pow_29_mod_59, three_pow_ne_one_lt_29⟩,
    three_pow_ne_two_59, by decide, by decide, ?_, by decide, s_eq_59⟩
  refine ⟨⟨7, by decide⟩, ?_⟩
  intro j hj1 hj2 k
  have hj : j = 1 := by omega
  subst hj
  intro heq
  exact three_pow_ne_two_59 k heq.symm

/-- The 19-element set `witness59_19` is a valid `B₁[4](118)` set of cardinality `19`,
strictly exceeding `xieLuoThm8Part2Bound 59 29 2 22 = 18`. -/
theorem witness59_19_valid :
    IsB14Set 118 witness59_19 ∧
    witness59_19.length = 19 ∧
    xieLuoThm8Part2Bound 59 29 2 22 = 18 :=
  ⟨isB14Set_of_checkB14 (by decide), by decide, by decide⟩

/-- The 25-element set `witness59_25` is a valid `B₁[4](118)` set of cardinality `25`,
exceeding `xieLuoThm8Part2Bound 59 29 2 22 = 18` by `7`. -/
theorem witness59_25_valid :
    IsB14Set 118 witness59_25 ∧
    witness59_25.length = 25 ∧
    xieLuoThm8Part2Bound 59 29 2 22 = 18 :=
  ⟨isB14Set_of_checkB14 (by decide), by decide, by decide⟩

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
  intro h
  rcases prime59_satisfies_thm8_part2_hyps with
    ⟨hp, hp5, hn_pos, hn_odd, hn_ord, h2_not, ht_pos, ht_even, ht_idx, hs_lt, hs_eq⟩
  rcases witness59_19_valid with ⟨hB, hlen, hbound⟩
  have hle := h 59 hp hp5 29 2 22 hn_pos hn_odd hn_ord h2_not ht_pos ht_even ht_idx hs_lt hs_eq
    witness59_19 hB
  rw [hlen, hbound] at hle
  omega

end XieLuoB14AsymmetricCode
