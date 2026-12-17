/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XieLuoB14AsymmetricCode

/-!
# Sanity Tests & Baseline Witnesses (`XieLuoB14AsymmetricCode.Sanity`)

Affirmative and negative unit tests for every domain definition in `Challenge.lean`,
baseline checks matching Table 2 of `arXiv:1903.01148v1` (`p = 11`, `p = 13`, and
Xie–Luo's 18-element construction at `p = 59`), and branch checks for
`xieLuoThm8Part2Bound`.
-/

@[expose] public section

namespace XieLuoB14AsymmetricCode.Sanity

open XieLuoB14AsymmetricCode

private def allFin4S (P : Fin 4 → Bool) : Bool :=
  P ⟨0, by decide⟩ && P ⟨1, by decide⟩ && P ⟨2, by decide⟩ && P ⟨3, by decide⟩

private theorem allFin4S_true {P : Fin 4 → Bool} (h : allFin4S P = true) :
    ∀ e : Fin 4, P e = true := by
  intro ⟨v, hv⟩
  unfold allFin4S at h
  simp only [Bool.and_eq_true] at h
  match v, hv with
  | 0, _ => exact h.1.1.1
  | 1, _ => exact h.1.1.2
  | 2, _ => exact h.1.2
  | 3, _ => exact h.2

private def nodupBoolS {q : Nat} : List (Fin q) → Bool
  | [] => true
  | x :: xs => xs.all (fun y => decide (x ≠ y)) && nodupBoolS xs

private theorem nodup_of_nodupBoolS {q : Nat} :
    ∀ (l : List (Fin q)), nodupBoolS l = true → l.Nodup
  | [], _ => List.Pairwise.nil
  | x :: xs, h => by
    unfold nodupBoolS at h
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact List.Pairwise.cons h.1 (nodup_of_nodupBoolS xs h.2)

private def checkB14S (q : Nat) (B : List (Fin q)) : Bool :=
  nodupBoolS B &&
  B.all (fun b => allFin4S (fun e => ((e.val + 1) * b.val) % q != 0)) &&
  B.all (fun b₁ => B.all (fun b₂ =>
    allFin4S (fun e₁ => allFin4S (fun e₂ =>
      (((e₁.val + 1) * b₁.val) % q != ((e₂.val + 1) * b₂.val) % q) ||
      (decide (b₁ = b₂) && decide (e₁ = e₂))))))

private theorem isB14Set_of_checkB14S {q : Nat} {B : List (Fin q)} (h : checkB14S q B = true) :
    IsB14Set q B := by
  unfold checkB14S at h
  simp only [Bool.and_eq_true] at h
  refine ⟨nodup_of_nodupBoolS B h.1.1, ?_, ?_⟩
  · intro b hb e
    have h1 := List.all_eq_true.mp h.1.2 b hb
    have h2 := allFin4S_true h1 e
    simpa [bne_iff_ne] using h2
  · intro b₁ hb₁ b₂ hb₂ e₁ e₂ heq
    have h1 := List.all_eq_true.mp h.2 b₁ hb₁
    have h2 := List.all_eq_true.mp h1 b₂ hb₂
    have h3 := allFin4S_true (allFin4S_true h2 e₁) e₂
    simp only [Bool.or_eq_true, bne_iff_ne, Bool.and_eq_true, decide_eq_true_eq] at h3
    rcases h3 with hne | hres
    · exact absurd heq hne
    · exact hres

/-! ### `IsPrime` affirmative and negative tests -/

theorem isPrime_11 : IsPrime 11 := by
  refine ⟨by decide, ?_⟩
  intro d hd
  have hd_le : d ≤ 11 := Nat.le_of_dvd (by decide) hd
  have hall : (List.range 12).all (fun k => !(11 % k == 0) || k == 1 || k == 11) = true := by
    decide
  have hmem : d ∈ List.range 12 := List.mem_range.mpr (Nat.lt_succ_of_le hd_le)
  have hd' := List.all_eq_true.mp hall d hmem
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne] at hd'
  rcases hd' with (hnd | h1) | h11
  · exact absurd (Nat.mod_eq_zero_of_dvd hd) hnd
  · exact Or.inl h1
  · exact Or.inr h11

theorem not_isPrime_9 : ¬ IsPrime 9 := by
  intro ⟨_, hdiv⟩
  rcases hdiv 3 ⟨3, rfl⟩ with h | h <;> omega

theorem not_isPrime_1 : ¬ IsPrime 1 := by
  intro ⟨h2, _⟩
  omega

/-! ### `IsB14Set` affirmative and negative tests -/

/-- Sanity set at `p = 11` (`q = 22`): `{1, 5, 7}` achieves `L(11) = 3`. -/
def sanity11 : List (Fin 22) :=
  [⟨1, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩]

/-- Table 2 set of `arXiv:1903.01148v1` at `p = 11` (`q = 22`): `{3, 5, 13}`. -/
def table2_p11 : List (Fin 22) :=
  [⟨3, by decide⟩, ⟨5, by decide⟩, ⟨13, by decide⟩]

/-- Table 2 set of `arXiv:1903.01148v1` at `p = 13` (`q = 26`): `{3, 7, 15, 25}`. -/
def table2_p13 : List (Fin 26) :=
  [⟨3, by decide⟩, ⟨7, by decide⟩, ⟨15, by decide⟩, ⟨25, by decide⟩]

/-- Table 2 set of `arXiv:1903.01148v1` at `p = 59` (`q = 118`, size 18). -/
def table2_p59 : List (Fin 118) :=
  [⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨11, by decide⟩,
   ⟨19, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩,
   ⟨45, by decide⟩, ⟨51, by decide⟩, ⟨53, by decide⟩, ⟨63, by decide⟩,
   ⟨89, by decide⟩, ⟨93, by decide⟩, ⟨95, by decide⟩, ⟨99, by decide⟩,
   ⟨105, by decide⟩, ⟨107, by decide⟩]

theorem sanity11_isB14 : IsB14Set 22 sanity11 :=
  isB14Set_of_checkB14S (by decide)

theorem table2_p11_isB14 : IsB14Set 22 table2_p11 ∧ table2_p11.length = 3 :=
  ⟨isB14Set_of_checkB14S (by decide), by decide⟩

theorem table2_p13_isB14 : IsB14Set 26 table2_p13 ∧ table2_p13.length = 4 :=
  ⟨isB14Set_of_checkB14S (by decide), by decide⟩

theorem table2_p59_isB14 : IsB14Set 118 table2_p59 ∧ table2_p59.length = 18 :=
  ⟨isB14Set_of_checkB14S (by decide), by decide⟩

/-- Negative `IsB14Set` test 1: `{11}` in `ℤ/22ℤ` fails because `2 * 11 ≡ 0 (mod 22)`. -/
theorem not_isB14_zero_syndrome : ¬ IsB14Set 22 [⟨11, by decide⟩] := by
  intro ⟨_, hnz, _⟩
  exact hnz ⟨11, by decide⟩ (List.Mem.head _) ⟨1, by decide⟩ rfl

/-- Negative `IsB14Set` test 2: `{1, 2}` in `ℤ/22ℤ` fails because `2 * 1 = 1 * 2 (mod 22)`. -/
theorem not_isB14_collision : ¬ IsB14Set 22 [⟨1, by decide⟩, ⟨2, by decide⟩] := by
  intro ⟨_, _, hinj⟩
  have h := hinj ⟨1, by decide⟩ (List.Mem.head _) ⟨2, by decide⟩ (List.Mem.tail _ (List.Mem.head _))
    ⟨1, by decide⟩ ⟨0, by decide⟩ rfl
  have h12 : (1 : Nat) = 2 := congrArg Fin.val h.1
  omega

/-- Negative `IsB14Set` test 3: duplicate list `[1, 1]` fails `B.Nodup`. -/
theorem not_isB14_duplicate : ¬ IsB14Set 22 [⟨1, by decide⟩, ⟨1, by decide⟩] := by
  intro ⟨hnodup, _, _⟩
  cases hnodup with
  | cons h1 _ => exact h1 ⟨1, by decide⟩ (List.Mem.head _) rfl

/-! ### `xieLuoThm8Part2Bound` branch tests (all 3 branches + Table 2 values) -/

/-- Odd `s` branch: `p = 11, n = 5, t = 2, s = 1` gives `L(11) = 3`. -/
theorem bound_p11_odd_s : xieLuoThm8Part2Bound 11 5 2 1 = 3 := by decide

/-- Even `s > 0` branch: `p = 13, n = 3, t = 4, s = 2` gives `L(13) = 4`. -/
theorem bound_p13_even_s : xieLuoThm8Part2Bound 13 3 4 2 = 4 := by decide

/-- Even `s > 0` branch: `p = 59, n = 29, t = 2, s = 22` gives `L(59) = 18`. -/
theorem bound_p59_even_s : xieLuoThm8Part2Bound 59 29 2 22 = 18 := by decide

/-- Odd `s` branch: `p = 83, n = 41, t = 2, s = 33` gives `L(83) = 37` (Table 2). -/
theorem bound_p83_odd_s : xieLuoThm8Part2Bound 83 41 2 33 = 37 := by decide

/-- Zero `s` branch: `s = 0` evaluates `lam * ((n - 1) * t) / 2` (`(1 * 4 * 2) / 2 = 4`). -/
theorem bound_zero_s_branch : xieLuoThm8Part2Bound 11 5 2 0 = 4 := by decide

/-- Negative test: `xieLuoThm8Part2Bound 59 29 2 22 ≠ 19`. -/
theorem bound_p59_ne_19 : xieLuoThm8Part2Bound 59 29 2 22 ≠ 19 := by decide

/-! ### `witness59_19` and `witness59_25` membership & non-membership tests -/

theorem witness59_19_mem_9 : ⟨9, by decide⟩ ∈ witness59_19 := by decide

theorem witness59_19_not_mem_59 : ⟨59, by decide⟩ ∉ witness59_19 := by decide

theorem witness59_25_mem_117 : ⟨117, by decide⟩ ∈ witness59_25 := by decide

theorem witness59_25_not_mem_59 : ⟨59, by decide⟩ ∉ witness59_25 := by decide

/-! ### `oddLayer` affirmative and negative calibration tests -/

/-- `9 = 3^2 (mod 59)` places exponent `2` in layer `0` of `witness59_19`. -/
theorem oddLayer_witness59_19_mem_0_2 : (2 : Fin 29) ∈ oddLayer 0 witness59_19 := by decide

/-- `61 ≡ 2 = 2 * 3^0 (mod 59)` places exponent `0` in layer `1` of `witness59_19`. -/
theorem oddLayer_witness59_19_mem_1_0 : (0 : Fin 29) ∈ oddLayer 1 witness59_19 := by decide

/-- Negative test: exponent `0` (`3^0 = 1`) does not lie in layer `0` of `witness59_19`. -/
theorem oddLayer_witness59_19_not_mem_0_0 : (0 : Fin 29) ∉ oddLayer 0 witness59_19 := by decide

/-- Layer cardinalities of `witness59_25` sum to `25`. -/
theorem oddLayer_witness59_25_len :
    (oddLayer 0 witness59_25).length + (oddLayer 1 witness59_25).length = 25 := by decide

/-! ### Hypothesis-satisfiability witnesses for binder-bearing compared theorems -/

theorem m4_118_upper_bound_nonvacuous :
    ∃ (B : List (Fin 118)) (_ : IsB14Set 118 B), True :=
  ⟨witness59_25, witness59_25_valid.1, trivial⟩

theorem odd_layer_criterion_nonvacuous :
    ∃ (B : List (Fin 118)) (_ : B.Nodup) (_ : ∀ b ∈ B, b.val % 2 = 1 ∧ b.val ≠ 59), True :=
  ⟨witness59_25, witness59_25_valid.1.1, by decide, trivial⟩

end XieLuoB14AsymmetricCode.Sanity
