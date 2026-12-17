/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XieLuoB14AsymmetricCode.Defs
public import XieLuoB14AsymmetricCode.Basic

/-!
# Pure-Kernel Zero-Mathlib Upper Bound `M₄(118) ≤ 25` and Exactness `M₄(118) = 25`

Proves `m4_118_upper_bound` and `m4_118_exact` with zero `sorry`, zero `native_decide`,
and standard axioms only, using cyclic 9-window double counting over `ℤ/58ℤ` indexed
by discrete log base `2` modulo `59` (no parity restriction — covers all even and odd lifts).
-/

@[expose] public section

namespace XieLuoB14AsymmetricCode

/-! ### Self-contained `List` sum and `Nodup` subset-cardinality helpers -/

private def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

private theorem listSum_append (l₁ l₂ : List Nat) :
    listSum (l₁ ++ l₂) = listSum l₁ + listSum l₂ := by
  induction l₁ with
  | nil => simp [listSum]
  | cons x xs ih => simp [listSum, ih, Nat.add_assoc]

private theorem listSum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    listSum (l.map (fun x => f x + g x)) = listSum (l.map f) + listSum (l.map g) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, listSum, ih]
    omega

private theorem listSum_map_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) :
    listSum (l.map f) ≤ listSum (l.map g) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [List.map_cons, listSum]
    have hx := h x (List.Mem.head _)
    have hxs := ih (fun y hy => h y (List.Mem.tail _ hy))
    omega

private theorem listSum_map_const {α : Type} (l : List α) (c : Nat) :
    listSum (l.map (fun _ => c)) = c * l.length := by
  induction l with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [List.map_cons, List.length_cons, listSum, ih, Nat.mul_succ]
    omega

private theorem listSum_map_congr {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x = g x) :
    listSum (l.map f) = listSum (l.map g) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, listSum, h x (List.Mem.head _),
      ih (fun y hy => h y (List.Mem.tail _ hy))]

private theorem filter_congr_mem {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = q x) :
    l.filter p = l.filter q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, h x (List.Mem.head _),
      ih (fun y hy => h y (List.Mem.tail _ hy))]

private theorem filter_false_length {α : Type} (l : List α) :
    (l.filter (fun _ => false)).length = 0 := by
  induction l with
  | nil => rfl
  | cons _ xs ih => simp [ih]

private theorem filter_length_cons_of_mem {α : Type} [DecidableEq α]
    (x : α) (xs : List α) (hx : x ∉ xs) :
    ∀ (U : List α), U.Nodup → x ∈ U →
      (U.filter (fun u => decide (u ∈ x :: xs))).length =
        1 + (U.filter (fun u => decide (u ∈ xs))).length
  | [], _, hmem => by cases hmem
  | u :: us, hnd, hmem => by
    cases hnd with
    | cons hnu hnd_us =>
      by_cases hux : u = x
      · subst hux
        have h1 : decide (u ∈ u :: xs) = true := by simp
        have h2 : decide (u ∈ xs) = false := decide_eq_false hx
        have hrest : us.filter (fun y => decide (y ∈ u :: xs)) =
            us.filter (fun y => decide (y ∈ xs)) := by
          apply filter_congr_mem
          intro y hy
          have hyne : y ≠ u := fun heq => hnu y hy heq.symm
          simp [List.mem_cons, hyne]
        simp only [List.filter_cons, h1, h2, hrest, Bool.false_eq_true, ite_true, ite_false,
          List.length_cons]
        omega
      · have hmem_us : x ∈ us := by
          cases hmem with
          | head => exact absurd rfl hux
          | tail _ h => exact h
        have ih := filter_length_cons_of_mem x xs hx us hnd_us hmem_us
        have heq_u : decide (u ∈ x :: xs) = decide (u ∈ xs) := by
          simp [List.mem_cons, hux]
        simp only [List.filter_cons, heq_u]
        cases hdu : decide (u ∈ xs) <;>
          simp only [Bool.false_eq_true, ite_true, ite_false, List.length_cons] <;>
          omega

private theorem length_eq_filter_of_subset {α : Type} [DecidableEq α]
    (U : List α) (hU : U.Nodup) :
    ∀ (B : List α), B.Nodup → (∀ x ∈ B, x ∈ U) →
      B.length = (U.filter (fun u => decide (u ∈ B))).length
  | [], _, _ => by
    change 0 = (U.filter (fun u => decide (u ∈ ([] : List α)))).length
    have : U.filter (fun u => decide (u ∈ ([] : List α))) = U.filter (fun _ => false) := by
      apply filter_congr_mem; intro _ _; rfl
    rw [this, filter_false_length]
  | x :: xs, hnd, hsub => by
    cases hnd with
    | cons hnx hnd_xs =>
      have hx_not_in : x ∉ xs := fun h => hnx x h rfl
      have h1 := filter_length_cons_of_mem x xs hx_not_in U hU (hsub x (List.Mem.head _))
      have h2 := length_eq_filter_of_subset U hU xs hnd_xs (fun y hy => hsub y (List.Mem.tail _ hy))
      simp only [List.length_cons]
      omega

/-! ### Cyclic indexing of `ℤ/118ℤ \ {0, 59}` by discrete log base `2` mod `59` -/

private def modPow2_59 : Nat → Nat
  | 0 => 1
  | k + 1 => (2 * modPow2_59 k) % 59

private theorem modPow2_59_lt (k : Nat) : modPow2_59 k < 59 := by
  cases k with
  | zero => decide
  | succ k => exact Nat.mod_lt _ (by decide)

private def evenLift (i : Fin 58) : Fin 118 :=
  let r := modPow2_59 i.val
  if r % 2 = 0 then
    ⟨r, Nat.lt_trans (modPow2_59_lt i.val) (by decide)⟩
  else
    ⟨r + 59, by have := modPow2_59_lt i.val; omega⟩

private def oddLift (i : Fin 58) : Fin 118 :=
  let r := modPow2_59 i.val
  if r % 2 = 1 then
    ⟨r, Nat.lt_trans (modPow2_59_lt i.val) (by decide)⟩
  else
    ⟨r + 59, by have := modPow2_59_lt i.val; omega⟩

private def nodupBool118 : List (Fin 118) → Bool
  | [] => true
  | x :: xs => xs.all (fun y => decide (x ≠ y)) && nodupBool118 xs

private theorem nodup_of_nodupBool118 :
    ∀ (l : List (Fin 118)), nodupBool118 l = true → l.Nodup
  | [], _ => List.Pairwise.nil
  | x :: xs, h => by
    unfold nodupBool118 at h
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact List.Pairwise.cons h.1 (nodup_of_nodupBool118 xs h.2)

private def allLifts : List (Fin 118) :=
  (List.finRange 58).flatMap (fun i => [evenLift i, oddLift i])

private theorem allLifts_nodup : allLifts.Nodup :=
  nodup_of_nodupBool118 allLifts (by decide)

private theorem mem_allLifts_of_ne (b : Fin 118) (h0 : b.val ≠ 0) (h59 : b.val ≠ 59) :
    b ∈ allLifts := by
  have hall : (List.finRange 118).all
      (fun x => decide (x.val = 0) || decide (x.val = 59) || decide (x ∈ allLifts)) = true := by
    decide
  have hx := List.all_eq_true.mp hall b (List.mem_finRange b)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hx
  rcases hx with (heq0 | heq59) | hmem
  · exact absurd heq0 h0
  · exact absurd heq59 h59
  · exact hmem

/-! ### Collision lemmas verified over `Fin 58` by pure-kernel `decide` -/

private theorem not_mem_both_of_collision {B : List (Fin 118)} (hB : IsB14Set 118 B)
    {a b : Fin 118} (hne : a ≠ b) (e₁ e₂ : Fin 4)
    (heq : ((e₁.val + 1) * a.val) % 118 = ((e₂.val + 1) * b.val) % 118) :
    ¬ (a ∈ B ∧ b ∈ B) := by
  intro ⟨ha, hb⟩
  exact hne (hB.2.2 a ha b hb e₁ e₂ heq).1

private theorem same_idx_collision (i : Fin 58) :
    evenLift i ≠ oddLift i ∧
    (2 * (evenLift i).val) % 118 = (2 * (oddLift i).val) % 118 := by
  have hall : (List.finRange 58).all (fun j =>
      decide (evenLift j ≠ oddLift j) &&
      decide ((2 * (evenLift j).val) % 118 = (2 * (oddLift j).val) % 118)) = true := by
    decide
  have h := List.all_eq_true.mp hall i (List.mem_finRange i)
  simpa [Bool.and_eq_true, decide_eq_true_eq] using h

private theorem adj_collision (i : Fin 58) :
    (evenLift i ≠ evenLift (i + 1) ∧ (4 * (evenLift i).val) % 118 = (2 * (evenLift (i + 1)).val) % 118) ∧
    (evenLift i ≠ oddLift (i + 1) ∧ (4 * (evenLift i).val) % 118 = (2 * (oddLift (i + 1)).val) % 118) ∧
    (oddLift i ≠ evenLift (i + 1) ∧ (4 * (oddLift i).val) % 118 = (2 * (evenLift (i + 1)).val) % 118) ∧
    (oddLift i ≠ oddLift (i + 1) ∧ (4 * (oddLift i).val) % 118 = (2 * (oddLift (i + 1)).val) % 118) := by
  have hall : (List.finRange 58).all (fun j =>
      decide (evenLift j ≠ evenLift (j + 1)) &&
      decide ((4 * (evenLift j).val) % 118 = (2 * (evenLift (j + 1)).val) % 118) &&
      decide (evenLift j ≠ oddLift (j + 1)) &&
      decide ((4 * (evenLift j).val) % 118 = (2 * (oddLift (j + 1)).val) % 118) &&
      decide (oddLift j ≠ evenLift (j + 1)) &&
      decide ((4 * (oddLift j).val) % 118 = (2 * (evenLift (j + 1)).val) % 118) &&
      decide (oddLift j ≠ oddLift (j + 1)) &&
      decide ((4 * (oddLift j).val) % 118 = (2 * (oddLift (j + 1)).val) % 118)) = true := by
    decide
  have h := List.all_eq_true.mp hall i (List.mem_finRange i)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2⟩, ⟨h.1.1.1.1.1.2, h.1.1.1.1.2⟩,
    ⟨h.1.1.1.2, h.1.1.2⟩, ⟨h.1.2, h.2⟩⟩

private theorem even_forb2_collision (i : Fin 58) :
    (evenLift i ≠ evenLift (i + 56) ∧ (1 * (evenLift i).val) % 118 = (4 * (evenLift (i + 56)).val) % 118) ∧
    (evenLift i ≠ oddLift (i + 56) ∧ (1 * (evenLift i).val) % 118 = (4 * (oddLift (i + 56)).val) % 118) := by
  have hall : (List.finRange 58).all (fun j =>
      decide (evenLift j ≠ evenLift (j + 56)) &&
      decide ((1 * (evenLift j).val) % 118 = (4 * (evenLift (j + 56)).val) % 118) &&
      decide (evenLift j ≠ oddLift (j + 56)) &&
      decide ((1 * (evenLift j).val) % 118 = (4 * (oddLift (j + 56)).val) % 118)) = true := by
    decide
  have h := List.all_eq_true.mp hall i (List.mem_finRange i)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨⟨h.1.1.1, h.1.1.2⟩, ⟨h.1.2, h.2⟩⟩

private theorem even_forb9_collision (i : Fin 58) :
    (evenLift i ≠ evenLift (i + 49) ∧ (3 * (evenLift i).val) % 118 = (2 * (evenLift (i + 49)).val) % 118) ∧
    (evenLift i ≠ oddLift (i + 49) ∧ (3 * (evenLift i).val) % 118 = (2 * (oddLift (i + 49)).val) % 118) := by
  have hall : (List.finRange 58).all (fun j =>
      decide (evenLift j ≠ evenLift (j + 49)) &&
      decide ((3 * (evenLift j).val) % 118 = (2 * (evenLift (j + 49)).val) % 118) &&
      decide (evenLift j ≠ oddLift (j + 49)) &&
      decide ((3 * (evenLift j).val) % 118 = (2 * (oddLift (j + 49)).val) % 118)) = true := by
    decide
  have h := List.all_eq_true.mp hall i (List.mem_finRange i)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨⟨h.1.1.1, h.1.1.2⟩, ⟨h.1.2, h.2⟩⟩

private theorem even_forb10_collision (i : Fin 58) :
    (evenLift i ≠ evenLift (i + 48) ∧ (3 * (evenLift i).val) % 118 = (4 * (evenLift (i + 48)).val) % 118) ∧
    (evenLift i ≠ oddLift (i + 48) ∧ (3 * (evenLift i).val) % 118 = (4 * (oddLift (i + 48)).val) % 118) := by
  have hall : (List.finRange 58).all (fun j =>
      decide (evenLift j ≠ evenLift (j + 48)) &&
      decide ((3 * (evenLift j).val) % 118 = (4 * (evenLift (j + 48)).val) % 118) &&
      decide (evenLift j ≠ oddLift (j + 48)) &&
      decide ((3 * (evenLift j).val) % 118 = (4 * (oddLift (j + 48)).val) % 118)) = true := by
    decide
  have h := List.all_eq_true.mp hall i (List.mem_finRange i)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨⟨h.1.1.1, h.1.1.2⟩, ⟨h.1.2, h.2⟩⟩

private theorem odd_forb8_collision (i : Fin 58) :
    oddLift i ≠ oddLift (i + 8) ∧
    (1 * (oddLift i).val) % 118 = (3 * (oddLift (i + 8)).val) % 118 := by
  have hall : (List.finRange 58).all (fun j =>
      decide (oddLift j ≠ oddLift (j + 8)) &&
      decide ((1 * (oddLift j).val) % 118 = (3 * (oddLift (j + 8)).val) % 118)) = true := by
    decide
  have h := List.all_eq_true.mp hall i (List.mem_finRange i)
  simpa [Bool.and_eq_true, decide_eq_true_eq] using h

/-! ### Cyclic sums over `Fin 58` and window double-counting -/

private def sum58 (f : Fin 58 → Nat) : Nat :=
  listSum ((List.finRange 58).map f)

private theorem sum58_shift1 (f : Fin 58 → Nat) :
    sum58 (fun j => f (j + 1)) = sum58 f := by
  have hrot : (List.finRange 58).map (fun j : Fin 58 => j + 1) =
      (List.finRange 58).tail ++ [0] := by
    decide
  have hcons : List.finRange 58 = (0 : Fin 58) :: (List.finRange 58).tail := by
    decide
  unfold sum58
  have h1 : (List.finRange 58).map (fun j => f (j + 1)) =
      ((List.finRange 58).map (fun j : Fin 58 => j + 1)).map f := by
    rw [List.map_map]; rfl
  rw [h1, hrot, List.map_append, listSum_append, List.map_cons, List.map_nil, listSum, listSum]
  have hrhs : listSum ((List.finRange 58).map f) =
      f 0 + listSum ((List.finRange 58).tail.map f) := by
    have h2 : (List.finRange 58).map f = ((0 : Fin 58) :: (List.finRange 58).tail).map f :=
      congrArg (List.map f) hcons
    rw [h2, List.map_cons, listSum]
  rw [hrhs]
  omega

private theorem fin58_add_assoc (j a b : Fin 58) : (j + a) + b = j + (a + b) := by
  apply Fin.ext
  change ((j.val + a.val) % 58 + b.val) % 58 = (j.val + (a.val + b.val) % 58) % 58
  omega

private theorem sum58_add (f g : Fin 58 → Nat) :
    sum58 (fun j => f j + g j) = sum58 f + sum58 g :=
  listSum_map_add (List.finRange 58) f g

private theorem sum58_shift_nat (k : Nat) (f : Fin 58 → Nat) :
    sum58 (fun j => f (j + Fin.ofNat 58 k)) = sum58 f := by
  induction k with
  | zero =>
    unfold sum58
    apply listSum_map_congr
    intro j _
    have h0 : j + Fin.ofNat 58 0 = j := by
      apply Fin.ext; change (j.val + 0) % 58 = j.val; omega
    rw [h0]
  | succ k ih =>
    have hstep : ∀ j : Fin 58, j + Fin.ofNat 58 (k + 1) = (j + 1) + Fin.ofNat 58 k := by
      intro j
      apply Fin.ext
      change (j.val + (k + 1) % 58) % 58 = ((j.val + 1) % 58 + k % 58) % 58
      omega
    have hcongr : sum58 (fun j => f (j + Fin.ofNat 58 (k + 1))) =
        sum58 (fun j => f ((j + 1) + Fin.ofNat 58 k)) := by
      unfold sum58
      apply listSum_map_congr
      intro j _; rw [hstep j]
    rw [hcongr, sum58_shift1 (fun j => f (j + Fin.ofNat 58 k)), ih]

private theorem sum58_shift (k : Fin 58) (f : Fin 58 → Nat) :
    sum58 (fun j => f (j + k)) = sum58 f := by
  have hk : Fin.ofNat 58 k.val = k := by
    apply Fin.ext
    change k.val % 58 = k.val
    exact Nat.mod_eq_of_lt k.isLt
  simpa [hk] using sum58_shift_nat k.val f

private def indB (b : Bool) : Nat := if b then 1 else 0

private def hasEven (B : List (Fin 118)) (i : Fin 58) : Bool := decide (evenLift i ∈ B)
private def hasOdd (B : List (Fin 118)) (i : Fin 58) : Bool := decide (oddLift i ∈ B)
private def occ (B : List (Fin 118)) (i : Fin 58) : Bool := hasEven B i || hasOdd B i

private theorem flatMap_filter_length (B : List (Fin 118)) (l : List (Fin 58)) :
    ((l.flatMap (fun i => [evenLift i, oddLift i])).filter (fun u => decide (u ∈ B))).length =
      listSum (l.map (fun i => indB (hasEven B i) + indB (hasOdd B i))) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.filter_cons,
      List.map_cons, listSum]
    have h1 : hasEven B x = decide (evenLift x ∈ B) := rfl
    have h2 : hasOdd B x = decide (oddLift x ∈ B) := rfl
    have hindF : indB false = 0 := rfl
    have hindT : indB true = 1 := rfl
    rw [h1, h2]
    cases hde : decide (evenLift x ∈ B) <;> cases hdo : decide (oddLift x ∈ B) <;>
      simp only [Bool.false_eq_true, ite_true, ite_false, List.length_cons, hindF, hindT, ih] <;>
      omega

private theorem not_both_lifts {B : List (Fin 118)} (hB : IsB14Set 118 B) (i : Fin 58) :
    ¬ (hasEven B i = true ∧ hasOdd B i = true) := by
  intro ⟨he, ho⟩
  have ⟨hne, hcol⟩ := same_idx_collision i
  exact not_mem_both_of_collision hB hne ⟨1, by decide⟩ ⟨1, by decide⟩ hcol
    ⟨of_decide_eq_true he, of_decide_eq_true ho⟩

private theorem length_eq_sum58_occ {B : List (Fin 118)} (hB : IsB14Set 118 B) :
    B.length = sum58 (fun i => indB (occ B i)) := by
  have hsub : ∀ b ∈ B, b ∈ allLifts := by
    intro b hb
    apply mem_allLifts_of_ne b
    · intro h0
      have hnz := hB.2.1 b hb ⟨0, by decide⟩
      simp [h0] at hnz
    · intro h59
      have hnz := hB.2.1 b hb ⟨1, by decide⟩
      simp [h59] at hnz
  rw [length_eq_filter_of_subset allLifts allLifts_nodup B hB.1 hsub]
  unfold allLifts sum58
  rw [flatMap_filter_length B (List.finRange 58)]
  apply listSum_map_congr
  intro i _
  have hnb := not_both_lifts hB i
  unfold occ indB
  cases he : hasEven B i <;> cases ho : hasOdd B i
  · rfl
  · rfl
  · rfl
  · exact absurd ⟨he, ho⟩ hnb

private theorem not_adj_occ {B : List (Fin 118)} (hB : IsB14Set 118 B) (i : Fin 58) :
    indB (occ B i) + indB (occ B (i + 1)) ≤ 1 := by
  have ⟨h1, h2, h3, h4⟩ := adj_collision i
  cases hocc1 : occ B i
  · cases hocc2 : occ B (i + 1) <;> decide
  · cases hocc2 : occ B (i + 1)
    · decide
    · exfalso
      unfold occ at hocc1 hocc2
      rcases Bool.or_eq_true_iff.mp hocc1 with he1 | ho1 <;>
        rcases Bool.or_eq_true_iff.mp hocc2 with he2 | ho2
      · exact not_mem_both_of_collision hB h1.1 ⟨3, by decide⟩ ⟨1, by decide⟩ h1.2
          ⟨of_decide_eq_true he1, of_decide_eq_true he2⟩
      · exact not_mem_both_of_collision hB h2.1 ⟨3, by decide⟩ ⟨1, by decide⟩ h2.2
          ⟨of_decide_eq_true he1, of_decide_eq_true ho2⟩
      · exact not_mem_both_of_collision hB h3.1 ⟨3, by decide⟩ ⟨1, by decide⟩ h3.2
          ⟨of_decide_eq_true ho1, of_decide_eq_true he2⟩
      · exact not_mem_both_of_collision hB h4.1 ⟨3, by decide⟩ ⟨1, by decide⟩ h4.2
          ⟨of_decide_eq_true ho1, of_decide_eq_true ho2⟩

private theorem not_even_and_prev2 {B : List (Fin 118)} (hB : IsB14Set 118 B) (i : Fin 58) :
    hasEven B i = true → occ B (i + 56) = false := by
  intro he
  have ⟨h1, h2⟩ := even_forb2_collision i
  unfold occ
  cases he2 : hasEven B (i + 56) <;> cases ho2 : hasOdd B (i + 56)
  · rfl
  · exact absurd ⟨of_decide_eq_true he, of_decide_eq_true ho2⟩
      (not_mem_both_of_collision hB h2.1 ⟨0, by decide⟩ ⟨3, by decide⟩ h2.2)
  · exact absurd ⟨of_decide_eq_true he, of_decide_eq_true he2⟩
      (not_mem_both_of_collision hB h1.1 ⟨0, by decide⟩ ⟨3, by decide⟩ h1.2)
  · exact absurd ⟨of_decide_eq_true he, of_decide_eq_true he2⟩
      (not_mem_both_of_collision hB h1.1 ⟨0, by decide⟩ ⟨3, by decide⟩ h1.2)

private theorem not_even_and_prev9 {B : List (Fin 118)} (hB : IsB14Set 118 B) (i : Fin 58) :
    hasEven B i = true → occ B (i + 49) = false := by
  intro he
  have ⟨h1, h2⟩ := even_forb9_collision i
  unfold occ
  cases he2 : hasEven B (i + 49) <;> cases ho2 : hasOdd B (i + 49)
  · rfl
  · exact absurd ⟨of_decide_eq_true he, of_decide_eq_true ho2⟩
      (not_mem_both_of_collision hB h2.1 ⟨2, by decide⟩ ⟨1, by decide⟩ h2.2)
  · exact absurd ⟨of_decide_eq_true he, of_decide_eq_true he2⟩
      (not_mem_both_of_collision hB h1.1 ⟨2, by decide⟩ ⟨1, by decide⟩ h1.2)
  · exact absurd ⟨of_decide_eq_true he, of_decide_eq_true he2⟩
      (not_mem_both_of_collision hB h1.1 ⟨2, by decide⟩ ⟨1, by decide⟩ h1.2)

private theorem not_even_and_prev10 {B : List (Fin 118)} (hB : IsB14Set 118 B) (i : Fin 58) :
    hasEven B i = true → occ B (i + 48) = false := by
  intro he
  have ⟨h1, h2⟩ := even_forb10_collision i
  unfold occ
  cases he2 : hasEven B (i + 48) <;> cases ho2 : hasOdd B (i + 48)
  · rfl
  · exact absurd ⟨of_decide_eq_true he, of_decide_eq_true ho2⟩
      (not_mem_both_of_collision hB h2.1 ⟨2, by decide⟩ ⟨3, by decide⟩ h2.2)
  · exact absurd ⟨of_decide_eq_true he, of_decide_eq_true he2⟩
      (not_mem_both_of_collision hB h1.1 ⟨2, by decide⟩ ⟨3, by decide⟩ h1.2)
  · exact absurd ⟨of_decide_eq_true he, of_decide_eq_true he2⟩
      (not_mem_both_of_collision hB h1.1 ⟨2, by decide⟩ ⟨3, by decide⟩ h1.2)

private theorem not_both_odd_plus8 {B : List (Fin 118)} (hB : IsB14Set 118 B) (i : Fin 58) :
    ¬ (hasOdd B i = true ∧ hasOdd B (i + 8) = true) := by
  intro ⟨h1, h2⟩
  have ⟨hne, hcol⟩ := odd_forb8_collision i
  exact not_mem_both_of_collision hB hne ⟨0, by decide⟩ ⟨2, by decide⟩ hcol
    ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩

private def win9 (B : List (Fin 118)) (j : Fin 58) : Nat :=
  indB (occ B j) + indB (occ B (j + 1)) + indB (occ B (j + 2)) +
  indB (occ B (j + 3)) + indB (occ B (j + 4)) + indB (occ B (j + 5)) +
  indB (occ B (j + 6)) + indB (occ B (j + 7)) + indB (occ B (j + 8))

private theorem indB_le_one (b : Bool) : indB b ≤ 1 := by
  cases b <;> decide

private theorem indB_eq_one_iff (b : Bool) : indB b = 1 ↔ b = true := by
  cases b <;> decide

private theorem win9_le_5 {B : List (Fin 118)} (hB : IsB14Set 118 B) (j : Fin 58) :
    win9 B j ≤ 5 := by
  have p0 := not_adj_occ hB j
  have p2 := not_adj_occ hB (j + 2)
  have p4 := not_adj_occ hB (j + 4)
  have p6 := not_adj_occ hB (j + 6)
  have e8 := indB_le_one (occ B (j + 8))
  have h23 : (j + 2) + 1 = j + 3 := by rw [fin58_add_assoc]; rfl
  have h45 : (j + 4) + 1 = j + 5 := by rw [fin58_add_assoc]; rfl
  have h67 : (j + 6) + 1 = j + 7 := by rw [fin58_add_assoc]; rfl
  rw [h23] at p2; rw [h45] at p4; rw [h67] at p6
  unfold win9
  omega

private theorem win9_eq_5_implies_shift48_le_3 {B : List (Fin 118)} (hB : IsB14Set 118 B)
    (j : Fin 58) (hw : win9 B j = 5) :
    win9 B (j + 48) ≤ 3 := by
  -- Extract all 8 adjacent-pair bounds inside [j..j+8]
  have p0 := not_adj_occ hB j
  have p1 := not_adj_occ hB (j + 1)
  have p2 := not_adj_occ hB (j + 2)
  have p3 := not_adj_occ hB (j + 3)
  have p4 := not_adj_occ hB (j + 4)
  have p5 := not_adj_occ hB (j + 5)
  have p6 := not_adj_occ hB (j + 6)
  have p7 := not_adj_occ hB (j + 7)
  have h12 : (j + 1) + 1 = j + 2 := by rw [fin58_add_assoc]; rfl
  have h23 : (j + 2) + 1 = j + 3 := by rw [fin58_add_assoc]; rfl
  have h34 : (j + 3) + 1 = j + 4 := by rw [fin58_add_assoc]; rfl
  have h45 : (j + 4) + 1 = j + 5 := by rw [fin58_add_assoc]; rfl
  have h56 : (j + 5) + 1 = j + 6 := by rw [fin58_add_assoc]; rfl
  have h67 : (j + 6) + 1 = j + 7 := by rw [fin58_add_assoc]; rfl
  have h78 : (j + 7) + 1 = j + 8 := by rw [fin58_add_assoc]; rfl
  rw [h12] at p1; rw [h23] at p2; rw [h34] at p3; rw [h45] at p4
  rw [h56] at p5; rw [h67] at p6; rw [h78] at p7
  have b0 := indB_le_one (occ B j)
  have b1 := indB_le_one (occ B (j + 1))
  have b2 := indB_le_one (occ B (j + 2))
  have b3 := indB_le_one (occ B (j + 3))
  have b4 := indB_le_one (occ B (j + 4))
  have b5 := indB_le_one (occ B (j + 5))
  have b6 := indB_le_one (occ B (j + 6))
  have b7 := indB_le_one (occ B (j + 7))
  have b8 := indB_le_one (occ B (j + 8))
  -- From win9 B j = 5 and the 8 adjacent-pair bounds, j, j+2, j+4, j+6, j+8 must all be occupied
  unfold win9 at hw
  have hocc0 : occ B j = true := (indB_eq_one_iff _).mp (by omega)
  have hocc2 : occ B (j + 2) = true := (indB_eq_one_iff _).mp (by omega)
  have hocc4 : occ B (j + 4) = true := (indB_eq_one_iff _).mp (by omega)
  have hocc6 : occ B (j + 6) = true := (indB_eq_one_iff _).mp (by omega)
  have hocc8 : occ B (j + 8) = true := (indB_eq_one_iff _).mp (by omega)
  -- Helper: if occ (x - 2) = true and occ x = true, then hasOdd x = true
  have odd_of_prev2 : ∀ x : Fin 58, occ B (x + 56) = true → occ B x = true → hasOdd B x = true := by
    intro x hprev hx
    unfold occ at hx
    cases he : hasEven B x
    · simp [he] at hx; exact hx
    · have hf := not_even_and_prev2 hB x he
      rw [hf] at hprev; cases hprev
  have h8_prev : (j + 8) + 56 = j + 6 := by rw [fin58_add_assoc]; rfl
  have hodd8 : hasOdd B (j + 8) = true := odd_of_prev2 (j + 8) (by rw [h8_prev]; exact hocc6) hocc8
  -- Since hasOdd (j+8) = true and occ j = true, j must be even
  have heven0 : hasEven B j = true := by
    unfold occ at hocc0
    cases he : hasEven B j
    · simp [he] at hocc0
      exact absurd ⟨hocc0, hodd8⟩ (not_both_odd_plus8 hB j)
    · rfl
  -- Even lift at j forbids j+48, j+49, j+56
  have hf48 : occ B (j + 48) = false := not_even_and_prev10 hB j heven0
  have hf49 : occ B (j + 49) = false := not_even_and_prev9 hB j heven0
  have hf56 : occ B (j + 56) = false := not_even_and_prev2 hB j heven0
  -- Window at j+48 has indices j+48..j+56; 48, 49, 56 are 0, leaving 3 adjacent pairs
  have e49 : (j + 48) + 1 = j + 49 := by rw [fin58_add_assoc]; rfl
  have e56 : (j + 48) + 8 = j + 56 := by rw [fin58_add_assoc]; rfl
  unfold win9
  rw [e49, e56, hf48, hf49, hf56]
  have z0 : indB false = 0 := rfl
  rw [z0]
  have k23 : ((j + 48) + 2) + 1 = (j + 48) + 3 := by rw [fin58_add_assoc]; rfl
  have k45 : ((j + 48) + 4) + 1 = (j + 48) + 5 := by rw [fin58_add_assoc]; rfl
  have k67 : ((j + 48) + 6) + 1 = (j + 48) + 7 := by rw [fin58_add_assoc]; rfl
  have r2 := not_adj_occ hB ((j + 48) + 2)
  have r4 := not_adj_occ hB ((j + 48) + 4)
  have r6 := not_adj_occ hB ((j + 48) + 6)
  rw [k23] at r2
  rw [k45] at r4
  rw [k67] at r6
  omega

private theorem sum58_win9 (B : List (Fin 118)) :
    sum58 (win9 B) = 9 * sum58 (fun i => indB (occ B i)) := by
  unfold win9
  repeat rw [sum58_add]
  have s1 := sum58_shift 1 (fun i => indB (occ B i))
  have s2 := sum58_shift 2 (fun i => indB (occ B i))
  have s3 := sum58_shift 3 (fun i => indB (occ B i))
  have s4 := sum58_shift 4 (fun i => indB (occ B i))
  have s5 := sum58_shift 5 (fun i => indB (occ B i))
  have s6 := sum58_shift 6 (fun i => indB (occ B i))
  have s7 := sum58_shift 7 (fun i => indB (occ B i))
  have s8 := sum58_shift 8 (fun i => indB (occ B i))
  rw [s1, s2, s3, s4, s5, s6, s7, s8]
  omega

/-- **Unconditional Upper Bound `M₄(118) ≤ 25` (all lifts, no parity restriction):**
Every `B₁[4](118)` set `B ⊆ ℤ/118ℤ` has cardinality at most `25`. -/
theorem m4_118_upper_bound (B : List (Fin 118)) (hB : IsB14Set 118 B) :
    B.length ≤ 25 := by
  let f : Fin 58 → Nat := fun j => if win9 B j = 5 then 1 else 0
  let g : Fin 58 → Nat := fun j => if win9 B j ≤ 3 then 1 else 0
  have hpoint : ∀ j ∈ List.finRange 58, win9 B j + g j ≤ 4 + f j := by
    intro j _
    have hle := win9_le_5 hB j
    dsimp only [f, g]
    split <;> split <;> omega
  have hpair : ∀ j ∈ List.finRange 58, f j ≤ g (j + 48) := by
    intro j _
    dsimp only [f, g]
    split
    · rename_i hw5
      have h3 := win9_eq_5_implies_shift48_le_3 hB j hw5
      simp [h3]
    · exact Nat.zero_le _
  have hsum1 : sum58 (win9 B) + sum58 g ≤ 4 * 58 + sum58 f := by
    have hle := listSum_map_le (List.finRange 58) (fun j => win9 B j + g j) (fun j => 4 + f j) hpoint
    rw [listSum_map_add, listSum_map_add, listSum_map_const] at hle
    have hlen : (List.finRange 58).length = 58 := by decide
    rw [hlen] at hle
    exact hle
  have hsum2 : sum58 f ≤ sum58 g := by
    have hle : sum58 f ≤ sum58 (fun j => g (j + 48)) :=
      listSum_map_le (List.finRange 58) f (fun j => g (j + 48)) hpair
    rwa [sum58_shift 48 g] at hle
  have h9 : sum58 (win9 B) = 9 * B.length := by
    rw [sum58_win9, length_eq_sum58_occ hB]
  omega

/-- **Exact Determination `M₄(118) = 25`:**
There exists a `B₁[4](118)` set of cardinality `25`, and every `B₁[4](118)` set in `ℤ/118ℤ`
has cardinality at most `25`. -/
theorem m4_118_exact :
    (∃ B : List (Fin 118), IsB14Set 118 B ∧ B.length = 25) ∧
    (∀ B : List (Fin 118), IsB14Set 118 B → B.length ≤ 25) :=
  ⟨⟨witness59_25, witness59_25_valid.1, witness59_25_valid.2.1⟩, m4_118_upper_bound⟩

end XieLuoB14AsymmetricCode
