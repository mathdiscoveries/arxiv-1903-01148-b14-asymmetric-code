/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XieLuoB14AsymmetricCode.Defs

/-!
# Pure-Kernel Zero-Mathlib Proof of Lemma 4.1 (Odd-Lift Layer Criterion)

Proves `odd_layer_criterion` with zero `sorry`, zero `native_decide`, and standard axioms only.
-/

@[expose] public section

namespace XieLuoB14AsymmetricCode

/-! ### Self-contained helpers for odd residues modulo `118` -/

private def modPow3_59 : Nat → Nat
  | 0 => 1
  | k + 1 => (3 * modPow3_59 k) % 59

private theorem modPow3_59_eq (k : Nat) : modPow3_59 k = (3 ^ k) % 59 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [modPow3_59, ih, Nat.pow_succ, Nat.mul_comm]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_comm]

private def layerMod59 (eps : Fin 2) (a : Fin 29) : Nat :=
  (2 ^ eps.val * modPow3_59 a.val) % 59

private theorem layerMod59_eq (eps : Fin 2) (a : Fin 29) :
    layerMod59 eps a = (2 ^ eps.val * 3 ^ a.val) % 59 := by
  unfold layerMod59
  rw [modPow3_59_eq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem layerMod59_lt (eps : Fin 2) (a : Fin 29) : layerMod59 eps a < 59 :=
  Nat.mod_lt _ (by decide)

private def oddRes (eps : Fin 2) (a : Fin 29) : Fin 118 :=
  let r := layerMod59 eps a
  if r % 2 = 1 then
    ⟨r, Nat.lt_trans (layerMod59_lt eps a) (by decide)⟩
  else
    ⟨r + 59, by have := layerMod59_lt eps a; omega⟩

private theorem oddRes_mod59 (eps : Fin 2) (a : Fin 29) :
    (oddRes eps a).val % 59 = (2 ^ eps.val * 3 ^ a.val) % 59 := by
  rw [← layerMod59_eq]
  unfold oddRes
  dsimp only
  have hlt := layerMod59_lt eps a
  by_cases h : layerMod59 eps a % 2 = 1 <;> simp [h] <;> omega

private theorem oddRes_odd_ne59 (eps : Fin 2) (a : Fin 29) :
    (oddRes eps a).val % 2 = 1 ∧ (oddRes eps a).val ≠ 59 := by
  have hall : (List.finRange 2).all (fun e =>
      (List.finRange 29).all (fun k =>
        decide ((oddRes e k).val % 2 = 1) && decide ((oddRes e k).val ≠ 59))) = true := by
    decide
  have h1 := List.all_eq_true.mp hall eps (List.mem_finRange eps)
  have h2 := List.all_eq_true.mp h1 a (List.mem_finRange a)
  simpa [Bool.and_eq_true, decide_eq_true_eq] using h2

private theorem odd_eq_of_mod59 {b₁ b₂ : Fin 118}
    (h1 : b₁.val % 2 = 1) (h2 : b₂.val % 2 = 1)
    (hm : b₁.val % 59 = b₂.val % 59) : b₁ = b₂ := by
  apply Fin.ext
  omega

private theorem mem_oddLayer_iff (B : List (Fin 118))
    (hodd : ∀ b ∈ B, b.val % 2 = 1 ∧ b.val ≠ 59) (eps : Fin 2) (a : Fin 29) :
    a ∈ oddLayer eps B ↔ oddRes eps a ∈ B := by
  unfold oddLayer
  simp only [List.mem_filter, List.mem_finRange, true_and, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨b, hb, hmod⟩
    have hbo := (hodd b hb).1
    have hro := (oddRes_odd_ne59 eps a).1
    have hrm := oddRes_mod59 eps a
    have heq : b = oddRes eps a := odd_eq_of_mod59 hbo hro (hmod.trans hrm.symm)
    rw [← heq]
    exact hb
  · intro hmem
    exact ⟨oddRes eps a, hmem, oddRes_mod59 eps a⟩

private def nodupBoolL : List (Fin 118) → Bool
  | [] => true
  | x :: xs => xs.all (fun y => decide (x ≠ y)) && nodupBoolL xs

private theorem nodup_of_nodupBoolL :
    ∀ (l : List (Fin 118)), nodupBoolL l = true → l.Nodup
  | [], _ => List.Pairwise.nil
  | x :: xs, h => by
    unfold nodupBoolL at h
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact List.Pairwise.cons h.1 (nodup_of_nodupBoolL xs h.2)

private def allOddRes : List (Fin 118) :=
  (List.finRange 29).map (oddRes 0) ++ (List.finRange 29).map (oddRes 1)

private theorem allOddRes_nodup : allOddRes.Nodup :=
  nodup_of_nodupBoolL allOddRes (by decide)

private theorem mem_allOddRes_of_odd (b : Fin 118) (ho : b.val % 2 = 1) (h59 : b.val ≠ 59) :
    b ∈ allOddRes := by
  have hall : (List.finRange 118).all (fun x =>
      !(decide (x.val % 2 = 1) && decide (x.val ≠ 59)) || decide (x ∈ allOddRes)) = true := by
    decide
  have h := List.all_eq_true.mp hall b (List.mem_finRange b)
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, decide_eq_true_eq] at h
  rcases h with (hno | h59') | hmem
  · exact absurd ho hno
  · exact absurd h59 h59'
  · exact hmem

private theorem filter_congr_L {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = q x) : l.filter p = l.filter q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, h x (List.Mem.head _),
      ih (fun y hy => h y (List.Mem.tail _ hy))]

private theorem filter_false_len_L {α : Type} (l : List α) :
    (l.filter (fun _ => false)).length = 0 := by
  induction l with
  | nil => rfl
  | cons _ xs ih => simp [ih]

private theorem filter_length_cons_L {α : Type} [DecidableEq α]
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
          apply filter_congr_L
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
        have ih := filter_length_cons_L x xs hx us hnd_us hmem_us
        have heq_u : decide (u ∈ x :: xs) = decide (u ∈ xs) := by
          simp [List.mem_cons, hux]
        simp only [List.filter_cons, heq_u]
        cases hdu : decide (u ∈ xs) <;>
          simp only [Bool.false_eq_true, ite_true, ite_false, List.length_cons] <;>
          omega

private theorem length_eq_filter_L {α : Type} [DecidableEq α]
    (U : List α) (hU : U.Nodup) :
    ∀ (B : List α), B.Nodup → (∀ x ∈ B, x ∈ U) →
      B.length = (U.filter (fun u => decide (u ∈ B))).length
  | [], _, _ => by
    change 0 = (U.filter (fun u => decide (u ∈ ([] : List α)))).length
    have : U.filter (fun u => decide (u ∈ ([] : List α))) = U.filter (fun _ => false) := by
      apply filter_congr_L; intro _ _; rfl
    rw [this, filter_false_len_L]
  | x :: xs, hnd, hsub => by
    cases hnd with
    | cons hnx hnd_xs =>
      have hx_not_in : x ∉ xs := fun h => hnx x h rfl
      have h1 := filter_length_cons_L x xs hx_not_in U hU (hsub x (List.Mem.head _))
      have h2 := length_eq_filter_L U hU xs hnd_xs (fun y hy => hsub y (List.Mem.tail _ hy))
      simp only [List.length_cons]
      omega

private theorem map_filter_length {α β : Type} (l : List α) (f : α → β) (p : β → Bool) :
    ((l.map f).filter p).length = (l.filter (fun a => p (f a))).length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.filter_cons]
    cases p (f x) <;> simp [ih]

private theorem oddLayer_length_sum (B : List (Fin 118))
    (hnd : B.Nodup) (hodd : ∀ b ∈ B, b.val % 2 = 1 ∧ b.val ≠ 59) :
    B.length = (oddLayer 0 B).length + (oddLayer 1 B).length := by
  have hsub : ∀ b ∈ B, b ∈ allOddRes := fun b hb =>
    mem_allOddRes_of_odd b (hodd b hb).1 (hodd b hb).2
  rw [length_eq_filter_L allOddRes allOddRes_nodup B hnd hsub]
  unfold allOddRes
  rw [List.filter_append, List.length_append, map_filter_length, map_filter_length]
  have hcongr : ∀ eps : Fin 2,
      (List.finRange 29).filter (fun a => decide (oddRes eps a ∈ B)) = oddLayer eps B := by
    intro eps
    unfold oddLayer
    apply filter_congr_L
    intro a _
    have hiff := mem_oddLayer_iff B hodd eps a
    unfold oddLayer at hiff
    simp only [List.mem_filter, List.mem_finRange, true_and] at hiff
    cases hb : B.any (fun b => b.val % 59 == (2 ^ eps.val * 3 ^ a.val) % 59)
    · exact decide_eq_false (fun hmem => by
        have := hiff.mpr hmem; rw [hb] at this; cases this)
    · exact decide_eq_true (hiff.mp hb)
  rw [hcongr 0, hcongr 1]

/-! ### Arithmetic identities on `oddRes` (each 29 cases by pure-kernel `decide`) -/

private theorem oddRes_nonzero_syndromes (eps : Fin 2) (a : Fin 29) (e : Fin 4) :
    ((e.val + 1) * (oddRes eps a).val) % 118 ≠ 0 := by
  have hall : (List.finRange 2).all (fun ep =>
      (List.finRange 29).all (fun k =>
        (List.finRange 4).all (fun m =>
          decide (((m.val + 1) * (oddRes ep k).val) % 118 ≠ 0)))) = true := by
    decide
  have h1 := List.all_eq_true.mp hall eps (List.mem_finRange eps)
  have h2 := List.all_eq_true.mp h1 a (List.mem_finRange a)
  have h3 := List.all_eq_true.mp h2 e (List.mem_finRange e)
  exact of_decide_eq_true h3

private theorem oddRes_mul3 (eps : Fin 2) (a : Fin 29) :
    oddRes eps a ≠ oddRes eps (a + 1) ∧
    (3 * (oddRes eps a).val) % 118 = (1 * (oddRes eps (a + 1)).val) % 118 := by
  have hall : (List.finRange 2).all (fun ep =>
      (List.finRange 29).all (fun k =>
        decide (oddRes ep k ≠ oddRes ep (k + 1)) &&
        decide ((3 * (oddRes ep k).val) % 118 = (1 * (oddRes ep (k + 1)).val) % 118))) = true := by
    decide
  have h1 := List.all_eq_true.mp hall eps (List.mem_finRange eps)
  have h2 := List.all_eq_true.mp h1 a (List.mem_finRange a)
  simpa [Bool.and_eq_true, decide_eq_true_eq] using h2

private theorem oddRes_mul2_layer0 (a : Fin 29) :
    oddRes 0 a ≠ oddRes 1 a ∧
    (4 * (oddRes 0 a).val) % 118 = (2 * (oddRes 1 a).val) % 118 := by
  have hall : (List.finRange 29).all (fun k =>
      decide (oddRes 0 k ≠ oddRes 1 k) &&
      decide ((4 * (oddRes 0 k).val) % 118 = (2 * (oddRes 1 k).val) % 118)) = true := by
    decide
  have h := List.all_eq_true.mp hall a (List.mem_finRange a)
  simpa [Bool.and_eq_true, decide_eq_true_eq] using h

private theorem oddRes_mul2_layer1 (a : Fin 29) :
    oddRes 1 a ≠ oddRes 0 (a + 7) ∧
    (4 * (oddRes 1 a).val) % 118 = (2 * (oddRes 0 (a + 7)).val) % 118 := by
  have hall : (List.finRange 29).all (fun k =>
      decide (oddRes 1 k ≠ oddRes 0 (k + 7)) &&
      decide ((4 * (oddRes 1 k).val) % 118 = (2 * (oddRes 0 (k + 7)).val) % 118)) = true := by
    decide
  have h := List.all_eq_true.mp hall a (List.mem_finRange a)
  simpa [Bool.and_eq_true, decide_eq_true_eq] using h

private theorem oddRes_inj {e₁ e₂ : Fin 2} {a₁ a₂ : Fin 29}
    (h : oddRes e₁ a₁ = oddRes e₂ a₂) : e₁ = e₂ ∧ a₁ = a₂ := by
  have hall : (List.finRange 2).all (fun ep1 =>
      (List.finRange 29).all (fun k1 =>
        (List.finRange 2).all (fun ep2 =>
          (List.finRange 29).all (fun k2 =>
            decide (oddRes ep1 k1 ≠ oddRes ep2 k2) ||
              (decide (ep1 = ep2) && decide (k1 = k2)))))) = true := by
    decide
  have h1 := List.all_eq_true.mp hall e₁ (List.mem_finRange e₁)
  have h2 := List.all_eq_true.mp h1 a₁ (List.mem_finRange a₁)
  have h3 := List.all_eq_true.mp h2 e₂ (List.mem_finRange e₂)
  have h4 := List.all_eq_true.mp h3 a₂ (List.mem_finRange a₂)
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h4
  rcases h4 with hne | heq
  · exact absurd h hne
  · exact heq

private theorem oddRes_exists_of_odd (b : Fin 118) (ho : b.val % 2 = 1) (h59 : b.val ≠ 59) :
    ∃ (eps : Fin 2) (a : Fin 29), b = oddRes eps a := by
  have hmem := mem_allOddRes_of_odd b ho h59
  unfold allOddRes at hmem
  rw [List.mem_append] at hmem
  rcases hmem with h0 | h1
  · rw [List.mem_map] at h0
    rcases h0 with ⟨a, _, ha⟩
    exact ⟨0, a, ha.symm⟩
  · rw [List.mem_map] at h1
    rcases h1 with ⟨a, _, ha⟩
    exact ⟨1, a, ha.symm⟩

private theorem mod2_of_mod118 {a b : Nat} (h : a % 118 = b % 118) : a % 2 = b % 2 := by
  omega

private theorem mod59_of_mod118 {a b : Nat} (h : a % 118 = b % 118) : a % 59 = b % 59 := by
  omega

private theorem mul_cancel_odd {x y : Fin 118} (hx : x.val % 2 = 1) (hy : y.val % 2 = 1)
    (e : Fin 4) (heq : ((e.val + 1) * x.val) % 118 = ((e.val + 1) * y.val) % 118) :
    x = y := by
  have hmod59 : ((e.val + 1) * x.val) % 59 = ((e.val + 1) * y.val) % 59 := mod59_of_mod118 heq
  apply odd_eq_of_mod59 hx hy
  rcases e with ⟨ev, hev⟩
  dsimp only at hmod59
  match ev, hev with
  | 0, _ =>
    change (1 * x.val) % 59 = (1 * y.val) % 59 at hmod59
    omega
  | 1, _ =>
    change (2 * x.val) % 59 = (2 * y.val) % 59 at hmod59
    -- Multiply both sides by 30 (since 2 * 30 = 60 ≡ 1 mod 59)
    have h1 : (30 * (2 * x.val)) % 59 = (30 * (2 * y.val)) % 59 := by
      rw [Nat.mul_mod, hmod59, ← Nat.mul_mod]
    omega
  | 2, _ =>
    change (3 * x.val) % 59 = (3 * y.val) % 59 at hmod59
    -- Multiply both sides by 20 (since 3 * 20 = 60 ≡ 1 mod 59)
    have h1 : (20 * (3 * x.val)) % 59 = (20 * (3 * y.val)) % 59 := by
      rw [Nat.mul_mod, hmod59, ← Nat.mul_mod]
    omega
  | 3, _ =>
    change (4 * x.val) % 59 = (4 * y.val) % 59 at hmod59
    -- Multiply both sides by 15 (since 4 * 15 = 60 ≡ 1 mod 59)
    have h1 : (15 * (4 * x.val)) % 59 = (15 * (4 * y.val)) % 59 := by
      rw [Nat.mul_mod, hmod59, ← Nat.mul_mod]
    omega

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
  refine ⟨oddLayer_length_sum B hnd hodd, ?_⟩
  constructor
  · intro hB
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro a ha ha1
      have h1 := (mem_oddLayer_iff B hodd 0 a).mp ha
      have h2 := (mem_oddLayer_iff B hodd 0 (a + 1)).mp ha1
      have ⟨hne, hcol⟩ := oddRes_mul3 0 a
      exact hne (hB.2.2 _ h1 _ h2 ⟨2, by decide⟩ ⟨0, by decide⟩ hcol).1
    · intro a ha ha1
      have h1 := (mem_oddLayer_iff B hodd 1 a).mp ha
      have h2 := (mem_oddLayer_iff B hodd 1 (a + 1)).mp ha1
      have ⟨hne, hcol⟩ := oddRes_mul3 1 a
      exact hne (hB.2.2 _ h1 _ h2 ⟨2, by decide⟩ ⟨0, by decide⟩ hcol).1
    · intro a ha0 ha1
      have h1 := (mem_oddLayer_iff B hodd 0 a).mp ha0
      have h2 := (mem_oddLayer_iff B hodd 1 a).mp ha1
      have ⟨hne, hcol⟩ := oddRes_mul2_layer0 a
      exact hne (hB.2.2 _ h1 _ h2 ⟨3, by decide⟩ ⟨1, by decide⟩ hcol).1
    · intro a ha1 ha0
      have h1 := (mem_oddLayer_iff B hodd 1 a).mp ha1
      have h2 := (mem_oddLayer_iff B hodd 0 (a + 7)).mp ha0
      have ⟨hne, hcol⟩ := oddRes_mul2_layer1 a
      exact hne (hB.2.2 _ h1 _ h2 ⟨3, by decide⟩ ⟨1, by decide⟩ hcol).1
  · rintro ⟨⟨h01, h11⟩, ⟨h0x1, h1x7⟩⟩
    refine ⟨hnd, ?_, ?_⟩
    · intro b hb e
      rcases oddRes_exists_of_odd b (hodd b hb).1 (hodd b hb).2 with ⟨eps, a, rfl⟩
      exact oddRes_nonzero_syndromes eps a e
    · intro b₁ hb₁ b₂ hb₂ e₁ e₂ heq
      have ho₁ := (hodd b₁ hb₁).1
      have ho₂ := (hodd b₂ hb₂).1
      by_cases he : e₁ = e₂
      · subst he
        exact ⟨mul_cancel_odd ho₁ ho₂ e₁ heq, rfl⟩
      · rcases oddRes_exists_of_odd b₁ ho₁ (hodd b₁ hb₁).2 with ⟨ep₁, a₁, rfl⟩
        rcases oddRes_exists_of_odd b₂ ho₂ (hodd b₂ hb₂).2 with ⟨ep₂, a₂, rfl⟩
        have hm₁ : a₁ ∈ oddLayer ep₁ B := (mem_oddLayer_iff B hodd ep₁ a₁).mpr hb₁
        have hm₂ : a₂ ∈ oddLayer ep₂ B := (mem_oddLayer_iff B hodd ep₂ a₂).mpr hb₂
        -- Case split on (e₁, e₂) : Fin 4 × Fin 4
        rcases e₁ with ⟨v₁, hv₁⟩
        rcases e₂ with ⟨v₂, hv₂⟩
        dsimp only at heq
        have hpar : ((v₁ + 1) * (oddRes ep₁ a₁).val) % 2 = ((v₂ + 1) * (oddRes ep₂ a₂).val) % 2 :=
          mod2_of_mod118 heq
        match v₁, hv₁, v₂, hv₂ with
        | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ => exact absurd rfl he
        | 0, _, 1, _ | 0, _, 3, _ | 2, _, 1, _ | 2, _, 3, _
        | 1, _, 0, _ | 1, _, 2, _ | 3, _, 0, _ | 3, _, 2, _ =>
          -- One side is odd, the other is even
          simp only [Nat.zero_add, Nat.reduceAdd] at hpar
          omega
        | 2, _, 0, _ =>
          -- 3 * oddRes ep₁ a₁ ≡ 1 * oddRes ep₂ a₂ (mod 118) -> oddRes ep₁ (a₁ + 1) = oddRes ep₂ a₂
          have h3 := (oddRes_mul3 ep₁ a₁).2
          have hEq : oddRes ep₁ (a₁ + 1) = oddRes ep₂ a₂ :=
            mul_cancel_odd (oddRes_odd_ne59 ep₁ (a₁ + 1)).1 ho₂ ⟨0, by decide⟩ (h3.symm.trans heq)
          have ⟨hep, ha⟩ := oddRes_inj hEq
          subst hep; subst ha
          rcases ep₁ with ⟨ev, hev⟩
          match ev, hev with
          | 0, _ => exact absurd hm₂ (h01 a₁ hm₁)
          | 1, _ => exact absurd hm₂ (h11 a₁ hm₁)
        | 0, _, 2, _ =>
          have h3 := (oddRes_mul3 ep₂ a₂).2
          have hEq : oddRes ep₂ (a₂ + 1) = oddRes ep₁ a₁ :=
            mul_cancel_odd (oddRes_odd_ne59 ep₂ (a₂ + 1)).1 ho₁ ⟨0, by decide⟩ (h3.symm.trans heq.symm)
          have ⟨hep, ha⟩ := oddRes_inj hEq
          subst hep; subst ha
          rcases ep₂ with ⟨ev, hev⟩
          match ev, hev with
          | 0, _ => exact absurd hm₁ (h01 a₂ hm₂)
          | 1, _ => exact absurd hm₁ (h11 a₂ hm₂)
        | 3, _, 1, _ =>
          -- 4 * oddRes ep₁ a₁ ≡ 2 * oddRes ep₂ a₂ (mod 118)
          rcases ep₁ with ⟨ev, hev⟩
          match ev, hev with
          | 0, _ =>
            have h2 := (oddRes_mul2_layer0 a₁).2
            have hEq : oddRes 1 a₁ = oddRes ep₂ a₂ :=
              mul_cancel_odd (oddRes_odd_ne59 1 a₁).1 ho₂ ⟨1, by decide⟩ (h2.symm.trans heq)
            have ⟨hep, ha⟩ := oddRes_inj hEq
            subst hep; subst ha
            exact absurd hm₂ (h0x1 a₁ hm₁)
          | 1, _ =>
            have h2 := (oddRes_mul2_layer1 a₁).2
            have hEq : oddRes 0 (a₁ + 7) = oddRes ep₂ a₂ :=
              mul_cancel_odd (oddRes_odd_ne59 0 (a₁ + 7)).1 ho₂ ⟨1, by decide⟩ (h2.symm.trans heq)
            have ⟨hep, ha⟩ := oddRes_inj hEq
            subst hep; subst ha
            exact absurd hm₂ (h1x7 a₁ hm₁)
        | 1, _, 3, _ =>
          rcases ep₂ with ⟨ev, hev⟩
          match ev, hev with
          | 0, _ =>
            have h2 := (oddRes_mul2_layer0 a₂).2
            have hEq : oddRes 1 a₂ = oddRes ep₁ a₁ :=
              mul_cancel_odd (oddRes_odd_ne59 1 a₂).1 ho₁ ⟨1, by decide⟩ (h2.symm.trans heq.symm)
            have ⟨hep, ha⟩ := oddRes_inj hEq
            subst hep; subst ha
            exact absurd hm₁ (h0x1 a₂ hm₂)
          | 1, _ =>
            have h2 := (oddRes_mul2_layer1 a₂).2
            have hEq : oddRes 0 (a₂ + 7) = oddRes ep₁ a₁ :=
              mul_cancel_odd (oddRes_odd_ne59 0 (a₂ + 7)).1 ho₁ ⟨1, by decide⟩ (h2.symm.trans heq.symm)
            have ⟨hep, ha⟩ := oddRes_inj hEq
            subst hep; subst ha
            exact absurd hm₁ (h1x7 a₂ hm₂)

end XieLuoB14AsymmetricCode
