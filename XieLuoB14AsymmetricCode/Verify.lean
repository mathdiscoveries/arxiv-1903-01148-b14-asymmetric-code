/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import XieLuoB14AsymmetricCode

/-!
# Axiom Verification (`XieLuoB14AsymmetricCode.Verify`)

Audits all seven theorems compared in `comparator.json` via `#print axioms`.
-/

#print axioms XieLuoB14AsymmetricCode.xie_luo_b14_thm8_tight_false
#print axioms XieLuoB14AsymmetricCode.witness59_19_valid
#print axioms XieLuoB14AsymmetricCode.witness59_25_valid
#print axioms XieLuoB14AsymmetricCode.prime59_satisfies_thm8_part2_hyps
#print axioms XieLuoB14AsymmetricCode.m4_118_upper_bound
#print axioms XieLuoB14AsymmetricCode.m4_118_exact
#print axioms XieLuoB14AsymmetricCode.odd_layer_criterion
