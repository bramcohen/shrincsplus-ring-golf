import ShrincsGolf.Riscv

/-! UNTESTED. Additive upper bounds for `Execution.charge`: charging a prefix of `cycles` and
`blocks` onto a suffix result bounded by `C` and `K` gives results bounded by `cycles + C` and
`blocks + K`, whatever the exit. -/

namespace ShrincsGolf.Riscv

theorem Execution.charge_cycles_le {r : Execution} {C K cycles blocks : Nat}
    (hc : r.cycles ≤ C) (_hk : r.compressions ≤ K) :
    (r.charge cycles blocks).cycles ≤ cycles + C := by
  unfold Execution.charge
  simp only
  omega

theorem Execution.charge_compressions_le {r : Execution} {C K cycles blocks : Nat}
    (_hc : r.cycles ≤ C) (hk : r.compressions ≤ K) :
    (r.charge cycles blocks).compressions ≤ blocks + K := by
  unfold Execution.charge
  simp only
  omega

theorem Execution.charge_exit (r : Execution) (cycles blocks : Nat) :
    (r.charge cycles blocks).exit = r.exit := rfl

#print axioms Execution.charge_cycles_le
#print axioms Execution.charge_compressions_le
end ShrincsGolf.Riscv
