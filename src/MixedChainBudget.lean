import MixedChainCost

/-! Insert the mixed chain allowances into the verifier's actual
four-layer tail. Any caller overhead above the chain allowance stays
in the remaining bill. A digest that stops needs no layer witnesses. -/

namespace Alias29.U2752.VerifyChains.Mixed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 VerifyStages
open VerifyPlan (candidate)
set_option autoImplicit false

variable {im : Image} {col row : Nat} {A : Boundary}

/-- All stages after the digest except the four chain stages. -/
def other (x : Tail im candidate col row A) :=
  x.ring.ordinary + x.root.ordinary + x.finish.ordinary +
  (x.ht0.leaf.ordinary + x.ht0.path.ordinary) +
  (x.ht1.leaf.ordinary + x.ht1.path.ordinary) +
  (x.ht2.leaf.ordinary + x.ht2.path.ordinary) +
  (x.ht3.leaf.ordinary + x.ht3.path.ordinary)

/-- Keep any excess over each layer's own allowance. Spare cycles
on one layer do not enter this bound for another layer. -/
def remaining (k : Nat) (x : Tail im candidate col row A) :=
  other x +
  (x.ht0.chains.ordinary - cap false k 0) +
  (x.ht1.chains.ordinary - cap false k 1) +
  (x.ht2.chains.ordinary - cap false k 2) +
  (x.ht3.chains.ordinary - cap false k 3)

theorem caller {n k before after setup finish : Nat} {i : Fin 4}
    (hn : n < Uniform2752.CountScreen.newNX i.val) :
    let r := Uniform2752.CountScreen.layer i.val
    let d := Uniform2752.CountScreen.unrank r n
    let actual := Charges.total ⟨before+17,21,5+after⟩ r.plain (front (r:=r) d) +
      Charges.total ⟨setup,k+21,1+finish⟩ 9 (back (r:=r) d)
    actual - cap false k i ≤ r.plain * (before+after) + 9 * (setup+finish) := by
  dsimp only
  rw [with_caller]
  have := decoded k hn
  omega

theorem tail_bound (k : Nat) (x : Tail im candidate col row A) :
    x.ordinary ≤ remaining k x + maximum false k := by
  have sum : cap false k 0 + (cap false k 1 + (cap false k 2 + cap false k 3)) =
      maximum false k := by
    rw [← cap_sum]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, Nat.add_zero]
    rfl
  simp only [Tail.ordinary, Layer.stage, Stage.layer, remaining, other]
  omega

/-- At the full 2,257-block allowance. The selector charge k may
depend on the continuing branch. No signer screen is used. -/
theorem obligations {s : MachineState} {b o : Nat}
    (hb : b ≤ 1) (digestRun : Segment im A s b o) (first : o ≤ 256990)
    (next : ∀ t, A t → ∃ (col row k : Nat) (pre : Boundary)
      (x : Tail im candidate col row pre),
      pre t ∧ o + remaining k x + maximum false k ≤ 256990) :
    Obligations im candidate s 256990 := by
  refine ⟨A, b, o, 256990 - o, hb, digestRun, by omega, ?_⟩
  intro t ht
  obtain ⟨c, r, k, pre, x, good, budget⟩ := next t ht
  have := tail_bound k x
  exact ⟨c, r, pre, x, good, by omega⟩

theorem five (o : Nat) (x : Tail im candidate col row A) :
    o + remaining 5 x + maximum false 5 ≤ 256990 ↔ o + remaining 5 x ≤ 212827 := by
  rw [reference.1]
  omega

theorem two (o : Nat) (x : Tail im candidate col row A) :
    o + remaining 2 x + maximum false 2 ≤ 256990 ↔ o + remaining 2 x ≤ 217702 := by
  rw [reference.2.2.1]
  omega

#print axioms caller
#print axioms tail_bound
#print axioms obligations
#print axioms five
#print axioms two
end Alias29.U2752.VerifyChains.Mixed
