import Uniform2754ChainWarmProofTraceStream
import Uniform2754LightJointStrip

/-! UNTESTED. Use the stream's certified occupancy and debt at every
stage. After the initial stage the clip removes every ordinary column
with k+x above nine, independently of the supplied stream cache. -/
namespace Uniform2754.LightNumericBill
open WarmCore.Intake WarmCore.Intake.Light Uniform2754.LightCountBill

structure TraceRows (z : Setup) where
  seen : Fin 7 → Occupancy
  debt : Fin 7 → Nat → Nat
  valid : ∀ j, Stream.Saved z j.val (seen j) (debt j)

namespace TraceRows
variable {z : Setup}

def ordinary (r : TraceRows z) (k b x : Nat) : Labels :=
  if 1 < b ∧ 9 < k+x then fun _ _ _ _ _ => 0
  else if h : b-1 < 7 then r.seen ⟨b-1,h⟩ k x else z.state (b-1) k x

def wild (r : TraceRows z) (k b : Nat) :=
  if h : b-1 < 7 then r.debt ⟨b-1,h⟩ k else z.old (b-1) k

theorem ordinary_eq (r : TraceRows z) (k b x : Nat) :
    r.ordinary k b x = z.state (b-1) k x := by
  unfold ordinary
  split
  · rename_i h
    have e : b-1 = (b-2)+1 := by omega
    funext y l a c d
    rw [e, Setup.state, clip, if_pos h.2]
  · split
    · rename_i h
      rw [(r.valid ⟨b-1,h⟩).seen]
    · rfl

theorem wild_eq (r : TraceRows z) (k b : Nat) :
    r.wild k b = z.old (b-1) k := by
  unfold wild
  split
  · rename_i h
    rw [(r.valid ⟨b-1,h⟩).costs]
  · rfl

theorem passed (r : TraceRows z) : (List.range 6).all z.test = true :=
  List.all_eq_true.mpr fun j hj => (r.valid ⟨6, by decide⟩).passed j (List.mem_range.mp hj)

#print axioms ordinary_eq
#print axioms wild_eq
#print axioms passed
end TraceRows
end Uniform2754.LightNumericBill
