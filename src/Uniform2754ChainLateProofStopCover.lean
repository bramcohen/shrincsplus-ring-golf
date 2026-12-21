import Uniform2754ChainLateProofCensus

/-! A bucket may lie in several generated regions. At that bucket the
vector of final stops determines the entire region, including unused
lanes. This gives a weighted cover without a disjointness assumption. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

namespace StopCover

def cell (k : Fin 3) (x y : Ticket) (r : ℕ) : Ticket → Prop :=
  if r = 0 then fun z => Event.owner k z ≠ Event.owner k x else frozen k r y

theorem rebase {r : ℕ} {u y : Ticket} (same : frozen k r u y) :
    frozen k r u = frozen k r y := by
  funext z
  apply propext
  constructor
  · intro h
    exact ⟨fun t ht => (h.1 t ht).trans (same.1 t ht).symm,
      fun t ht => (h.2.1 t ht).trans (same.2.1 t ht).symm,h.2.2.trans same.2.2.symm⟩
  · intro h
    exact ⟨fun t ht => (h.1 t ht).trans (same.1 t ht),
      fun t ht => (h.2.1 t ht).trans (same.2.1 t ht),h.2.2.trans same.2.2⟩

theorem exit_cell {b : Bucket n} {a : Schedule n j} {owner i : Fin n}
    (z : Exit k x b a owner i) {y : Ticket} (hy : z.H y) :
    z.H = cell k x y z.stopAt := by
  cases z with
  | unused => rfl
  | follow =>
    rw [Exit.stopAt,cell,if_neg (Nat.succ_ne_zero _)]
    exact rebase hy
  | gone r d ok latest =>
    have pos : 1 ≤ r := ok.1
    rw [Exit.stopAt,cell,if_neg (by omega)]
    exact rebase hy

theorem generated_cell {v : Population k n j x} {a b : Bucket n}
    (gen : generated v a) (hb : history v.H b) :
    v.H = fun i => cell k x (b i) (v.r i) := by
  obtain ⟨_,_,_,s,_,_,rfl⟩ := gen
  funext i
  exact exit_cell (s i) (hb i)

variable (k : Fin 3) (hn : 0 < n) (hj : j < 44) (x : Ticket)

theorem recover {H : Region n} (mem : H ∈ regions k hn hj x) {b : Bucket n} (hb : H b) :
    H = history (fun i => cell k x (b i) ((representative k hn hj x H).r i)) := by
  obtain ⟨_,_,gen⟩ := builtFrom k hn hj x mem
  have eq := (represents k hn hj x mem).1
  exact eq.symm.trans (congrArg history (generated_cell gen (eq.symm ▸ hb)))

theorem unique {H G : Region n} (hm : H ∈ regions k hn hj x) (gm : G ∈ regions k hn hj x)
    {b : Bucket n} (hb : H b) (gb : G b)
    (eq : (representative k hn hj x H).r = (representative k hn hj x G).r) : H = G := by
  exact (recover k hn hj x hm hb).trans
    ((show history (fun i => cell k x (b i) ((representative k hn hj x H).r i)) =
        history (fun i => cell k x (b i) ((representative k hn hj x G).r i)) by rw [eq]).trans
        (recover k hn hj x gm gb).symm)

#print axioms unique
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
