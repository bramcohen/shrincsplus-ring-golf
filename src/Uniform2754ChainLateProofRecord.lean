import Uniform2754ChainLateProofFreeze
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

variable {b : Bucket n} {a : Schedule n j} {owner : Fin n}
def recorded (hj : j < 44) (s : ∀ i, Exit k x b a owner i) : Population k n j x where
  H i := (s i).H
  R := univ.filter fun i => (s i).status = 2
  C := univ.filter fun i => (s i).status = 1
  U := univ.filter fun i => (s i).status = 0
  disjoint := by
    apply disjoint_left.mpr
    intro i hi hu
    simp only [mem_filter] at hi hu
    omega
  separate := by
    apply disjoint_left.mpr
    intro i hi hu
    simp only [mem_union,mem_filter] at hi hu
    rcases hu with h|h <;> omega
  all := by
    intro i
    simp only [mem_union,mem_filter,mem_univ,true_and]
    cases s i <;> simp [Exit.status]
  r i := (s i).stopAt
  d i := (s i).offset
  inner := owner
  valid := by
    intro i hi
    have m := (mem_filter.mp hi).2
    cases e : s i with
    | gone r d ok last => exact ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1⟩
    | _ => simp [e,Exit.status] at m
  site := by
    intro i hi y hy
    replace hi := (mem_filter.mp hi).2
    cases e : s i with
    | gone r d ok last =>
      rw [e] at hy
      have g : frozen k r (b i) y := hy
      simp only [Exit.stopAt,Exit.offset,g.1 r le_rfl]
      exact ok.2.2.2.2.2.1
    | _ => simp [e,Exit.status] at hi
  unique := by
    intro i hi
    replace hi := (mem_filter.mp hi).2
    cases e : s i with
    | gone r d ok last => exact ok.2.2.2.2.2.2
    | _ => simp [e,Exit.status] at hi
  stable := by
    intro i hi
    replace hi := (mem_filter.mp hi).2
    cases e : s i with
    | gone r d ok last =>
      have le := ok.2.1
      exact frozenExposed k r (b i) (by omega)
    | _ => simp [e,Exit.status] at hi
  untouched := by
    intro i hi
    replace hi := (mem_filter.mp hi).2
    cases e : s i with
    | unused off clear => rfl
    | _ => simp [e,Exit.status] at hi
  center := by
    intro i hi y hy
    replace hi := (mem_filter.mp hi).2
    cases e : s i with
    | follow same =>
      rw [e] at hy
      have g : frozen k (j+1) (b i) y := hy
      exact (g.1 _ le_rfl).trans same
    | _ => simp [e,Exit.status] at hi
  stay := by
    intro i hi
    replace hi := (mem_filter.mp hi).2
    cases e : s i with
    | follow same => exact frozenExposed k (j+1) (b i) (by omega)
    | _ => simp [e,Exit.status] at hi
#print axioms recorded
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
