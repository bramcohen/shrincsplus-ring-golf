import Alias29ColumnScan
namespace Short2755.Primary.RootGame.Alias29.External.Next
open _root_.Alias29.Digest
open _root_.Alias29.Images _root_.Alias29.Images.Hot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795
open CellChoice.Build.KeyTail ShrincsGolfCandidate.CodeW
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 14000
set_option exponentiation.threshold 10000

theorem fullNext (n : Nat) (s : MachineState) (v : Marks) (d : Finset (Fin 412)) (c : Search.Cache)
    (hp : s.pc = initPC) (ht : Table s) (hc : At s 16775792 ro) (hm : Matches s (filterAt v d c))
    (pos : 0 < n) (he : (s.getReg .x18).toNat+n = (s.getReg .x19).toNat) :
    SimRun Sign.image s
      (scan (stream s) (fun a => probe v d c (answer a)) n (s.getReg .x18))
      (29+119*n) (Priced n s) := by
  have e := _root_.Alias29.Images.Hot.full n s (filterAt v d c) hp ht hc hm pos he
  simp only [filter_eq] at e
  exact e

variable (v : Marks) {f : Failures} (h : usable f)

def repair (f : Failures) (s : Wide.Cache) (x : Answer) : Wide.Cache :=
  let p := (read x).1
  if p ∈ f.leaf ∨ p.2 ∈ f.branch then s
  else if p.2.2 ∈ f.suffix then (s.1,insert p.2.2 s.2)
  else (s.1.erase p.2.2.2,s.2)

theorem repair_sub (s : Wide.Cache) (ok : s.2 ⊆ f.suffix) (x : Answer) :
    (repair f s x).2 ⊆ f.suffix := by
  unfold repair
  dsimp only
  split
  · exact ok
  split
  next e => exact Finset.insert_subset e ok
  · exact ok

theorem pay (s : Wide.Cache) (k : ℕ) (x : Answer)
    (m : (filterAt v (f.top \ s.1) s.2).pick x = true) (bad : ¬ liveAt f x) :
    Wide.next h (target v) s k x = (repair f s x,k) := by
  rw [filter_eq,probe,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not] at m
  unfold blocked at m
  unfold Wide.next repair
  dsimp only
  rw [if_neg m.2,Wide.miss,Wide.nonTop,m.1]
  unfold liveAt at bad
  generalize (read x).1 = p at *
  by_cases l : p ∈ f.leaf ∨ p.2 ∈ f.branch
  · rcases l with l|l <;> simp only [l,true_or,or_true,not_true_eq_false,false_and,and_false,
      decide_false,Bool.true_and,Bool.not_false,if_true]
  rw [if_neg l]
  push Not at l
  by_cases i : p.2.2 ∈ f.suffix
  · simp only [l.1,l.2,i,false_or,if_false,not_true_eq_false,false_and,and_false,decide_false,Bool.true_and,
      Bool.not_false,if_true]
  have top : p.2.2.2 ∈ f.top := by
    by_contra no
    exact bad ⟨l.1,l.2,i,no⟩
  have seen : p.2.2.2 ∈ s.1 := by
    by_contra no
    exact m.2 (.inr (Finset.mem_sdiff.mpr ⟨top,no⟩))
  simp only [l.1,l.2,i,false_or,if_false,seen,not_false_eq_true,true_and,decide_true,Bool.true_and,
    Bool.not_true,if_false,if_true,Bool.false_eq_true]
#print axioms pay
#print axioms fullNext
end
end Short2755.Primary.RootGame.Alias29.External.Next
