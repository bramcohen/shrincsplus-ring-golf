import SignOwnerRootProgress

/-! Retain the concrete winning offer in the second pass. In particular,
the retained prefix stops before the callback that returns x10 = 1. -/
namespace Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open RingRows (Run)
open Callback (Back Done Away)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1400000

variable {s t u v : MachineState} {h : Tree} {q : Hash} {b k : Nat}

/-- Words preserved by all partner scans and all callbacks so far. -/
def Untouched (s t : MachineState) :=
  ∀ x, Away x → x ≠ 0x2008 → t.getMem x = s.getMem x

theorem Untouched.trans (a : Untouched s t) (b : Untouched t u) : Untouched s u :=
  fun x hx ne => (b x hx ne).trans (a x hx ne)

/-- The successful offer state u is part of the execution. Its x17
and x18 point at the actual pair found by the row and column scans. -/
structure Winner (h : Tree) (q : Hash) (s u t : MachineState) (k : Nat) : Prop where
  pre : Run q s u k
  kept : Untouched s u
  debit : (count u).toNat + k = (count s).toNat
  site : Candidate h u
  control : Control h u
  more : count u ≠ 0
  offer : Run q u t 1
  done : Done h u t (q (query u))
  back : Back h t 1

theorem Winner.prepend (w : Winner h q u v t k) (run : Run q s u b)
    (kept : Untouched s u) (debit : (count u).toNat + b = (count s).toNat) :
    Winner h q s v t (b+k) := by
  have paid := w.debit
  exact ⟨run.trans w.pre,kept.trans w.kept,by omega,w.site,w.control,w.more,w.offer,w.done,w.back⟩

/-- Preserve the winning pair, its memory frame and the exact debit
of the prefix on top of the ordinary terminal alternatives. -/
structure Pass (h : Tree) (q : Hash) (s t : MachineState) (b : Nat) : Prop where
  run : Run q s t b
  debit : (count t).toNat + b = (count s).toNat
  kept : Untouched s t
  outcome : Back h t 0 ∨ Back h t 4 ∨ ∃ u k, b = k+1 ∧ Winner h q s u t k

theorem Pass.prepend (out : Pass h q u t k) (run : Run q s u b)
    (kept : Untouched s u) (debit : (count u).toNat + b = (count s).toNat) :
    Pass h q s t (b+k) := by
  have paid := out.debit
  refine ⟨run.trans out.run,by omega,kept.trans out.kept,?_⟩
  rcases out.outcome with miss|stop|⟨v,n,eq,win⟩
  · exact .inl miss
  · exact .inr (.inl stop)
  exact .inr (.inr ⟨v,b+n,by omega,win.prepend run kept debit⟩)

theorem Pass.winner (out : Pass h q s t b) (ok : t.getReg .x10 = 1) :
    ∃ u k, b = k+1 ∧ Winner h q s u t k := by
  rcases out.outcome with miss|stop|win
  · exact absurd (ok.symm.trans miss.2) (by decide)
  · exact absurd (ok.symm.trans stop.2) (by decide)
  exact win

private theorem Progress.winner (out : Progress h q s t b) (ctrl : Control h s)
    (selected : Back h t 1) : ∃ u k, b = k+1 ∧ Winner h q s u t k := by
  cases out with
  | miss _ _ _ _ _ back _ _ =>
    exact absurd (selected.2.symm.trans back.2) (by decide)
  | paid u pre kept site more offer done =>
    have same : count u = count s := by
      unfold count MachineState.getWord32 MachineState.getMem
      rw [kept.mem]
    exact ⟨u,0,rfl,pre,fun x _ _ => congrFun kept.mem x,by rw [same,Nat.add_zero],
      site,ctrl.move kept,more,offer,done,selected⟩

/-- Iterate the real scans. Each resumption spends one count unit,
including the case in which the next scan immediately exhausts. -/
theorem finish_with_winner {s : MachineState} (w : Ready h s) (ctrl : Control h s)
    (hash : Hash) : ∃ t b, Pass h hash s t b := by
  obtain ⟨u,b,e,out⟩ := progress w ctrl hash
  have debit := out.debit
  rcases out.next ctrl with miss|stop|pick|⟨paid,_,ctl,next⟩
  · exact ⟨u,b,e,debit,out.frame,.inl miss⟩
  · exact ⟨u,b,e,debit,out.frame,.inr (.inl stop)⟩
  · exact ⟨u,b,e,debit,out.frame,.inr (.inr (out.winner ctrl pick))⟩
  obtain ⟨t,k,tail⟩ := finish_with_winner next ctl hash
  exact ⟨t,b+k,tail.prepend e out.frame debit⟩
termination_by (count s).toNat
decreasing_by omega

end Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch
