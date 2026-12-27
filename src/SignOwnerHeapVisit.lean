import SignOwnerHeapTurn

/-! An entire bottom-row visit from the parent's fresh seek.
A full child goes to the full handler before any menu call. Otherwise
the actual leaf menu is followed by the scan of the parent row. -/

namespace Alias29.U2752.Signer.Scan.Stores.Owner.Heap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (word Span loc Kept)
open Uniform2752.JoinLabel (divisor)
open Lazy (frame_nat frame_span)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

variable {h : Height} {s t u : MachineState} {i j k n m r cap : Nat} {c : Nat → Nat}
open Attached.Route (WalkFrame OwnerInputs)
open Lazy (source peer count)
variable {q : Hash} {v w : MachineState}

theorem Update.room {d : Nat} (u : Update s t i d) (lt : j < 128) (ne : i ≠ j)
    (space : endAt s j < limitAt s j) : endAt t j < limitAt t j := by
  have keep : limitAt t j = limitAt s j := congrArg BitVec.toNat (u.field lt 8 (by decide))
  rw [u.length lt,if_neg (Ne.symm ne),Nat.mul_zero,Nat.add_zero,keep]
  exact space

private theorem room_kept (f : Kept s t) (a : endAt s j < limitAt s j) :
    endAt t j < limitAt t j := by
  rw [endAt,limitAt,word,word,MachineState.getMem,MachineState.getMem,f.mem]
  exact a

/-- From seek through the first matching pair or exhaustion. The intermediate
states are the leaf tip, its root HASH setup, and the return from the menu. -/
structure Visit (h : Height) (q : Hash) (s u v w t : MachineState) (c : Nat → Nat)
    (j n r : Nat) : Prop where
  pre : Steps image s (Lazy.tests j+18) (Lazy.tests j+18) u
  kept : Kept s u
  menu : Served h q u v w c (source j n)
  room : endAt w j < limitAt w j
  post : Steps image w (16+r) (16+r) t
  scan : Scanned h w t (bump c (source j n) 1) j n 0 r
  drawn : Drawn (bump c (source j n) 1) j n

theorem Visit.path (a : Visit h q s u v w t c j n r) :
    ∃ b, (b = 1 ∨ b = 25 ∨ b = 49) ∧ MenuMiss.Path q s t b ∧ r ≤ 4*count n+5 := by
  have run := ((MenuMiss.Path.steps a.pre).trans a.menu.path).trans (.steps a.post)
  rw [Nat.zero_add,Nat.add_zero] at run
  exact ⟨_,Menu.price_cases _ _,run,a.scan.result.cost⟩

theorem Visit.inputs (a : Visit h q s u v w t c j n r) : OwnerInputs s t :=
  OwnerInputs.trans (fun x _ => congrFun a.kept.mem x)
    (a.menu.inputs.trans (a.scan.result.change.inputs (by have := a.scan.row.high; omega)))

theorem Visit.walk {A : Word → Prop} (a : Visit h q s u v w t c j n r)
    (support : ∀ x, A x → Retained x) : WalkFrame A s t :=
  (WalkFrame.kept a.kept).trans ((menu_walk a.menu.entry a.menu.result support).trans
    (a.scan.result.change.frame (by have := a.scan.row.high; omega) support))

theorem Visit.params (a : Visit h q s u v w t c j n r) : Menu.Parameters t := by
  have f := a.scan.result.change.inputs (by have := a.scan.row.high; omega)
  exact a.menu.params.keep (fun x hx => f x (by omega)) (f _ (by decide))

/-- Stop at offset 150 on a saturated child. In the other branch the exact
new source length, peer length and parent link follow from the insertion. -/
theorem Waiting.visit (a : Waiting s c j n) (live : Active h s c)
    (lo : 1 ≤ j) (hi : j < h.count) (leaf : h.count ≤ source j n)
    (pc : s.pc = h.seek) (ptr : s.getReg .x4 = framePtr j) (room : endAt s j < limitAt s j)
    (params : Menu.Parameters s) (q : Hash) :
    (∃ t, Steps image s (Lazy.tests j+16) (Lazy.tests j+16) t ∧
      t.pc = loc h.seek 150 ∧ t.getReg .x4 = framePtr (source j n) ∧ Kept s t ∧
      Active h t c ∧ endAt t (source j n) = limitAt t (source j n)) ∨
      ∃ u v w t r, Visit h q s u v w t c j n r := by
  have openNode : Lazy.openAt s j := .inr (by rw [BitVec.ult,decide_eq_true_eq]; exact room)
  obtain ⟨x,down,next,child,f,ready,_⟩ := live.descend lo hi pc ptr openNode a.step a.cursor
  have top : source j n < 2*h.count := by unfold source; omega
  by_cases free : endAt x (source j n) < limitAt x (source j n)
  · obtain ⟨u,tip,here,target,g,atTip,space⟩ := ready.tip leaf top next child free
    have keep := f.trans g
    have p : Menu.Parameters u :=
      params.keep (fun y _ => congrFun keep.mem y) (congrFun keep.mem _)
    obtain ⟨v,w,menu⟩ := atTip.menu leaf top here target space p q
    have lt : j < 128 := by have := width h; omega
    have parent := menu.update.room lt (by unfold source; omega) (room_kept keep room)
    obtain ⟨t,r,run,out,d⟩ :=
      (a.kept keep).resume menu.update menu.active lo hi menu.pc menu.ptr
    exact .inr ⟨_,_,_,_,_,down.trans tip,keep,menu,parent,run,out,d⟩
  · obtain ⟨t,full,exit,node,g,active,done⟩ :=
      ready.full (by unfold source; omega) top next child (Nat.le_of_not_lt free)
    exact .inl ⟨_,down.trans full,exit,node,f.trans g,active,done⟩

theorem Visit.finish (a : Visit h q s u v w t c j n r) (lo : 1 < j) (hi : j < h.count) :
    let next := bump c (source j n) 1
    (Lazy.Advanced h w t j n 0 ∧ Waiting t next j (n+1) ∧ r = 4*count n+5) ∨
      ∃ i y cost, Lazy.Hit h w t j n 0 i ∧ r = 4*i+9 ∧
        Appended h q t y next j n (i+1) cost ∧ Drawn (bump next j 1) j n := by
  simpa only [Nat.zero_add,Nat.sub_zero] using
    a.scan.finish a.menu.active lo hi a.room a.drawn q

#print axioms Waiting.visit
#print axioms Visit.finish
#print axioms Visit.path
#print axioms Visit.walk
end Alias29.U2752.Signer.Scan.Stores.Owner.Heap
