import SignLogOwnerChoice2752
import SignLogOwnerFinish2752
import SignLogOwnerZero2752
import SignLogOwnerCut2752
import SignLogOwnerLayout2752
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry
section
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (Salt)
open Alias29.U2752.Signer.Scan.OwnerPath (Height resume)
open Uniform2752.Digest (Place)
open Issue (Prefix ownerStop haltRun packedState)
open Issue.Opening (Typed Layout TailCode MissBranches miss missed packed_on packed_fetch)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {h : Hash} {v s u w : MachineState} {p : Place} {r : Salt} {a : BitVec 256}
    {target i j b : ℕ}

theorem OwnerChoice.selected
    (shared : Layout image) (tail : TailCode image)
    (left : Prefix image h ownerStop s u i)
    (right : Prefix image h ownerStop (ownerStart v r a p target) w j)
    (x : Typed u) (y : Typed w) (cost : i+84845 ≤ b) (room : j+84845 ≤ CYCLE_LIMIT) :
    OwnerChoice h v s r a p target b := by
  unfold OwnerChoice
  constructor
  · intro _
    obtain ⟨t,n,run,cap,pc,ok⟩ := Typed.path shared x h
    have full := (left.trans run).trans (packed_on tail pc ok)
    refine ⟨_,_,full,Or.inr ⟨packed_fetch tail t,rfl⟩,?_,by omega⟩
    rw [issued,packed_fetch tail t]
    rfl
  · intro no
    obtain ⟨z,eq,_⟩ := Typed.end_at shared tail y right room
    have model : (haltRun h (ownerStart v r a p target)).1 = packedState z := eq
    unfold owner at no
    rw [evalWithAnswerFn_bind,evalWithAnswerFn_pure] at no
    change (if issued (haltRun h (ownerStart v r a p target)).1 then some () else none) =
      none at no
    rw [model,issued,packed_fetch tail z] at no
    exact absurd no (by change ¬ (some () = (none : Option Unit)); decide)

theorem OwnerChoice.zero
    (code : Issue.Opening.Branches image) (jumps : MissBranches image)
    (log : ∀ z : MachineState, z.pc = 0x8ce8 → issued z = false)
    (left : Prefix image h ownerStop s u i)
    (right : Prefix image h ownerStop (ownerStart v r a p target) w j)
    (l m : Height) (pc : u.pc = resume l) (pc' : w.pc = resume m)
    (zero : u.getReg .x10 = 0) (zero' : w.getReg .x10 = 0)
    (stack : u.getReg .x2 = 0x18d0) (frame : LowerFrame s u)
    (cost : i+4 ≤ b) (room : j+4 ≤ CYCLE_LIMIT) :
    OwnerChoice h v s r a p target b := by
  unfold OwnerChoice
  constructor
  · intro hit
    have yes := Issue.owner_issue (h := h) (v := v) (r := r) (a := a) (p := p)
      (target := target) hit
    have path := right.trans (miss jumps code m w h pc' zero')
    have model := (Issue.owner_result path (Or.inl (Or.inl rfl)) room).1
    rw [model,log (missed w) rfl] at yes
    contradiction
  · intro _
    have saved : LowerFrame s (missed u) :=
      ⟨fun x hx => frame.route x hx,fun x hx => frame.log x hx⟩
    exact ⟨_,_,left.trans (miss jumps code l u h pc zero),rfl,stack,saved,cost⟩
end
section
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place)
open Issue (Prefix ownerStop)
open Issue.Opening (Typed owner_cut log_not_issued log_layout tail_code)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {h : Hash} {v s u w t : MachineState} {p : Place} {r : Salt} {a : BitVec 256}
    {target i j b k l : ℕ}

theorem OwnerChoice.cuts
    (left : Prefix image h ownerStop s u i)
    (right : Prefix image h ownerStop (ownerStart v r a p target) w j)
    (x : RetryCut u .owner k) (y : RetryCut w .owner l)
    (stack : u.getReg .x2 = 0x18d0) (frame : LowerFrame s u)
    (cost : i+(k-45) ≤ b) (room : j+(l-45) ≤ CYCLE_LIMIT) :
    OwnerChoice h v s r a p target b := by
  obtain ⟨m,run,pc,base,saved⟩ := owner_cut h x rfl
  obtain ⟨z,path,endPC,_,_⟩ := owner_cut h y rfl
  unfold OwnerChoice
  constructor
  · intro hit
    have yes := Issue.owner_issue (h := h) (v := v) (r := r) (a := a) (p := p)
      (target := target) hit
    have model := (Issue.owner_result (right.trans path) (Or.inl (Or.inl endPC)) room).1
    rw [model,log_not_issued z endPC] at yes
    contradiction
  · intro _
    exact ⟨m,_,left.trans run,pc,base.trans stack,frame.trans saved,cost⟩

def PairedStop (h : Hash) (s t : MachineState) (b : ℕ) : Prop :=
  ∃ u w i j, Prefix image h ownerStop s u i ∧ Prefix image h ownerStop t w j ∧
    ((Typed u ∧ Typed w ∧ i+84845 ≤ b ∧ j+84845 ≤ CYCLE_LIMIT) ∨
      ∃ k l, RetryCut u .owner k ∧ RetryCut w .owner l ∧
        u.getReg .x2 = 0x18d0 ∧ LowerFrame s u ∧ i+(k-45) ≤ b ∧ j+(l-45) ≤ CYCLE_LIMIT)

theorem PairedStop.choice (pair : PairedStop h s (ownerStart v r a p target) b) :
    OwnerChoice h v s r a p target b := by
  obtain ⟨u,w,i,j,left,right,alt⟩ := pair
  rcases alt with ⟨x,y,cost,room⟩ | ⟨k,l,x,y,stack,frame,cost,room⟩
  · exact OwnerChoice.selected log_layout tail_code left right x y cost room
  · exact OwnerChoice.cuts left right x y stack frame cost room
end
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry
