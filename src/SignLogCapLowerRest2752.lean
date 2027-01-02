import SignLogCapLowerReadSite2752
import SignLogCapLowerOrdered2752
import SignLogCapLowerFrameMove2752
import SignLogCapLowerCharge2752

namespace Alias29.U2752.LogHeap.Meter
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count addr)
open LowerFrames (base addr_nat count_le w)
variable {l : Layer} {s : MachineState} {i step : Nat}

def supplier (i step : Nat) := 2*i + step%2
def partner (i step : Nat) := 2*i + 1 - step%2

theorem side_eq (small : step < 2^64) : TopSeek.side (w step) = w (step%2) := by
  apply BitVec.eq_of_toNat_eq
  rw [TopSeek.side,BitVec.toNat_and,bv_ofNat_toNat_of_lt small,
    bv_ofNat_toNat_of_lt (by omega)]
  exact Nat.and_one_is_mod _

theorem next_addr (i : Nat) : addr (2*i) + 64 = addr (2*i+1) := by
  rw [show addr (2*i)+64 = w (base (2*i)+64) from bv_ofNat_add _ _]
  rw [show base (2*i)+64 = base (2*i+1) by unfold base; omega]
  rfl

theorem partner_addr (inner : i < count l/2) (step : Nat) :
    addr (supplier i step) ^^^ 64 = addr (partner i step) := by
  have hi := count_le l
  have even : addr (2*i) ^^^ 64 = addr (2*i+1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_xor,addr_nat (by omega),addr_nat (by omega)]
    change base (2*i) ^^^ 64 = base (2*i+1)
    have low : (base (2*i) ^^^ 64) % 2^7 = 64 := by
      rw [Nat.xor_mod_two_pow,show base (2*i) % 2^7 = 0 by unfold base; omega]
      decide
    have high : (base (2*i) ^^^ 64) >>> 7 = base (2*i) >>> 7 := by
      rw [Nat.shiftRight_xor_distrib,show (64 : Nat) >>> 7 = 0 by decide,Nat.xor_zero]
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow] at high
    unfold base at *
    omega
  rcases show step%2 = 0 ∨ step%2 = 1 by omega with e|e
  · simpa only [supplier,partner,e,Nat.add_zero,Nat.sub_zero] using even
  · rw [supplier,partner,e,Nat.add_sub_cancel,← even,BitVec.xor_assoc,
      BitVec.xor_self,BitVec.xor_zero]

theorem child_addrs (left : TopSeek.field s 16 = addr (2*i))
    (idx : TopSeek.field s 24 = w step) (small : step < 2^64) :
    TopSeek.draw s = addr (supplier i step) ∧ TopSeek.other s = addr (partner i step) := by
  rw [TopSeek.draw,TopSeek.other,TopSeek.offset,idx,side_eq small,left,supplier,partner]
  rcases show step%2 = 0 ∨ step%2 = 1 by omega with e|e
  · rw [e,show w 0 <<< (6 : Nat) = 0#64 by decide,
      show 0#64 ^^^ (64 : Word) = 64 by decide,BitVec.add_zero,next_addr]
    exact ⟨rfl,rfl⟩
  · rw [e,show w 1 <<< (6 : Nat) = 64 by decide,BitVec.xor_self,BitVec.add_zero,
      next_addr,Nat.add_sub_cancel]
    exact ⟨rfl,rfl⟩
end

section
open RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
variable {l : Layer} {a b : Account} {i step j : Nat}

structure Lengths (a : Account) (i step extra : Nat) : Prop where
  draw : a.len (supplier i step) = step/2 + extra
  peer : a.len (partner i step) = width step

theorem adjacent (i step : Nat) :
    (supplier i step = 2*i ∧ partner i step = 2*i+1) ∨
    (supplier i step = 2*i+1 ∧ partner i step = 2*i) := by
  unfold supplier partner
  omega

theorem child_cap (h : i ∈ pairs l) (step : Nat) :
    capacity l (supplier i step) = side l i ∧ capacity l (partner i step) = side l i := by
  rcases adjacent i step with ⟨x,y⟩|⟨x,y⟩ <;> rw [x,y,siblings l h] <;> exact ⟨rfl,rfl⟩

theorem Lengths.initial (i : Nat) : Lengths Account.empty i 0 0 := by
  exact ⟨rfl,rfl⟩

theorem Lengths.bump (len : Lengths a i step 0) :
    Lengths (a.bump (supplier i step)) i step 1 := by
  have ne : partner i step ≠ supplier i step := by have := adjacent i step; omega
  constructor
  · simp [Account.bump,len.draw]
  · simpa only [Account.bump,if_neg ne] using len.peer

theorem Lengths.next (len : Lengths a i step 1) : Lengths a i (step+1) 0 := by
  have swap : supplier i (step+1) = partner i step := by unfold supplier partner; omega
  have rev : partner i (step+1) = supplier i step := by unfold supplier partner; omega
  constructor
  · rw [swap,len.peer,width]; omega
  · rw [rev,len.draw,width]; omega

theorem Lengths.drawn (l : Layer) (len : Lengths a i step 1) :
    Drawn l a i (partner i step) (supplier i step) step :=
  ⟨rfl,rfl,by rw [len.draw]; omega⟩

theorem Lengths.limit (len : Lengths a i step 1) (valid : Account.Valid l a)
    (h : i ∈ pairs l) : step < 2*side l i := by
  have inner := Finset.mem_Ico.mp h
  have := adjacent i step
  have cap := valid.length (supplier i step) (by omega) (by omega)
  rw [len.draw,(child_cap h step).1] at cap
  omega

theorem Lengths.retain {e : Nat} (len : Lengths a i step e)
    (same : ∀ j, j/2 = i → b.len j = a.len j) : Lengths b i step e := by
  have := adjacent i step
  exact ⟨(same _ (by omega)).trans len.draw,(same _ (by omega)).trans len.peer⟩
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count addr)
open LowerFrames (w)
open TopSeek.Deep (Changed)
open TopSeek (stateAddr incWord)
open WordMem
variable {l : Layer} {a : Account} {s t : MachineState} {i j step r : Nat} {x y : Word}

structure Control (s : MachineState) (i step : Nat) (cursor : Word) : Prop where
  index : TopSeek.word s (addr i) 24 = w step
  cur : TopSeek.word s (addr i) 28 = cursor

theorem Control.move (c : Control s i step x)
    (eq : t.getMem (addr i+24) = s.getMem (addr i+24)) : Control t i step x := by
  constructor
  · change (extractWord32 (t.getMem (addr i+24)) 0).zeroExtend 64 = _
    rw [eq]; exact c.index
  · change (extractWord32 (t.getMem (addr i+24)) 1).zeroExtend 64 = _
    rw [eq]; exact c.cur

theorem control_empty (f : Fields l i s) (hi : i < count l) : Control s i 0 0 := by
  have rd := TopSeek.word_eq_getWord32 (frame_low hi).1.align s
  exact ⟨(rd 24).trans ((congrArg (BitVec.zeroExtend 64) f.step).trans rfl),
    (rd 28).trans ((congrArg (BitVec.zeroExtend 64) f.cur).trans rfl)⟩

theorem control_next (ptr : s.getReg .x4 = addr i) (idx : s.getReg .x13 = w step)
    (small : step+1 < 2^32) (chg : Changed s t (incWord s)) :
    Control t i (step+1) 0 := by
  have saved := chg.stored
  rw [incWord,stateAddr,ptr,idx,show w step + 1 = w (step+1) from bv_ofNat_add _ _] at saved
  constructor
  · change (extractWord32 (t.getMem (addr i+24)) 0).zeroExtend 64 = _
    rw [saved,(extractWord32_replaceWord32_other _ _).2,(extractWord32_replaceWord32_same _ _).1]
    exact narrow (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact small)
  · change (extractWord32 (t.getMem (addr i+24)) 1).zeroExtend 64 = _
    rw [saved,(extractWord32_replaceWord32_same _ _).2]
    rfl

theorem Control.saved (c : Control s i step x) (ptr : s.getReg .x4 = addr i)
    (small : y.toNat < 2^32)
    (chg : Changed s t (replaceWord32 (s.getMem (stateAddr s)) 1 (y.truncate 32))) :
    Control t i step y := by
  have stored := chg.stored
  rw [stateAddr,ptr] at stored
  constructor
  · change (extractWord32 (t.getMem (addr i+24)) 0).zeroExtend 64 = _
    rw [stored,(extractWord32_replaceWord32_other _ _).2]; exact c.index
  · change (extractWord32 (t.getMem (addr i+24)) 1).zeroExtend 64 = _
    rw [stored,(extractWord32_replaceWord32_same _ _).2]; exact narrow small

theorem cursor_room (hi : j < count l) (le : r ≤ capacity l j) :
    (record l j r).toNat < 2^32 ∧ record l j r ≠ 0 := by
  have bound := past hi
  have low := (list_span hi.le).1
  have eq := record_num hi le
  exact ⟨by omega,by intro h; rw [h,show (0 : Word).toNat = 0 from rfl] at eq; omega⟩

theorem Lengths.small (len : Lengths a i step 1) (valid : Account.Valid l a)
    (h : i ∈ pairs l) : step+1 < 2^32 := by
  have inner := Finset.mem_Ico.mp h
  have bound := past (show 2*i < count l by omega)
  have lt := len.limit valid h
  unfold side at lt
  omega
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count addr)
open LowerFrames (w)
open TopSeek.Deep (Changed)
open TopSeek (stateAddr incWord)
open WordMem
variable {l : Layer} {a b : Account} {s t : MachineState} {i j step r v : Nat} {x : Word}

structure Idle (a : Account) (s : MachineState) (i step : Nat) : Prop where
  ctrl : Control s i step 0
  len : Lengths a i step 0
  index : a.swept i = start step

structure Scanning (a : Account) (s : MachineState) (i step r : Nat) (x : Word) : Prop where
  ctrl : Control s i step x
  len : Lengths a i step 1
  index : a.swept i = start step + r
  le : r ≤ width step

def Rest (l : Layer) (a : Account) (s : MachineState) (i : Nat) :=
  (∃ step, Idle a s i step) ∨
  (∃ step r, Scanning a s i step r (record l (partner i step) r))

theorem Rest.move (row : Rest l a s i)
    (same : t.getMem (addr i+24) = s.getMem (addr i+24))
    (lens : ∀ j, j/2 = i → b.len j = a.len j)
    (index : b.swept i = a.swept i) : Rest l b t i := by
  rcases row with ⟨d,idle⟩ | ⟨d,k,live⟩
  · exact .inl ⟨d,idle.ctrl.move same,idle.len.retain lens,index.trans idle.index⟩
  · exact .inr ⟨d,k,live.ctrl.move same,live.len.retain lens,index.trans live.index,live.le⟩

theorem Idle.back (row : Idle a s i step)
    (same : t.getMem (addr i+24) = s.getMem (addr i+24)) :
    Scanning (a.bump (supplier i step)) t i step 0 0 :=
  ⟨row.ctrl.move same,row.len.bump,row.index,Nat.zero_le _⟩

theorem Scanning.exhaust (row : Scanning a s i step r x) (valid : Account.Valid l a)
    (h : i ∈ pairs l) (ptr : s.getReg .x4 = addr i) (idx : s.getReg .x13 = w step)
    (next : (a.scan i v).swept i = start (step+1)) (chg : Changed s t (incWord s)) :
    Idle (a.scan i v) t i (step+1) :=
  ⟨control_next ptr idx (row.len.small valid h) chg,row.len.next.retain (fun _ _ => rfl),next⟩

theorem Scanning.match_cursor (row : Scanning a s i step r x)
    (valid : Account.Valid l a) (h : i ∈ pairs l) (ptr : s.getReg .x4 = addr i)
    (le : r+v ≤ width step) (price : Charge l a i step r v)
    (chg : Changed s t (replaceWord32 (s.getMem (stateAddr s)) 1
      ((record l (partner i step) (r+v)).truncate 32))) :
    Rest l (a.scan i v) t i := by
  have z := Finset.mem_Ico.mp h
  have := adjacent i step
  have hi : partner i step < count l := by omega
  have n := valid.length _ (by omega : 2 ≤ partner i step) hi
  rw [row.len.peer] at n
  have small := (cursor_room hi (le.trans n)).1
  exact .inr ⟨step,r+v,row.ctrl.saved ptr small chg,row.len.retain (fun _ _ => rfl),
    price.index.trans (Nat.add_assoc ..),le⟩
end

end Alias29.U2752.LogHeap.Meter
