import SignLogCapLowerArena2752
import SignLogCapLowerEffect2752
import SignLogCapLowerHandoff2752
import SignLogCapLowerCredit2752

namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall.Tip (matched)
open LowerFrames (count seekPC)
open OwnerMatched.Meter (pending resumed)
open LogHeads.Append (pointer)
open OwnerMatched.Meter (effect moved)
variable {l : Layer} {s t u : MachineState} {a : Account} {i j m n : ℕ}
    {ps : Fin 128 → List Word} {ends : Fin 128 → Word}

theorem Resident.before (bank : Resident l j n s ps ends)
    (keep : ∀ x : Word, 0xc0000 ≤ x.toNat → x.toNat < (lists l (j+1)).toNat →
      t.getMem x = s.getMem x) : Resident l j n t ps ends := by
  have same (x : Word) (here : Inside l j x) : pointer t x = pointer s x := by
    have lo := (list_span bank.valid.le).1.trans here.lo
    have hi := here.hi
    rw [pointer,pointer,WordMem.getWord32_eq,WordMem.getWord32_eq,keep]
    all_goals rw [alignToDword_toNat]; omega
  refine ⟨bank.row,bank.size,bank.bank.frame (fun k => same _ (inside_head bank.row k)) ?_,bank.len⟩
  exact fun _ hx => same _ ((room_live bank.valid bank.size hx).inside bank.valid)

theorem Arena.deep (base : Arena l a s) (lo : 4 ≤ i) (hi : i < count l)
    (free : a.len i < capacity l i) (tab : HT3.Matched.Table s (a.len i) m)
    (start : TopHash.start s = lists l i) (slot : TopHash.slot s = record l i (a.len i))
    (low : (s.getReg .x4).toNat < 0xc0000) (zero : s.getReg .x7 = 0)
    (f : TopHash.Frame s t)
    (pair : i < count l / 2 → Both l a i (t.getReg .x17,t.getReg .x18))
    (out : OwnerMatched.Scanned (seekPC l) (matched l) (resumed l (pending l t)) u (a.len i)) :
    Arena l (a.bump i) u := by
  have reg := f.regs .x4 (by decide)
  have same : TopHash.start t = lists l i := by
    rw [← start,TopHash.start,TopHash.start,reg,f.mem _ (.inr tab.space.nodeFrame.lo)]
  refine ⟨(base.toForest.hash f).after_scan (by omega) hi free (moved tab f) same
    ((tab.space.move f).2.1.trans slot) (by rw [reg]; exact low) pair out,?_⟩
  intro j row
  have less : j < i := by omega
  obtain ⟨ps,ends,bank⟩ := base.indexed j row
  have len : (a.bump i).len j = a.len j := by simp [Account.bump,less.ne]
  rw [len]
  refine ⟨_,_,bank.before ?_⟩
  intro x high upper
  have bound := upper.trans_le (monotone less hi.le)
  apply (effect tab zero f out).mem _ (.inr (by omega))
  · intro e; rw [e] at high; omega
  · rw [start]; exact .inl bound
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LogHeads.Append (parent pointer)
open LogHeads.Scan (saved)
open LowerFrames (addr)
open OwnerMatched.Meter (pending)
variable {l : Layer} {s t : MachineState} {j m : Nat} {a : Account}
    {x y : Word} {ans : BitVec 256}

open Signer.Scan.Attached.Route.LowerCall (Stop Again Transfer)
open Uniform2752.Digest (Place)
open OwnerMatched.Meter (moved)

def SaveResult (p : Place) (l : Layer) (a : Account) (j : Nat)
    (s u : MachineState) : Prop :=
  (Transfer s u ∧ u.getMem 0x18f8 = s.getMem 0x18f8 ∧ Stop p l u ∧ ∀ h v, ¬Again h l u v) ∨
  (Returned l s u ∧ Arena l (a.bump j) u ∧
    (j = 2 ∨ j = 3 → ∃ i : Fin 128, pointer u (record l j (a.len j)+24) = BitVec.ofNat 64 i.val))

theorem Arena.index_return (p : Place) (base : Arena l a s) (data : TopHash.Parsed s t ans x y)
    (row : j = 2 ∨ j = 3) (free : a.len j < capacity l j)
    (tab : HT3.Matched.Table s (a.len j) m) (small : m ≤ 128)
    (slot : TopHash.slot s = record l j (a.len j)) (pair : Both l a j (x,y))
    (ptr : s.getReg .x4 = addr j) (mode : s.getReg .x7 = 0)
    (ctrl : s.getReg .x3 = 0xb2000) (parentEq : TopHash.parent s = s.getReg .x6)
    (limit : pointer s (s.getReg .x4 + 8) = heads l j) :
    ∃ u cost, Steps SignerLog.image (pending l t) cost cost u ∧ cost ≤ 2571 ∧
      SaveResult p l a j s u := by
  have hi := (wide l row).1
  have reg := data.regs .x4 (by decide)
  have par : TopHash.parent t = t.getReg .x6 := by
    rw [data.regs .x6 (by decide),← parentEq,TopHash.parent,TopHash.parent,reg,
      data.mem _ (.inr (by rw [ptr]; rcases row with rfl|rfl <;> decide))]
  have endAt : pointer t (t.getReg .x4 + 8) = heads l j := by
    rw [← limit,reg,pointer,pointer,WordMem.getWord32_eq,WordMem.getWord32_eq,
      data.mem _ (.inr (by rw [ptr]; rcases row with rfl|rfl <;> decide))]
  have pos := (tab.space.move data.toFrame).2.1.trans slot
  obtain ⟨u,c,run,bound,v,d,xs,out,miss|saved⟩ := base.indexed_save data row free
    (moved tab data.toFrame) small pos pair (reg.trans ptr)
    ((data.regs .x7 (by decide)).trans mode) par endAt
  · obtain ⟨rfl,pc,mem⟩ := miss
    exact ⟨_,_,run,bound,.inl (miss_index p ctrl ptr hi tab.space slot free data.toFrame out pc mem)⟩
  obtain ⟨pc,write,done,inside,tag,arena⟩ := saved
  have low : ((pending l t).getReg .x4).toNat < 0xc0000 := by
    change (t.getReg .x4).toNat < _
    rw [reg,ptr]; rcases row with rfl|rfl <;> decide
  have smallSlot : ((pending l t).getReg .x8).toNat + 32 ≤ 0xfcf000 := by
    change (TopHash.slot t).toNat + 32 ≤ _
    rw [pos]; exact ((room_live hi free (latest l j _)).bounds hi).2
  have post := posted out hi inside write done low smallSlot
  exact ⟨_,_,run,bound,.inr ⟨returned_index tab.space hi slot free data.toFrame post pc,
    arena,fun _ => tag⟩⟩
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LogHeads.Append (parent pointer)
open LowerFrames (addr)
open OwnerMatched.Meter (pending)
variable {l : Layer} {s t : MachineState} {j m : Nat} {a : Account}
    {x y : Word} {ans : BitVec 256}

open Uniform2752.Digest (Place)
open OwnerMatched.Meter (moved)

open LowerFrames (count addr_nat count_le)
open OwnerMatched.Meter (stored_deep effect)
structure SaveSite (l : Layer) (a : Account) (j m : Nat) (s : MachineState) : Prop where
  arena : Arena l a s
  lo : 2 ≤ j
  hi : j < count l
  free : a.len j < capacity l j
  tab : HT3.Matched.Table s (a.len j) m
  base : TopHash.start s = lists l j
  slot : TopHash.slot s = record l j (a.len j)
  ptr : s.getReg .x4 = addr j
  mode : s.getReg .x7 = 0
  ctrl : s.getReg .x3 = 0xb2000
  root : s.getReg .x6 = addr 1
  par : TopHash.parent s = addr (j/2)
  front : j < 4 → m ≤ 128 ∧ pointer s (s.getReg .x4 + 8) = heads l j

theorem SaveSite.deep (p : Place) (site : SaveSite l a j m s)
    (data : TopHash.Parsed s t ans x y) (deep : 4 ≤ j)
    (pair : j < count l / 2 → Both l a j (x,y)) :
    ∃ u cost, Steps SignerLog.image (pending l t) cost cost u ∧ cost ≤ 7*a.len j+10 ∧
      SaveResult p l a j s u := by
  have hi := site.hi.trans_le (count_le l)
  have low : (s.getReg .x4).toNat < 0xc0000 := by
    rw [site.ptr,addr_nat hi.le,LowerFrames.base]
    omega
  have below : TopHash.parent t ≠ t.getReg .x6 := by
    have gap : 0x2060 ≤ (s.getReg .x4 + 16).toNat := by
      rw [BitVec.toNat_add_of_lt (by change (s.getReg .x4).toNat + 16 < 2^64; omega)]
      change 0x2060 ≤ (s.getReg .x4).toNat + 16
      have := site.tab.space.nodeFrame.lo
      omega
    have par : TopHash.parent t = TopHash.parent s := by
      rw [TopHash.parent,TopHash.parent,data.regs .x4 (by decide),data.mem _ (.inr gap)]
    rw [par,site.par,data.regs .x6 (by decide),site.root]
    intro eq
    have h := congrArg BitVec.toNat eq
    rw [addr_nat (by omega : j/2 ≤ 1984),addr_nat (by decide : 1 ≤ 1984),
      LowerFrames.base,LowerFrames.base] at h
    omega
  obtain ⟨u,c,run,le,out⟩ := stored_deep l (moved site.tab data.toFrame)
    ((data.regs .x7 (by decide)).trans site.mode) below
  have e := effect site.tab site.mode data.toFrame out
  have arena := site.arena.deep deep site.hi site.free site.tab site.base site.slot
    low site.mode data.toFrame (by rw [data.left,data.right]; exact pair) out
  exact ⟨_,_,run,le,.inr ⟨returned_deep e site.hi site.base site.slot site.free,
    arena,by intro h; omega⟩⟩
end

end Alias29.U2752.LogHeap.Meter
