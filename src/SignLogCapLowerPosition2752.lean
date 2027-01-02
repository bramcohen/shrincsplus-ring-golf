import SignLogCapLowerFrameMove2752
import SignLogCapLowerRest2752
import SignLogCapLowerReadSite2752
import SignLogCapLowerBranch2752
import SignLogCapLowerUntil2752
import SignLogCapLowerCycle2752
namespace Alias29.U2752.LogHeap.Meter
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count addr)
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000

open LowerFrames (base count_le)
variable {l : Layer} {s t : MachineState} {a b : Account} {i j : Nat} {x : Word}

open Signer.Scan.Attached.Route.LowerCall (Again)
open Signer.Scan.Stores.UpperOffer (Outside)
open Signer.Scan.Stores.UpperOffer.Callback (Away Unchanged)
variable {h : Hash}

theorem again_frame (go : Again h l s t) (hi : j < count l) (small : x.toNat < 64) :
    t.getMem (addr j+x) = s.getMem (addr j+x) := by
  have high := hi.trans_le (count_le l)
  have bound : 0x92000 ≤ (addr j+x).toNat ∧ (addr j+x).toNat < 0xb1000 := by
    rw [offset_num hi small,base]
    omega
  apply go.done.frame
  · unfold Away Outside Unchanged
    refine ⟨.inl (by omega),.inr (by omega),.inr (by omega),?_⟩
    intro e
    rw [e] at bound
    exact absurd bound.1 (by decide)
  · intro e
    rw [e] at bound
    exact absurd bound.1 (by decide)

theorem Frames.resume (fs : Frames l a s) (go : Again h l s t) : Frames l a t :=
  fs.move rfl (fun _ _ hi _ hx => again_frame go hi hx.bound)
end
section
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count addr)
open LowerFrames (base count_le)
open TopSeek.Deep (Changed)
open TopSeek (stateAddr)
open WordMem
variable {l : Layer} {a b : Account} {s t : MachineState} {i j step r v : Nat} {x : Word}

def Others (l : Layer) (a : Account) (s : MachineState) (i : Nat) :=
  ∀ j ∈ below l, j ≠ i → Rest l a s j

def AllRows (l : Layer) (a : Account) (s : MachineState) :=
  ∀ j ∈ below l, Rest l a s j

theorem all_empty (read : ∀ j, 1 ≤ j → j < count l → Fields l j s) :
    AllRows l Account.empty s := by
  intro j hj
  have h := Finset.mem_Ico.mp hj
  have hi : j < count l := by omega
  exact .inl ⟨0,control_empty (read j (by omega) hi) hi,Lengths.initial j,rfl⟩

theorem AllRows.others (all : AllRows l a s) (i : Nat) : Others l a s i :=
  fun j hj _ => all j hj

theorem Others.restore (all : Others l a s i) (row : Rest l a s i) : AllRows l a s := by
  intro j hj
  by_cases e : j = i
  · exact e.symm ▸ row
  · exact all j hj e

theorem Others.scan (all : Others l a s i) (hi : i < count l)
    (ptr : s.getReg .x4 = addr i) (chg : Changed s t x) (v : Nat) :
    Others l (a.scan i v) t i := by
  intro j hj ne
  have h := Finset.mem_Ico.mp hj
  refine (all j hj ne).move ?_ (fun _ _ => rfl) ?_
  · apply chg.keep
    rw [stateAddr,ptr]
    intro eq
    exact ne (offset_eq (by omega : j < count l) hi (by decide) (by decide) eq).1
  · simp only [Account.scan,if_neg ne]

theorem Returned.control (out : Returned l s t) (hi : i < count l)
    (ptr : s.getReg .x4 = addr i) (hj : j < count l) :
    t.getMem (addr j+24) = s.getMem (addr j+24) := by
  have high := hj.trans_le (count_le l)
  apply out.mem
  · unfold Untouched OffArena
    rw [offset_num hj (by decide : (24 : Word).toNat < 64),base,show (24 : Word).toNat = 24 by rfl]
    omega
  · rw [ptr]
    intro e
    have bad := (offset_eq hj hi (by decide : (24 : Word).toNat < 64)
      (by decide : (0#64).toNat < 64) (e.trans (BitVec.add_zero _).symm)).2
    exact absurd bad (by decide)

theorem AllRows.returned (all : AllRows l a s) (out : Returned l s t)
    (hi : i < count l) (ptr : s.getReg .x4 = addr i) :
    Others l (a.bump i) t (i/2) := by
  intro j hj ne
  have := Finset.mem_Ico.mp hj
  refine (all j hj).move (out.control hi ptr (by omega)) ?_ rfl
  intro k parent
  have diff : k ≠ i := by omega
  simp [Account.bump,diff]
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count addr)
open LowerFrames (base addr_nat count_le)
variable {l : Layer} {s t : MachineState} {a b : Account} {i j : Nat} {x : Word}

theorem Frames.returned (fs : Frames l a s) (r : Returned l s t)
    (ptr : s.getReg .x4 = addr i) (lo : 2 ≤ i) (hi : i < count l)
    (free : a.len i < capacity l i) : Frames l (a.bump i) t := by
  have root : (a.bump i).len 1 = 0 := by
    simp only [Account.bump,if_neg (by omega : 1 ≠ i),fs.root]
  refine ⟨?_,root⟩
  intro j small hj
  have f := fs.read j small hj
  have later : Later s t j := by
    intro x hx
    have fixed : FixedOffset x := .inr hx
    apply r.mem _ (fixed.safe hj)
    rw [ptr]
    intro eq
    have bad := (offset_eq hj hi fixed.bound (by decide : (0#64).toNat < 64)
      (eq.trans (BitVec.add_zero _).symm)).2
    rw [bad] at hx
    exact absurd hx (by decide)
  by_cases same : j = i
  · subst j
    obtain ⟨st,slot,_⟩ := f.current ptr
    have node := (r.regs .x4 (by decide)).trans ptr
    have first := r.startEq.trans st
    rw [TopHash.start,node] at first
    have pos : TopHash.slot t = record l i ((a.bump i).len i) := by
      have len : (a.bump i).len i = a.len i + 1 := by simp [Account.bump]
      apply BitVec.eq_of_toNat_eq
      rw [r.finish,slot,len,record_num hi free.le,record_num hi free]
      omega
    rw [TopHash.slot,node] at pos
    apply f.update later
    · rw [TopSeek.word,show alignToDword (BitVec.ofNat 64 0) = 0#64 from rfl,BitVec.add_zero]
      exact first
    · rw [TopSeek.word,show alignToDword (BitVec.ofNat 64 4) = 0#64 from rfl,BitVec.add_zero]
      exact pos
  · have len : (a.bump i).len j = a.len j := by simp [Account.bump,same]
    rw [len]
    apply f.move later
    have safe := FixedOffset.safe (x := 0#64) (.inl rfl) hj
    rw [BitVec.add_zero] at safe
    apply r.mem _ safe
    rw [ptr]
    intro eq
    have h := congrArg BitVec.toNat eq
    rw [addr_nat (hj.trans_le (count_le l)).le,addr_nat (hi.trans_le (count_le l)).le,base,base] at h
    omega
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count addr)
open LowerFrames (base count_le)
open TopSeek.Deep (Changed)
open TopSeek (stateAddr)
open WordMem
variable {l : Layer} {a b : Account} {s t : MachineState} {i j step r v : Nat} {x : Word}

open Signer.Scan.Attached.Route.LowerCall (Again)
open Signer.Scan.Stores.UpperOffer (Snapshot)
variable {h : Hash}

structure Settings (s : MachineState) : Prop where
  ports : TopHash.Ports s
  ctrl : s.getReg .x3 = 0xb2000
  root : s.getReg .x6 = addr 1
  mode : s.getReg .x7 = 0

structure Core (l : Layer) (a : Account) (s : MachineState) : Prop extends Settings s where
  frames : Frames l a s
  arena : Arena l a s

theorem Settings.move (c : Settings s) {rs : List Reg} (reg : RegsPreserved rs s t)
    (free : ∀ r ∈ [Reg.x5,.x10,.x11,.x12,.x27,.x3,.x6,.x7], r ∉ rs) : Settings t :=
  ⟨⟨(reg _ (free _ (by decide))).trans c.ports.mode,
    (reg _ (free _ (by decide))).trans c.ports.src,
    (reg _ (free _ (by decide))).trans c.ports.bytes,
    (reg _ (free _ (by decide))).trans c.ports.dst,
    (reg _ (free _ (by decide))).trans c.ports.radix⟩,
    (reg _ (free _ (by decide))).trans c.ctrl,
    (reg _ (free _ (by decide))).trans c.root,
    (reg _ (free _ (by decide))).trans c.mode⟩

theorem Core.kept (c : Core l a s) (keep : TopSeek.Kept s t) : Core l a t :=
  ⟨c.toSettings.move keep.regs (by intro z; cases z <;> decide),
    c.frames.move rfl (fun _ _ _ _ _ => congrFun keep.mem _),
    c.arena.above (fun _ _ => congrFun keep.mem _) c.arena.valid rfl⟩

theorem Core.changed (c : Core l a s) (hi : i < count l)
    (ptr : s.getReg .x4 = addr i) (chg : Changed s t x)
    (valid : Account.Valid l (a.scan i v)) : Core l (a.scan i v) t := by
  have low : (stateAddr s).toNat < 0xc0000 := by
    have h := hi.trans_le (count_le l)
    rw [stateAddr,ptr,offset_num hi (by decide : (24 : Word).toNat < 64),
      base,show (24 : Word).toNat = 24 from rfl]
    omega
  exact ⟨c.toSettings.move chg.regs (by intro z; cases z <;> decide),
    c.frames.changed rfl hi ptr chg,c.arena.changed chg low valid rfl⟩

theorem Core.saved (c : Core l a s) (lo : 2 ≤ i) (hi : i < count l)
    (ptr : s.getReg .x4 = addr i) (free : a.len i < capacity l i)
    (out : Returned l s t) (arena : Arena l (a.bump i) t) : Core l (a.bump i) t :=
  ⟨c.toSettings.move out.regs (by intro z; cases z <;> decide),
    c.frames.returned out ptr lo hi free,arena⟩

theorem Core.resume (c : Core l a s) (go : Again h l s t) : Core l a t :=
  ⟨⟨⟨go.next.hash,go.next.src,go.next.len,go.next.dst,
    (congrArg Snapshot.radix go.done.snapshot).trans c.ports.radix⟩,
    go.next.ctrl,(congrArg Snapshot.root go.done.snapshot).trans c.root,
    (congrArg Snapshot.pass go.done.snapshot).trans c.mode⟩,
    c.frames.resume go,c.arena.resume go⟩
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count addr)
open TopSeek.Deep (Changed)
open TopSeek (stateAddr)
open WordMem
variable {l : Layer} {a b : Account} {s t : MachineState} {i d step : Nat}

structure Waiting (l : Layer) (a : Account) (s : MachineState) (i step : Nat) : Prop where
  inner : i ∈ pairs l
  ctrl : Control s i step 0
  len : Lengths a i step 0
  lower : 2 ≤ i → a.swept i = start step ∧ a.len i < capacity l i

inductive Stack (l : Layer) (a : Account) (s : MachineState) : Nat → Nat → Prop where
  | root : Stack l a s 1 0
  | push {i d step : Nat} : Stack l a s i d → Waiting l a s i step →
      Stack l a s (supplier i step) (d+1)

theorem Stack.bounds (path : Stack l a s i d) :
    1 ≤ i ∧ i < count l ∧ d ≤ i ∧ (d = 0 ↔ i = 1) := by
  induction path with
  | root => cases l <;> decide
  | @push j n k _ wait ih =>
    have := Finset.mem_Ico.mp wait.inner
    unfold supplier
    omega

theorem Stack.move (path : Stack l a s i d)
    (mem : ∀ j, j < i → t.getMem (addr j+24) = s.getMem (addr j+24))
    (lens : ∀ j, j/2 < i → b.len j = a.len j)
    (index : ∀ j, j < i → b.swept j = a.swept j) : Stack l b t i d := by
  induction path with
  | root => exact .root
  | @push j n k _ wait ih =>
    have h := Finset.mem_Ico.mp wait.inner
    have lt : j < supplier j k := by unfold supplier; omega
    have earlier := ih (fun z hz => mem z (hz.trans lt))
      (fun z hz => lens z (hz.trans lt)) (fun z hz => index z (hz.trans lt))
    refine .push earlier ⟨wait.inner,wait.ctrl.move (mem _ lt),
      wait.len.retain (fun z hz => lens z (by omega)),?_⟩
    intro lo
    rw [index j lt,lens j (by omega)]
    exact wait.lower lo

theorem Stack.kept (path : Stack l a s i d) (keep : TopSeek.Kept s t) :
    Stack l a t i d :=
  path.move (fun _ _ => congrFun keep.mem _) (fun _ _ => rfl) (fun _ _ => rfl)

theorem Stack.scan {x : Word} (path : Stack l a s i d) (v : Nat)
    (ptr : s.getReg .x4 = addr i) (chg : Changed s t x) : Stack l (a.scan i v) t i d := by
  have hi := path.bounds.2.1
  refine path.move ?_ (fun _ _ => rfl) ?_
  · intro j lt
    apply chg.keep
    rw [stateAddr,ptr]
    intro eq
    exact lt.ne (offset_eq (lt.trans hi) hi (by decide) (by decide) eq).1
  · intro j lt; simp [Account.scan,lt.ne]
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count addr)
open LogHeads.Append (pointer)
open LowerFrames (w)
open WordMem
open LowerFrames (seekPC tipPC)
open LogHeads.FreshDraw (RootFresh)
open Uniform2752.Digest (Place)
variable {l : Layer} {a : Account} {s t : MachineState} {i d step : Nat}

structure Returning (l : Layer) (a : Account) (s : MachineState) (i d step : Nat) : Prop where
  path : Stack l a s i d
  inner : i ∈ pairs l
  rows : Others l a s i
  pc : s.pc = TopSeek.loc (seekPC l) 18
  ptr : s.getReg .x4 = addr (supplier i step)
  ctrl : Control s i step 0
  len : Lengths a i step 1
  lower : 2 ≤ i → a.swept i = start step ∧ a.len i < capacity l i
  label : i = 1 → ∃ z : Fin 128,
    pointer s (record l (supplier i step) (step/2)+24) = w z.val

inductive Point (l : Layer) (a : Account) (s : MachineState) : Nat → Prop where
  | fresh {step : Nat} : AllRows l a s → s.pc = seekPC l → RootFresh s 0x92040 step →
      Lengths a 1 step 0 → Point l a s 38
  | seek {i d : Nat} : Stack l a s i (d+1) → AllRows l a s → s.pc = seekPC l →
      s.getReg .x4 = addr i → Point l a s (64*(d+1))
  | leaf {i d : Nat} : Stack l a s i (d+1) → AllRows l a s → s.pc = tipPC l →
      s.getReg .x4 = addr i → count l/2 ≤ i → a.len i < capacity l i →
      Point l a s (64*(d+1)+6)
  | down {i d step : Nat} : Stack l a s i (d+1) → AllRows l a s → s.pc = seekPC l →
      s.getReg .x4 = addr i → i ∈ below l → a.len i < capacity l i →
      Idle a s i step → Point l a s (64*(d+1)+34)
  | scan {i d step r : Nat} {x : Word} : Stack l a s i (d+1) → Others l a s i →
      s.pc = TopSeek.loc (seekPC l) 24 → i ∈ below l → a.len i < capacity l i →
      Scanning a s i step r x → AtRow s i step r l → Point l a s (64*(d+1)+16)
  | back {i d step : Nat} : Returning l a s i d step → Point l a s (64*d)

def Suspended (p : Place) (l : Layer) (a : Account) (s : MachineState) :=
  AllRows l a s ∧ ∃ step xs z, Lengths a 1 step 1 ∧
    Pending p l step (partner 1 step) (a.len (partner 1 step)) (supplier 1 step)
      (a.len (supplier 1 step)) s xs z

def Entry (p : Place) (l : Layer) : Invariant :=
  fun s b o => ∃ a q, Core l a s ∧ b = blocksLeft l a ∧ o = remaining l a q ∧
    (Point l a s q ∨ (q = 38 ∧ Suspended p l a s))

def Finish (h : Hash) (p : Place) (l : Layer) (a : Account) (s : MachineState) (q : Nat) :=
  Until h p l (Entry p l) s (blocksLeft l a) (remaining l a q)

def Smaller (h : Hash) (p : Place) (l : Layer) (fuel : Nat) :=
  ∀ {b u k}, Core l b u → Point l b u k → remaining l b k < fuel → Finish h p l b u k
end
end
end Alias29.U2752.LogHeap.Meter
