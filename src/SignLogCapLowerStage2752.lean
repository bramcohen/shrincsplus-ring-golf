import SignLogCapLowerTag2752
import SignLogCapLowerAppendLinks2752
import SignLogCapLowerFields2752
import SignLogCapLowerArena2752

namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 22000
set_option maxHeartbeats 1900000

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LogHeads (appending appendPC missPC)
open LogHeads.Append (parent pointer bucket Outcome)
open LogHeads.Scan (saved)
variable {l : Layer} {s t : MachineState} {j k n m : ℕ} {d : Word}
    {ps qs : Fin 128 → List Word} {ends rest : Fin 128 → Word} {xs : List Word}

open Signer.Scan.Attached.Route.LowerCall.Tip (matched)
open LowerFrames (seekPC)

theorem Resident.append_finish (a : Resident l j n s ps ends) (b : Resident l k m s qs rest)
    (ne : j ≠ k) (i : Fin 128) (pc : s.pc = appendPC l)
    (valid : accessValid (s.getReg .x4 + 20) 4 = true)
    (limit : accessValid (s.getReg .x4 + 8) 4 = true)
    (near : parent s = s.getReg .x6) (slot : bucket s = head l j i)
    (lt : n < capacity l j) (atNext : s.getReg .x8 = record l j n)
    (zero : pointer s (s.getReg .x8+28) = 0)
    (mode : s.getReg .x7 = 0) (frame : TopTwins.Frame s) (low : (s.getReg .x4).toNat < 0xc0000) :
    ∃ u t cost, Steps SignerLog.image s cost cost t ∧ cost ≤ 2571 ∧
      Outcome (LogHeads.Append.loaded (appending l s)) u (ends i) (ps i) 256 ∧
      Resident l k m t qs rest ∧
      ((t = u ∧ t.pc = missPC l ∧ t.mem = s.mem) ∨
       (t.pc = TopSeek.loc (seekPC l) 18 ∧
        u.mem = (s.setWord32 (ends i) ((s.getReg .x8).truncate 32)).mem ∧
        OwnerMatched.Written (seekPC l) (matched l) u t ∧
        Resident l j (n+1) t (fun r => if r = i then ps i ++ [s.getReg .x8] else ps r)
          (fun r => if r = i then s.getReg .x8 + 28 else ends r))) := by
  obtain ⟨u,c,run,bound,out,other,miss | saved⟩ :=
    a.appendCall b ne i pc valid limit near slot lt atNext zero
  · exact ⟨u,u,c,run,by omega,out,other,.inl ⟨rfl,miss⟩⟩
  obtain ⟨pos,write,next⟩ := saved
  have node : u.getReg .x4 = s.getReg .x4 := out.regs .x4 (by decide)
  have kept : TopTwins.Frame u := by
    constructor <;> rw [node]
    exacts [frame.aligned,frame.room]
  have lazyMode : u.getReg .x7 = 0 := (out.regs .x7 (by decide)).trans mode
  obtain ⟨t,last,back,done,ours,theirs⟩ :=
    tag_finish pos lazyMode kept (by rw [node]; exact low) next other
  exact ⟨u,t,_,run.trans last,by omega,out,theirs,.inr ⟨back,write,done,ours⟩⟩
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan
open Signer.Scan.Attached (Layer)
open LowerFrames (count)
open OwnerMatched.Meter (pending)
open WordMem
open LogHeads.Append (pointer)
variable {l : Layer} {s t : MachineState} {a : Account} {i j n : ℕ}
    {ps : Fin 128 → List Word} {ends : Fin 128 → Word}

theorem Room.head_gap {x : Word} (r : Room l i x) (hi : i < count l)
    (row : j = 2 ∨ j = 3) (k : Fin 128) :
    (alignToDword (head l j k)).toNat < x.toNat ∨
    x.toNat + 32 ≤ (alignToDword (head l j k)).toNat := by
  have hj := (wide l row).1
  rw [alignToDword_toNat]
  rcases lt_trichotomy i j with lt|rfl|gt
  · have edge := monotone (show i+1 ≤ j from lt) hj.le
    rw [list_step hi] at edge
    rw [head_num hj]
    have := r.hi
    have := r.align
    omega
  · rw [head_num hi]
    have := r.hi
    have := r.align
    omega
  · have edge := monotone (show j+1 ≤ i from gt) hi.le
    have := (head_span (l := l) row k).2
    have := r.lo
    omega

theorem Resident.pending (bank : Resident l j (a.len j) s ps ends)
    (hi : i < count l) (free : a.len i < capacity l i)
    (pos : TopHash.slot s = record l i (a.len i)) (space : TopHash.Space s) :
    Resident l j (a.len j) (OwnerMatched.Meter.pending l s) ps ends := by
  have keep (x : Word) (gap : (alignToDword x).toNat < (record l i (a.len i)).toNat ∨
      (record l i (a.len i)).toNat + 32 ≤ (alignToDword x).toNat) :
      pointer (OwnerMatched.Meter.pending l s) x = pointer s x := by
    rw [pointer,pointer,getWord32_eq,getWord32_eq,OwnerMatched.Meter.away l space _ (pos.symm ▸ gap)]
  refine ⟨bank.row,bank.size,bank.bank.frame ?_ ?_,bank.len⟩
  · exact fun k => keep _ ((room_live hi free (latest l i _)).head_gap hi bank.row k)
  rintro x ⟨n,lt,rfl⟩
  apply keep
  have ok := room_live bank.valid bank.size ⟨n,lt,(rfl : record l j n = _)⟩
  have gap := record_gap bank.valid hi (lt.trans_le bank.size) free (by
    by_cases eq : j = i
    · subst j; exact .inr lt.ne
    exact .inl eq)
  rw [alignToDword_toNat,ok.link bank.valid]
  omega
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LogHeads.Append (pointer)
open LowerFrames (seekPC)
open Signer.Scan.Attached.Route.LowerCall.Tip (matched)
variable {l : Layer} {s t u : MachineState} {a : Account} {j k n : ℕ}
    {ps : Fin 128 → List Word} {ends : Fin 128 → Word} {x : Word}

theorem Resident.tag_saved (b : Resident l j n s ps ends) (i : Fin 128)
    (free : n < capacity l j) (v : BitVec 32) (write : u.mem = (s.setWord32 (ends i) v).mem)
    (out : OwnerMatched.Written (seekPC l) (matched l) u t)
    (low : (u.getReg .x4).toNat < 0xc0000) :
    pointer t (record l j n + 24) = pointer s (record l j n + 24) := by
  have ok := room_live b.valid free (latest l j n)
  have bound := ok.bounds b.valid
  have num : (record l j n + 24).toNat = (record l j n).toNat + 24 := by
    exact BitVec.toNat_add_of_lt (by change (record l j n).toNat + 24 < 2^64; omega)
  have gap : (alignToDword (ends i)).toNat < (record l j n).toNat ∨
      (record l j n).toNat + 32 ≤ (alignToDword (ends i)).toNat := by
    rcases (b.bank.chain i).end_cases with eq|⟨y,hy,eq⟩
    · rw [eq]; exact ok.head_gap b.valid b.row i
    have h := b.bank.used i y hy
    have old := room_live b.valid b.size h
    rw [eq,alignToDword_toNat,old.link b.valid]
    obtain ⟨r,lt,rfl⟩ := h
    rw [record_num b.valid (lt.trans free).le,record_num b.valid free.le]
    omega
  let z := alignToDword (record l j n + 24)
  have size : z.toNat = (record l j n).toNat + 24 := by
    have := ok.align
    unfold z
    rw [alignToDword_toNat,num]
    omega
  have ne : z ≠ u.getReg .x4 := by intro e; rw [← e] at low; omega
  have apart : z ≠ alignToDword (ends i) := by intro e; rw [e] at size; omega
  have same : t.getMem z = s.getMem z := by
    rw [out.mem,if_neg ne]
    have h : u.getMem z = (s.setWord32 (ends i) v).getMem z := congrFun write _
    rw [h,WordMem.setWord32_eq]
    exact MachineState.getMem_setMem_ne apart
  rw [pointer,pointer,WordMem.getWord32_eq,WordMem.getWord32_eq,same]
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LogHeads (appending appendPC missPC)
open LogHeads.Append (parent pointer bucket Outcome)
open LogHeads.Scan (saved)
variable {l : Layer} {s t : MachineState} {j k n m : ℕ} {d : Word}
    {ps qs : Fin 128 → List Word} {ends rest : Fin 128 → Word} {xs : List Word}

open Signer.Scan.Attached.Route.LowerCall.Tip (matched)
open LowerFrames (seekPC)

open OwnerMatched.Meter (pending)
variable {a : Account}

structure Staged (l : Layer) (a : Account) (j : Nat) (s : MachineState) : Prop where
  forest : Forest l (a.bump j) s
  row : j = 2 ∨ j = 3
  indexed : ∀ k, k = 2 ∨ k = 3 → ∃ ps ends, Resident l k (a.len k) s ps ends

theorem Arena.stage (base : Arena l a s) (row : j = 2 ∨ j = 3)
    (free : a.len j < capacity l j) (space : TopHash.Space s)
    (slot : TopHash.slot s = record l j (a.len j))
    (pair : Both l a j (s.getReg .x17,s.getReg .x18)) : Staged l a j (pending l s) := by
  have hi := (wide l row).1
  refine ⟨base.toForest.store (by omega) hi free space slot (fun _ => pair),row,?_⟩
  intro k hk
  obtain ⟨ps,ends,bank⟩ := base.indexed k hk
  exact ⟨_,_,bank.pending hi free slot space⟩

theorem Staged.append (b : Staged l a j s)
    (i : Fin 128) (pc : s.pc = appendPC l)
    (valid : accessValid (s.getReg .x4 + 20) 4 = true)
    (limit : accessValid (s.getReg .x4 + 8) 4 = true)
    (near : parent s = s.getReg .x6) (slot : bucket s = head l j i)
    (lt : a.len j < capacity l j) (atNext : s.getReg .x8 = record l j (a.len j))
    (zero : pointer s (s.getReg .x8+28) = 0)
    (mode : s.getReg .x7 = 0) (frame : TopTwins.Frame s) (low : (s.getReg .x4).toNat < 0xc0000) :
    ∃ u t cost last xs, Steps SignerLog.image s cost cost t ∧ cost ≤ 2571 ∧
      Outcome (LogHeads.Append.loaded (appending l s)) u last xs 256 ∧
      ((t = u ∧ t.pc = missPC l ∧ t.mem = s.mem) ∨
       (t.pc = TopSeek.loc (seekPC l) 18 ∧
        u.mem = (s.setWord32 last ((s.getReg .x8).truncate 32)).mem ∧
        OwnerMatched.Written (seekPC l) (matched l) u t ∧
        Inside l j last ∧
        pointer t (record l j (a.len j)+24) = pointer s (record l j (a.len j)+24) ∧
        Arena l (a.bump j) t)) := by
  let k := 5-j
  have row := b.row
  have hk : k = 2 ∨ k = 3 := by unfold k; omega
  have ne : j ≠ k := by unfold k; omega
  obtain ⟨ps,ends,ours⟩ := b.indexed j row
  obtain ⟨qs,rest,theirs⟩ := b.indexed k hk
  obtain ⟨u,t,c,run,cost,out,peer,miss|saved⟩ := ours.append_finish theirs ne i pc valid
    limit near slot lt atNext zero mode frame low
  · exact ⟨_,_,_,_,_,run,cost,out,.inl miss⟩
  obtain ⟨pos,write,done,next⟩ := saved
  have node : u.getReg .x4 = s.getReg .x4 := out.regs .x4 (by decide)
  have f := b.forest.after_append ours i _ write done (by rw [node]; exact low)
  have tag := ours.tag_saved i lt _ write done (by rw [node]; exact low)
  refine ⟨_,_,_,_,_,run,cost,out,.inr ⟨pos,write,done,ours.last i,tag,f,?_⟩⟩
  intro r hr
  rcases show r = j ∨ r = k by omega with rfl|eq
  · simp only [Account.bump]
    exact ⟨_,_,next⟩
  · rw [eq]
    simp only [Account.bump,if_neg ne.symm]
    exact ⟨_,_,peer⟩
end

end Alias29.U2752.LogHeap.Meter
