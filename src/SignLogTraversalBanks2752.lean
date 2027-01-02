import SignLogHT3Adapter2752
import SignLogHT3WalkPair2752
import SignLogBootBanks2752
import TopBatchTips2752
import HT3LoopOutside2752
import TopBatchOutput2752
import SignLogHeapBankFrame2752
import HT3RootSigner2752
namespace Alias29.U2752.SignerLog.HT3Walk
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open HT3.Launch.Layout (walkStart walkCapacity walkShape)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

variable {r s t u v : MachineState} {h : Hash} {seed : BitVec 128} {ra sp : Word}
  {c st : Nat → Nat} {cur : Nat → Word} {j : Nat} {base q : Word}

theorem installedEnd (a : HT3.Launch.Loaded .sign h seed ra sp r) (lo : 2 ≤ j) (hi : j < 824) :
    listStart r j + 32 * cap j ≤ 0x4d7210 := by
  rw [walkStart a (by omega) hi,walkCapacity lo]
  exact (HT3.Launch.Layout.range hi).2

theorem writtenBelow (a : HT3.Launch.Loaded .sign h seed ra sp r) (w : Written r q) :
    q.toNat < 0x4d7210 := by
  rcases w with port | ⟨i,_,hi,rfl|rfl⟩ | ⟨i,lo,hi,_,lt⟩
  · unfold portArea at port
    omega
  · exact lt_trans (frame_lt hi) (by decide)
  · have eq := frame_add_nat hi 24 (by decide)
    change (frame i + BitVec.ofNat 64 24).toNat < _
    omega
  · exact lt_of_lt_of_le lt (installedEnd a lo hi)

theorem Heap.bankFrame (heap : Heap r s c st cur) (a : HT3.Launch.Loaded .sign h seed ra sp r) :
    BankFrame r s := by
  intro x lo _
  exact heap.outside x fun bad => by have := writtenBelow a bad; omega

theorem Heap.startup (heap : Heap r s c st cur) (a : HT3.Launch.Loaded .sign h seed ra sp r)
    (banks : StartupBanks r) : StartupBanks s := banks.move (heap.bankFrame a)

theorem Heap.slotEnd (heap : Heap r s c st cur) (a : HT3.Launch.Loaded .sign h seed ra sp r)
    (ptr : s.getReg .x4 = frame j) (lo : 2 ≤ j) (hi : j < 824) (room : c j < cap j) :
    (TopHash.slot s).toNat + 32 ≤ 0x4d7210 := by
  rw [(slot_nat_of heap ptr lo hi).1]
  have bound := installedEnd a lo hi
  omega

theorem Heap.insertFrame (heap : Heap r s c st cur) (a : HT3.Launch.Loaded .sign h seed ra sp r)
    (ptr : s.getReg .x4 = frame j) (lo : 2 ≤ j) (hi : j < 824) (room : c j < cap j)
    (e : Store s t u v (c j) base) : BankFrame s v := by
  intro x low _
  refine store_mem heap (walkShape a) ptr lo hi room e x ?_ ?_ ?_
  · rintro rfl
    have := frame_lt hi
    omega
  · unfold portArea
    omega
  · intro hit
    have := lt_of_lt_of_le hit.2 (installedEnd a lo hi)
    omega

theorem writeFrame {w : Word} (ptr : s.getReg .x4 = frame j) (hi : j < 824)
    (write : TopSeek.Write s t w) : BankFrame s t := by
  intro x low _
  apply write.keep
  rw [stateAddr_frame ptr]
  rintro rfl
  rw [frame_add_nat hi 24 (by decide)] at low
  omega

/-- First pass, including arbitrary alternations of read-only seek and
draw segments, cursor saves, step advances, tip and pair insertions. -/
inductive FirstPass (r : MachineState) : MachineState → Prop
  | start : FirstPass r r
  | read {s t : MachineState} : FirstPass r s → TopSeek.Kept s t → FirstPass r t
  | write {s t : MachineState} {j : Nat} {w : Word} : FirstPass r s → s.getReg .x4 = frame j → j < 824 →
      TopSeek.Write s t w → FirstPass r t
  | insert {s t u v : MachineState} {c st : Nat → Nat} {cur : Nat → Word} {j : Nat} {base : Word} : FirstPass r s → Heap r s c st cur →
      s.getReg .x4 = frame j → 2 ≤ j → j < 824 → c j < cap j →
      Store s t u v (c j) base → FirstPass r v

theorem FirstPass.frameBanks (p : FirstPass r s) (a : HT3.Launch.Loaded .sign h seed ra sp r) :
    BankFrame r s := by
  induction p with
  | start => exact fun _ _ _ => rfl
  | read _ kept ih => exact ih.trans fun x _ _ => congrFun kept.mem x
  | write _ ptr hi w ih => exact ih.trans (writeFrame ptr hi w)
  | insert _ heap ptr lo hi room e ih => exact ih.trans (heap.insertFrame a ptr lo hi room e)
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch.Layout (start mono last walkShape walkStart list_word roundtrip)
open HT3.Frames (capacity addr)
open TopBatch (read)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2300000

variable {r s t : MachineState} {h : Hash} {seed : BitVec 128} {ra sp : Word}
  {c st : Nat → Nat} {cur : Nat → Word} {j k : Nat}

def node (j : Nat) := 0x92000 + 64*j

def Pool (s : MachineState) : Prop :=
  ∀ j, 2 ≤ j → j < 824 →
    read s (node j) = start j ∧
    read s (node j+48) = start j + 64 * capacity j ∧
    read s (node j+56) = start j + 68 * capacity j

theorem allocation (hi : j < 824) :
    0xc0000 ≤ start j ∧ start j + 72 * capacity j ≤ 0x4d7210 := by
  have eq := mono (show j+1 ≤ 824 from hi)
  rw [last,start] at eq
  exact ⟨mono (Nat.zero_le j),eq⟩

theorem readAt (s : MachineState) (hi : j < 824) (k : Nat) :
    read s (node j+k) = (TopSeek.word s (addr j) k).toNat := by
  have al : (addr j).toNat % 8 = 0 := by rw [HT3.Frames.addr_nat (by omega)]; omega
  rw [TopSeek.word_eq_getWord32 al,toNat_zext32,TopBatch.read,TopBatch.w,BitVec.ofNat_add] <;> rfl

theorem readStart (s : MachineState) (hi : j < 824) :
    read s (node j) = listStart s j := by
  have eq := readAt s hi 0
  rw [Nat.add_zero,TopSeek.word,show alignToDword (BitVec.ofNat 64 0) = 0#64 from rfl,
    BitVec.add_zero,toNat_zext32] at eq
  exact eq

theorem outputWord (j : Nat) :
    HT3.Frames.output j (HT3.Frames.lists j) = HT3.Frames.w (start j + 64 * capacity j) := by
  rw [HT3.Frames.output,HT3.Launch.Layout.limit_word]
  rw [show start j + 64 * capacity j = start j + 32 * capacity j + capacity j * 32 by omega]
  simp only [HT3.Frames.w,BitVec.shiftLeft_eq_mul_twoPow,BitVec.ofNat_add,BitVec.ofNat_mul] <;> rfl

theorem stopWord (j : Nat) :
    HT3.Frames.stop j (HT3.Frames.lists j) = HT3.Frames.w (start j + 68 * capacity j) := by
  rw [HT3.Frames.stop,outputWord]
  rw [show start j + 68 * capacity j = start j + 64 * capacity j + capacity j * 4 by omega]
  simp only [HT3.Frames.w,BitVec.shiftLeft_eq_mul_twoPow,BitVec.ofNat_add,BitVec.ofNat_mul] <;> rfl

theorem Heap.pool (heap : Heap r s c st cur) (a : HT3.Launch.Loaded .sign h seed ra sp r) :
    Pool s := by
  intro i lo hi
  refine ⟨(readStart s hi).trans ((heap.start i (by omega) hi).trans
    (walkStart a (by omega) hi)),?_⟩
  have shape := walkShape a
  obtain ⟨_,_,u,_,_,_,_,_,_,_,_,record,par⟩ := a.trace
  obtain ⟨orig,v,init,mem⟩ := record.snapshot.init
  have fields := init.readback i (by omega) hi
  have bounds := (allocation hi).2
  have fixed (d : Nat) (hd : d = 48 ∨ d = 56)
      (align : alignToDword (BitVec.ofNat 64 d) = BitVec.ofNat 64 d) :
      read s (node i+d) = read v (node i+d) := by
    have nat := frame_add_nat hi d (by omega)
    have ne : frame i + BitVec.ofNat 64 d ≠ addr 512 := by
      intro bad
      rw [bad,HT3.Frames.addr_nat (by decide)] at nat
      omega
    have ne' : frame i + BitVec.ofNat 64 d ≠ addr 256 + 24 := by
      intro bad
      rw [bad,show addr 256 + 24 = (0x96018 : Word) from rfl] at nat
      change 0x96018 = 0x92000 + 64*i + d at nat
      omega
    have same := (heap.static shape (by omega : 1 ≤ i) hi d (by omega) (by omega)
      (by omega) (by omega)).trans ((par.keep _ ne ne').trans (mem _ (by omega) (by omega)))
    rw [readAt s hi,readAt v hi,TopSeek.word,TopSeek.word,align]
    change s.getMem (addr i + BitVec.ofNat 64 d) = v.getMem (addr i + BitVec.ofNat 64 d) at same
    rw [same]
  have al : (addr i).toNat % 8 = 0 := by rw [HT3.Frames.addr_nat (by omega)]; omega
  constructor
  · rw [fixed 48 (.inl rfl) rfl,readAt v hi,TopSeek.word_eq_getWord32 al]
    rw (config := { transparency := .default }) [fields.out,outputWord,roundtrip (by omega)]
    rw [HT3.Frames.w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  · rw [fixed 56 (.inr rfl) rfl,readAt v hi,TopSeek.word_eq_getWord32 al]
    rw (config := { transparency := .default }) [fields.stop,stopWord,roundtrip (by omega)]
    rw [HT3.Frames.w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open Signer.Scan.Attached.Route.LowerCall.Batch (InMemory mem_of_halves steps_outside)
open TopBatch (read Valid Items)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

variable {im : Image} {b : Word} {s t : MachineState} {j a n d p m k c : Nat}
  {g : HT3.Loop.Layout} {xs : Items} {cost : ExecCost}

theorem Pool.preserve (pool : Pool s) (hi : j < 824)
    (eq : ∀ z, Valid z → 0x92000 ≤ z → z < 0x9ee00 →
      z ≠ node j+4 → z ≠ node j+44 → z ≠ node j+52 → read t z = read s z) :
    Pool t := by
  intro i il ih
  obtain ⟨first,out,stop⟩ := pool i il ih
  refine ⟨(eq _ ?_ ?_ ?_ ?_ ?_ ?_).trans first,
    (eq _ ?_ ?_ ?_ ?_ ?_ ?_).trans out,(eq _ ?_ ?_ ?_ ?_ ?_ ?_).trans stop⟩
  all_goals unfold node; try unfold Valid
  all_goals omega

theorem Pool.tip (pool : Pool s) (lo : 2 ≤ j) (hi : j < 824)
    (input : TopBatch.Tip s (node j) a n d)
    (done : TopBatch.FinishedTip b s t (node j) a n d) :
    Pool t ∧ BankFrame s t := by
  obtain ⟨first,out,_⟩ := pool j lo hi
  rw [input.first] at first
  rw [input.out] at out
  obtain ⟨left,right⟩ := allocation hi
  have room := input.room
  have endPtr : d + 4*n ≤ 0x4d7210 := by omega
  constructor
  · apply pool.preserve hi
    intro z ok _ top _ x y
    exact done.words z ok x y (.inl (by omega))
  · intro q low _
    exact done.mem q (.inr (by unfold node; omega)) (.inr (by omega))

theorem Pool.batch (pool : Pool s) (lo : 2 ≤ j) (hi : j < 824)
    (site : g.f = node j) (input : HT3.Loop.Input g p m s)
    (done : HT3.Loop.Batch im b g p m s t xs cost) :
    Pool t ∧ BankFrame s t := by
  obtain ⟨first,_,stop⟩ := pool j lo hi
  rw [← site,input.start] at first
  rw [← site,input.stop] at stop
  obtain ⟨left,right⟩ := allocation hi
  have endPtr : g.d + 4*g.cap ≤ 0x4d7210 := by omega
  constructor
  · apply pool.preserve hi
    intro z ok low top x y w
    exact done.unchanged z ok (.inr (by omega)) (by rw [site]; exact x)
      (by rw [site]; exact y) (by rw [site]; exact w) (.inl (by omega))
  · intro q low _
    exact done.memory input.toBounds q (.inr (by omega))
      (.inr (by rw [site]; unfold node; omega)) (.inr (by omega))

/-- The short internal return writes only COMPLETE, USED and a possible
single pointer. The instruction path also covers unaligned memory keys. -/
theorem Pool.short (pool : Pool s) (lo : 2 ≤ j) (hi : j < 824)
    (input : TopBatch.Internal s (node j) a n d)
    (run : Steps im s k c t)
    (done : TopBatch.Returned b s t (node j) a n d xs) :
    Pool t ∧ BankFrame s t := by
  have out := (pool j lo hi).2.1
  rw [input.out] at out
  obtain ⟨left,right⟩ := allocation hi
  have lim : node j + 56 ≤ 0x9ee00 := by unfold node; omega
  constructor
  · apply pool.preserve hi
    intro z ok _ top _ x y
    exact done.words z ok x y (by omega)
  · intro q low _
    by_cases valid : InMemory q
    · obtain ⟨align,bound⟩ := valid
      refine mem_of_halves ⟨align,bound⟩ ?_ ?_
      all_goals exact done.words _ ⟨by omega,by omega⟩ (by omega) (by omega) (by omega)
    · exact steps_outside run valid
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open HT3.Launch.Layout (walkCapacity)
open TopBatch (read)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {s t u v : MachineState} {j n : Nat} {b w : Word}

theorem Pool.atOffsets (pool : Pool s)
    (first : ∀ i, 2 ≤ i → i < 824 → listStart t i = listStart s i)
    (same : ∀ i, 2 ≤ i → i < 824 → ∀ d : Nat, d = 48 ∨ d = 56 →
      t.getMem (frame i + BitVec.ofNat 64 d) = s.getMem (frame i + BitVec.ofNat 64 d)) :
    Pool t := by
  intro i lo hi
  obtain ⟨base,out,stop⟩ := pool i lo hi
  refine ⟨(readStart t hi).trans ((first i lo hi).trans ((readStart s hi).symm.trans base)),?_⟩
  have eq (d : Nat) (hd : d = 48 ∨ d = 56)
      (al : alignToDword (BitVec.ofNat 64 d) = BitVec.ofNat 64 d) :
      read t (node i+d) = read s (node i+d) := by
    have e := same i lo hi d hd
    change t.getMem (HT3.Frames.addr i + BitVec.ofNat 64 d) =
      s.getMem (HT3.Frames.addr i + BitVec.ofNat 64 d) at e
    rw [readAt t hi,readAt s hi,TopSeek.word,TopSeek.word,al,e]
  exact ⟨(eq 48 (.inl rfl) rfl).trans out,(eq 56 (.inr rfl) rfl).trans stop⟩

theorem Pool.write (pool : Pool s) (ptr : s.getReg .x4 = frame j) (hi : j < 824)
    (save : TopSeek.Write s t w) : Pool t ∧ BankFrame s t := by
  have eq (i : Nat) (ih : i < 824) (d : Nat) (hd : d = 0 ∨ d = 48 ∨ d = 56) :
      t.getMem (frame i + BitVec.ofNat 64 d) = s.getMem (frame i + BitVec.ofNat 64 d) := by
    apply save.keep
    rw [stateAddr_frame ptr]
    intro bad
    have nat := congrArg BitVec.toNat bad
    rw [frame_add_nat ih d (by omega),frame_add_nat hi 24 (by decide)] at nat
    omega
  refine ⟨pool.atOffsets ?_ (fun i _ ih d hd => eq i ih d (.inr hd)),writeFrame ptr hi save⟩
  intro i _ ih
  have base : t.getMem (frame i) = s.getMem (frame i) := by
    simpa using eq i ih 0 (.inl rfl)
  rw [listStart,listStart,base]

theorem Pool.store (pool : Pool s) (ptr : s.getReg .x4 = frame j)
    (lo : 2 ≤ j) (hi : j < 824) (room : n < cap j)
    (count : listEnd s j = listStart s j + 32*n) (e : Store s t u v n b) :
    Pool v ∧ BankFrame s v := by
  have base := (readStart s hi).symm.trans (pool j lo hi).1
  obtain ⟨low,high⟩ := allocation hi
  rw [← base,← walkCapacity lo] at high
  rw [← base] at low
  have slotN : (TopHash.slot s).toNat = listStart s j + 32*n := by
    rw [TopHash.slot,ptr,toNat_zext32,← count] <;> rfl
  have startN : (TopHash.start s).toNat = listStart s j := by
    rw [TopHash.start,ptr,toNat_zext32] <;> rfl
  have keep := store_mem_at (r := s) ptr hi room e slotN startN (by omega) (by omega)
  have fj := frame_nat (j := j) (by omega)
  have other (i : Nat) (ih : i < 824) (d : Nat) (hd : d < 64) (ne : i ≠ j ∨ d ≠ 0) :
      v.getMem (frame i + BitVec.ofNat 64 d) = s.getMem (frame i + BitVec.ofNat 64 d) := by
    have pos := frame_add_nat ih d hd
    apply keep
    · intro bad
      rw [bad,fj] at pos
      omega
    · unfold portArea; omega
    · unfold listArea; omega
  constructor
  · apply pool.atOffsets
    · intro i _ ih
      by_cases same : i = j
      · subst i
        obtain ⟨_,_,_,_,p,parsed,pslot,entry⟩ := e.saved
        have gt (q : Word) : t.getMem q = s.getMem q := by
          simp only [MachineState.getMem,e.mem]
        have slotT : TopHash.slot t = TopHash.slot s := by
          rw [TopHash.slot,TopHash.slot,e.frame,gt]
        have x4u : u.getReg .x4 = frame j := ((entry.kept .x4 (by decide)).trans
          (parsed.regs .x4 (by decide))).trans (e.frame.trans ptr)
        have uj : u.getMem (frame j) = s.getMem (frame j) := by
          rw [entry.mem _ (.inl (by rw [pslot,slotT,slotN,fj]; omega)),
            parsed.mem _ (.inr (by rw [fj]; omega)),gt]
        unfold listStart
        rw [← x4u,e.exit.start,x4u,uj]
      · have eq : v.getMem (frame i) = s.getMem (frame i) := by
          simpa using other i ih 0 (by decide) (.inl same)
        rw [listStart,listStart,eq]
    · exact fun i _ ih d hd => other i ih d (by omega) (.inr (by omega))
  · intro q lower _
    apply keep
    · rintro rfl; omega
    · unfold portArea; omega
    · unfold listArea; omega
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {r s t u v : MachineState} {h : Hash} {seed : BitVec 128} {ra sp : Word}
  {c st : Nat → Nat} {cur : Nat → Word} {i j : Nat}

inductive WalkWrites (r : MachineState) : MachineState → Prop
  | start : WalkWrites r r
  | read {s t : MachineState} : WalkWrites r s → t.mem = s.mem → WalkWrites r t
  | write {s t : MachineState} {j : Nat} {w : Word} : WalkWrites r s → s.getReg .x4 = frame j → j < 824 →
      TopSeek.Write s t w → WalkWrites r t
  | put {s t u v : MachineState} {j n : Nat} {b : Word} : WalkWrites r s → s.getReg .x4 = frame j →
      2 ≤ j → j < 824 → n < cap j → listEnd s j = listStart s j + 32*n →
      Store s t u v n b → WalkWrites r v
  | tip {s t : MachineState} {j a n d : Nat} {b : Word} : WalkWrites r s → 2 ≤ j → j < 824 →
      TopBatch.Tip s (node j) a n d → TopBatch.FinishedTip b s t (node j) a n d →
      WalkWrites r t
  | batch {s t : MachineState} {j : Nat} {im : Image} {b : Word} {p m : Nat} {xs : _} {cost : _} {g : HT3.Loop.Layout} : WalkWrites r s →
      2 ≤ j → j < 824 → g.f = node j → HT3.Loop.Input g p m s →
      HT3.Loop.Batch im b g p m s t xs cost → WalkWrites r t
  | short {s t : MachineState} {j : Nat} {im : Image} {b : Word} {k cycles a n d : Nat} {xs : _} : WalkWrites r s → 2 ≤ j → j < 824 →
      TopBatch.Internal s (node j) a n d → Steps im s k cycles t →
      TopBatch.Returned b s t (node j) a n d xs → WalkWrites r t

theorem WalkWrites.preserve (path : WalkWrites r s) (init : Pool r) :
    Pool s ∧ BankFrame r s := by
  induction path with
  | start => exact ⟨init,fun _ _ _ => rfl⟩
  | read _ eq ih =>
    refine ⟨ih.1.preserve (j := 2) (by decide) ?_,ih.2.trans ?_⟩
    · exact fun z _ _ _ _ _ _ => TopBatch.read_congr eq z
    · intro q _ _
      simp only [MachineState.getMem,eq]
  | write _ ptr hi save ih =>
    have step := ih.1.write ptr hi save
    exact ⟨step.1,ih.2.trans step.2⟩
  | put _ ptr lo hi room count e ih =>
    have step := ih.1.store ptr lo hi room count e
    exact ⟨step.1,ih.2.trans step.2⟩
  | tip _ lo hi input done ih =>
    have step := ih.1.tip lo hi input done
    exact ⟨step.1,ih.2.trans step.2⟩
  | batch _ lo hi site input done ih =>
    have step := ih.1.batch lo hi site input done
    exact ⟨step.1,ih.2.trans step.2⟩
  | short _ lo hi input run done ih =>
    have step := ih.1.short lo hi input run done
    exact ⟨step.1,ih.2.trans step.2⟩

theorem WalkWrites.afterHeap (path : WalkWrites s t)
    (a : HT3.Launch.Loaded .sign h seed ra sp r) (heap : Heap r s c st cur) :
    BankFrame r t :=
  (heap.bankFrame a).trans (path.preserve (heap.pool a)).2

theorem WalkWrites.fromSeek (path : WalkWrites r t) (a : HT3.Launch.Loaded .sign h seed ra sp r) :
    BankFrame r t := path.afterHeap a (HT3.Launch.Layout.walkHeap a)

theorem WalkWrites.copied (path : WalkWrites r t) (a : HT3.Launch.Loaded .sign h seed ra sp r)
    (boot : StartupBanks r) (done : HT3.Root.Copied t u i j) : StartupBanks u :=
  boot.move ((path.fromSeek a).trans fun q lo _ => done.prior q (by omega))

theorem WalkWrites.saved {m n : Nat} {src : Nat → Word} (path : WalkWrites r t)
    (a : HT3.Launch.Loaded .sign h seed ra sp r) (boot : StartupBanks r)
    (hit : HT3.Root.Accepted t u 0x1010 m n i j)
    (done : Signer.SaveTop.Done (u.setPC 0x1018) v src) : StartupBanks v := by
  apply boot.move
  refine (path.fromSeek a).trans ?_
  intro q lo _
  refine (done.frame q (.inr (by omega))).trans ?_
  change u.getMem q = t.getMem q
  simp only [MachineState.getMem,hit.mem]
end
end Alias29.U2752.SignerLog.HT3Walk
