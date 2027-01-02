import SignHT3LegacyCode2752
import HT3Descent2752
import TopCall2752
import TopHashEntry

namespace Alias29.U2752.HT3.FirstEntry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open Uniform2752.JoinLabel
open Frames (addr lists First)
set_option maxRecDepth 9000
set_option maxHeartbeats 1400000

variable {s t v u : MachineState} {im : Image} {b p : Word}

private theorem fields (e : First p t v) :
    TopHash.triple v = 0x80000 ∧ TopHash.parent v = addr 256 ∧
      TopHash.slot v = ((lists 512).truncate 32).zeroExtend 64 := by
  have n := e.heap.readback 512 (by decide) (by decide)
  have rd := TopSeek.word_eq_getWord32 (p := addr 512) (by decide) v
  exact ⟨by rw [TopHash.triple, e.frame]; exact (rd 40).trans (congrArg (BitVec.zeroExtend 64) (n.triple (by decide))),
    by rw [TopHash.parent, e.frame]; exact (rd 20).trans (congrArg (BitVec.zeroExtend 64) n.parent),
    by rw [TopHash.slot, e.frame]; exact (rd 4).trans (congrArg (BitVec.zeroExtend 64) n.finish)⟩

private theorem data (e : First p t v) :
    TopHash.Space v ∧ TopHash.modulus v = divisor 1 ∧ TopHash.nonce v = 0 ∧
      TopHash.header v = 0x3100 := by
  obtain ⟨_, parent, slot⟩ := fields e
  have n := e.heap.readback 512 (by decide) (by decide)
  have par := e.heap.readback 256 (by decide) (by decide)
  refine ⟨⟨by rw [e.frame]; constructor <;> decide, by rw [parent]; constructor <;> decide,
      by rw [slot]; constructor <;> decide +kernel, by rw [slot, e.frame]; decide +kernel,
      by rw [slot, parent]; decide +kernel⟩,
    by rw [TopHash.modulus, parent]
       exact (TopSeek.word_eq_getWord32 (p := addr 256) (by decide) v 12).trans
         (congrArg (BitVec.zeroExtend 64) par.modulus),
    ?_, by rw [TopHash.header, e.frame]; exact n.header⟩
  have start : TopHash.start v = ((lists 512).truncate 32).zeroExtend 64 := by
    rw [TopHash.start, e.frame]
    exact (TopSeek.word_eq_getWord32 (p := addr 512) (by decide) v 0).trans
      (congrArg (BitVec.zeroExtend 64) n.start)
  change (TopHash.slot v - TopHash.start v) >>> (5 : Nat) = 0
  rw [← slot] at start; rw [start, BitVec.sub_self]; rfl

private theorem ready (port : TopCall.Ports b s t) (e : First p t v) : TopHash.TipReady v :=
  ⟨⟨(e.kept _ (by decide)).trans port.mode, (e.kept _ (by decide)).trans port.src,
    (e.kept _ (by decide)).trans port.size, (e.kept _ (by decide)).trans port.dst,
    e.radix⟩,
   by rw [e.frame]; constructor <;> decide,
   by rw [(fields e).1]; constructor <;> decide⟩

def words (s : MachineState) : Nat → Word
  | 0 => 0x3100 ||| (s.getMem 0x80010 <<< (40 : Nat)) |||
      (s.getMem 0x80028 <<< (41 : Nat)) ||| (s.getMem 0x80040 <<< (42 : Nat))
  | 1 => s.getMem 0xb2008
  | 2 => s.getMem 0x80000
  | 3 => s.getMem 0x80008
  | 4 => s.getMem 0x80018
  | 5 => s.getMem 0x80020
  | 6 => s.getMem 0x80030
  | 7 => s.getMem 0x80038
  | _ => 0

private theorem request (port : TopCall.Ports b s t) (e : First p t v) :
    TopHash.tipWords v = words s := by
  have triple := (fields e).1
  obtain ⟨_, _, nonce, header⟩ := data e
  have mem (a : Word) (lo : 0x80000 ≤ a.toNat) (hi : a.toNat < 0x80048) :
      v.getMem a = s.getMem a :=
    (e.heap.outside a (.inl (lt_trans hi (by decide)))).trans
      (port.frame a (fun h => by rw [h] at hi; contradiction)
        (fun h => by rw [h] at lo; contradiction))
  funext i
  match i with
  | 0 =>
    rw [TopHash.tipWords, TopHash.tipHeader, triple, header, nonce, words,
      mem _ (by decide) (by decide), mem _ (by decide) (by decide),
      mem _ (by decide) (by decide)]; rfl
  | 1 => exact (e.heap.outside 0x2008 (.inl (by decide))).trans port.packet
  | 2 | 3 | 4 | 5 | 6 | 7 => rw [TopHash.tipWords, triple]; exact mem _ (by decide) (by decide)
  | _+8 => rfl

structure Snapshot (u : MachineState) : Prop where
  control : u.getReg .x3 = 0xb2000
  root : u.getReg .x6 = 0x92040
  last : u.getReg .x28 = addr 823
  ports : TopHash.Ports u
  init : ∃ s v, Frames.Heap 823 s v ∧
    ∀ p : Word, 0x92040 ≤ p.toNat → p.toNat < 0x9ee00 → u.getMem p = v.getMem p

def persistent : List Reg := [.x3,.x5,.x6,.x10,.x11,.x12,.x27]

theorem persistent_kept {l : List Reg} {a c : MachineState}
    (ok : ∀ r ∈ persistent, r ∉ l) (h : RegsPreserved l a c) :
    ∀ r ∈ persistent, c.getReg r = a.getReg r :=
  fun r hr => h r (ok r hr)

theorem persistent_step {l : List Reg} {a c d : MachineState}
    (ok : ∀ r ∈ persistent, r ∉ l) (h : RegsPreserved l c d)
    (prev : ∀ r ∈ persistent, c.getReg r = a.getReg r) :
    ∀ r ∈ persistent, d.getReg r = a.getReg r :=
  fun r hr => (h r (ok r hr)).trans (prev r hr)

structure Stored (s u : MachineState) (a : BitVec 256) : Prop where
  record : u.getReg .x8 = 0x4bbb50
  cursor : u.getReg .x16 = 0x4bbb50
  value : (u.getMem 0x4bbb50).toNat + 2^64 * (u.getMem 0x4bbb58).toNat =
    a.toNat % 2^120 + (a.extractLsb' 128 64).toNat % 131 * 2^120
  nonce : extractWord32 (u.getMem 0x4bbb60) 0 = 0
  label : (extractWord32 (u.getMem 0x4bbb68) 0).toNat = 0
  twin : extractWord32 (u.getMem 0x4bbb68) 1 = 0
  stack : u.getReg .x2 = s.getReg .x2
  link : u.getMem 0xb2000 = s.getMem 0xb2000
  node : u.getReg .x4 = addr 512
  mode : u.getReg .x7 = 0
  flag : u.getReg .x26 = 0
  parent : TopSeek.word u (addr 512) 20 = addr 256
  step : TopSeek.word u (addr 256) 24 = 0
  sibling : TopSeek.word u (addr 513) 0 = 0x4bbcb8
  siblingEnd : TopSeek.word u (addr 513) 4 = 0x4bbcb8
  start : TopSeek.word u (addr 512) 0 = 0x4bbb50
  snapshot : Snapshot u

def result (endPC : Word) (s u : MachineState) (a : BitVec 256) (cost : ExecCost) : Prop :=
  u.pc = endPC ∧ Stored s u a ∧ cost.steps ≤ 61149 ∧ cost.cycles ≤ 61296 ∧
    cost.blocks = 1 ∧ cost.calls = 1

def AboveRecord (s u : MachineState) : Prop :=
  ∀ q : Word, 0x4bbb70 ≤ q.toNat → u.getMem q = s.getMem q

def BelowHeap (s u : MachineState) : Prop :=
  ∀ q : Word, q.toNat < 0x2000 ∨ (0x2060 ≤ q.toNat ∧ q.toNat < 0x92040) →
    u.getMem q = s.getMem q

private theorem all_saved (port : TopCall.Ports b s t) (e : First p t v) {a : BitVec 256}
    (h : TopHash.Saved v u a 0 0 1) :
    Stored s u a ∧ AboveRecord s u ∧ BelowHeap s u ∧
      u.getMem 0x2008 = s.getMem 0xb2008 ∧ u.getMem 0xb2008 = s.getMem 0xb2008 := by
  have pos : ((lists 512).truncate 32).zeroExtend 64 = 0x4bbb50 := by decide +kernel
  obtain ⟨w, out, slot, entry⟩ := h
  have dst : TopHash.slot w = 0x4bbb50 := slot.trans ((fields e).2.2.trans pos)
  have zero := e.heap.readback 512 (by decide) (by decide)
  have start : TopHash.start w = 0x4bbb50 := by
    rw [TopHash.start, out.regs _ (by decide), e.frame, out.mem _ (.inr (by decide))]
    exact (TopSeek.word_eq_getWord32 (p := addr 512) (by decide) v 0).trans
      ((congrArg (BitVec.zeroExtend 64) zero.start).trans pos)
  have val := entry.value; have nonce := entry.left; have lab := entry.label; have twin := entry.twin
  rw [dst] at val nonce lab twin; rw [Nat.mod_one] at lab
  have preserve (p : Word) (lo : 0x92040 ≤ p.toNat) (hi : p.toNat < 0x9ee00) :
      u.getMem p = v.getMem p :=
    (entry.mem p (.inl (by rw [dst]; exact lt_trans hi (by decide)))).trans
      (out.mem p (.inr (le_trans (by decide) lo)))
  have rd (i off : Nat) (al : (addr i).toNat % 8 = 0)
      (lo : 0x92040 ≤ (addr i + alignToDword (BitVec.ofNat 64 off)).toNat)
      (hi : (addr i + alignToDword (BitVec.ofNat 64 off)).toNat < 0x9ee00) :
      TopSeek.word u (addr i) off =
        (v.getWord32 (addr i + BitVec.ofNat 64 off)).zeroExtend 64 := by
    rw [← TopSeek.word_eq_getWord32 al, TopSeek.word, TopSeek.word, preserve _ lo hi]
  have next := e.heap.readback 513 (by decide) (by decide)
  have nextPos : ((lists 513).truncate 32).zeroExtend 64 = 0x4bbcb8 := by decide +kernel
  have retained := persistent_step (by decide) entry.kept (persistent_kept (by decide) out.regs)
  have input := (ready port e).toPorts
  have snapshot : Snapshot u :=
    ⟨(retained _ (by decide)).trans ((e.kept _ (by decide)).trans port.control),
     (retained _ (by decide)).trans e.start,
     (entry.kept _ (by decide)).trans ((out.regs _ (by decide)).trans e.last),
     ⟨(retained _ (by decide)).trans input.mode, (retained _ (by decide)).trans input.src,
      (retained _ (by decide)).trans input.bytes, (retained _ (by decide)).trans input.dst,
      (retained _ (by decide)).trans input.radix⟩, t,v,e.heap,preserve⟩
  refine ⟨⟨entry.out.trans dst, entry.scan.trans start, val, nonce, lab, twin,
    (entry.kept _ (by decide)).trans ((out.regs _ (by decide)).trans
      ((e.kept _ (by decide)).trans (port.regs _ (by decide)))),
    (entry.mem _ (.inl (by rw [dst]; decide))).trans
      ((out.mem _ (.inr (by decide))).trans ((e.heap.outside _ (.inr (by decide))).trans
        (port.frame _ (by decide) (by decide)))),
    (entry.kept _ (by decide)).trans ((out.regs _ (by decide)).trans e.frame),
    (entry.kept _ (by decide)).trans ((out.regs _ (by decide)).trans e.batch),
    (entry.kept _ (by decide)).trans ((out.regs _ (by decide)).trans e.saved),
    (rd 512 20 (by decide) (by decide) (by decide)).trans (congrArg (BitVec.zeroExtend 64) zero.parent),
    (rd 256 24 (by decide) (by decide) (by decide)).trans
      (congrArg (BitVec.zeroExtend 64) (e.heap.readback 256 (by decide) (by decide)).step),
    (rd 513 0 (by decide) (by decide) (by decide)).trans
      ((congrArg (BitVec.zeroExtend 64) next.start).trans nextPos),
    (rd 513 4 (by decide) (by decide) (by decide)).trans
      ((congrArg (BitVec.zeroExtend 64) next.finish).trans nextPos),
    (rd 512 0 (by decide) (by decide) (by decide)).trans
      ((congrArg (BitVec.zeroExtend 64) zero.start).trans pos), snapshot⟩, ?_, ?_, ?_, ?_⟩
  · intro q hi
    refine (entry.mem q (.inr (by rw [dst]; exact hi))).trans ((out.mem q (.inr (by omega))).trans
      ((e.heap.outside q (.inr (le_trans (by decide) hi))).trans (port.frame q ?_ ?_))) <;>
      (rintro rfl; exact absurd hi (by decide))
  · intro q hq
    have lo : q.toNat < 0x92040 := by omega
    refine (entry.mem q (.inl (by rw [dst]; exact lt_trans lo (by decide)))).trans
      ((out.mem q (by omega)).trans ((e.heap.outside q (.inl lo)).trans (port.frame q ?_ ?_)))
    all_goals rintro rfl; exact absurd hq (by decide)
  · exact (entry.mem _ (.inl (by rw [dst]; decide))).trans
      (out.tree.trans ((e.heap.outside _ (.inl (by decide))).trans port.packet))
  · exact (entry.mem _ (.inl (by rw [dst]; decide))).trans
      ((out.mem _ (.inr (by decide))).trans ((e.heap.outside _ (.inr (by decide))).trans
        (port.frame _ (by decide) (by decide))))

private abbrev FirstInit (im : Image) (b p : Word) :=
  ∀ {t : MachineState}, t.pc = b + 0x34 →
    ∃ v k z, Steps im t k z v ∧ k ≤ z ∧ z ≤ 61078 ∧ First p t v

private abbrev SimFirst (im : Image) (s : MachineState) (P : MachineState → BitVec 256 → Prop) :=
  ∃ i j, i ≤ 61149 ∧ j ≤ 61296 ∧
    SimRun im s (hQuery (TopHash.packet (words s))) i
      (fun u a cost => P u a ∧ cost = ⟨i,j,1,1⟩)

theorem exact_run_index (c : TopCall.Code im b) (pc : s.pc = b + 0x10)
    (tip : CodeAt im p TopHash.code) (init : FirstInit im b p) :
    SimFirst im s (fun u a => u.pc = p+308 ∧ Stored s u a ∧ AboveRecord s u ∧ BelowHeap s u ∧
      u.getMem 0x2008 = s.getMem 0xb2008 ∧ u.getMem 0xb2008 = s.getMem 0xb2008) := by
  obtain ⟨t, setup, port⟩ := c.ports pc
  obtain ⟨v, k, z, run, kz, bound, e⟩ := init port.pc
  obtain ⟨space, md, nonce, _⟩ := data e
  have h := (ready port e).saved tip e.here space (m := 1) (by unfold Fits; decide) md
  rw [request port e, nonce] at h
  refine ⟨9+k+62,9+z+209,by omega,by omega,
    (SimRun.steps_then (setup.trans run) h).conseq le_rfl ?_⟩
  rintro u a _ ⟨_, ⟨here, saved, rfl⟩, _, rfl⟩ _
  exact ⟨⟨here,all_saved port e saved⟩,rfl⟩

theorem exact_run_ranges (c : TopCall.Code im b) (pc : s.pc = b + 0x10)
    (tip : CodeAt im p TopHash.code) (init : FirstInit im b p) :
    SimFirst im s (fun u a => u.pc = p+308 ∧ Stored s u a ∧ AboveRecord s u ∧ BelowHeap s u) := by
  obtain ⟨i,j,hi,hj,r⟩ := exact_run_index c pc tip init
  exact ⟨i,j,hi,hj,r.conseq le_rfl fun _ _ _ ⟨⟨h1,h2,h3,h4,_⟩,eq⟩ _ => ⟨⟨h1,h2,h3,h4⟩,eq⟩⟩

theorem exact_run_frame (c : TopCall.Code im b) (pc : s.pc = b + 0x10)
    (tip : CodeAt im p TopHash.code) (init : FirstInit im b p) :
    SimFirst im s (fun u a => u.pc = p+308 ∧ Stored s u a ∧ AboveRecord s u) := by
  obtain ⟨i,j,hi,hj,r⟩ := exact_run_ranges c pc tip init
  exact ⟨i,j,hi,hj,r.conseq le_rfl fun _ _ _ ⟨⟨h1,h2,h3,_⟩,eq⟩ _ => ⟨⟨h1,h2,h3⟩,eq⟩⟩

theorem exact_run (c : TopCall.Code im b) (pc : s.pc = b + 0x10)
    (tip : CodeAt im p TopHash.code) (init : FirstInit im b p) :
    SimFirst im s (fun u a => u.pc = p+308 ∧ Stored s u a) := by
  obtain ⟨i,j,hi,hj,r⟩ := exact_run_frame c pc tip init
  exact ⟨i,j,hi,hj,r.conseq le_rfl fun _ _ _ ⟨⟨h1,h2,_⟩,eq⟩ _ => ⟨⟨h1,h2⟩,eq⟩⟩

private theorem run (c : TopCall.Code im b) (pc : s.pc = b + 0x10)
    (tip : CodeAt im p TopHash.code) (init : FirstInit im b p) :
    SimRun im s (hQuery (TopHash.packet (words s))) 61149 (result (p+308) s) := by
  obtain ⟨i,j,hi,hj,r⟩ := exact_run c pc tip init
  apply r.conseq hi
  intro u a cost hp _
  obtain ⟨⟨here, saved⟩, cost_eq⟩ := hp
  change u.pc = p+308 ∧ Stored s u a ∧ cost.steps ≤ 61149 ∧
    cost.cycles ≤ 61296 ∧ cost.blocks = 1 ∧ cost.calls = 1
  rw [cost_eq]
  exact ⟨here, saved, hi, hj, rfl, rfl⟩

theorem keygen (pc : s.pc = 0x1158) :
    SimRun Keygen.Image2752.image s (hQuery (TopHash.packet (words s))) 61149
      (result 0x15b4 s) :=
  run TopCall.keygen pc TopHash.keygen Frames.keygen_firstTip

theorem signer (pc : s.pc = 0x5818) :
    SimRun Signer.image s (hQuery (TopHash.packet (words s))) 61149
      (result 0x5c74 s) :=
  run TopCall.signer pc TopHash.signerLegacy Frames.signer_firstTip

#print axioms exact_run_index
#print axioms keygen
#print axioms signer
end Alias29.U2752.HT3.FirstEntry
