import OwnerMatched2752
import SignLogTransport2752
import Uniform2752TracePrefix

/-! On the log image a matched root goes directly to offer. For a
nonroot, expose the single ordered request and the state at the first
twin test. Both paths use the same six checked matched-pair sites. -/
namespace Alias29.U2752.SignerLog.PairStore
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc)
open OwnerMatched (Site origin at_entry shift request Receipt)
open TopHash (PairReady PairBlock pairState)
open HT3.Matched (Table Fresh)
open SignLoop.Counter (TPrefix)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2200000

variable {b : Word} {i n m : Nat} {s t u : MachineState}

theorem block (h : Site b i) : CodeAt image (loc b i) (OwnerMatched.code i) := by
  cases h with
  | owner h => cases h <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  | lower h => cases h <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem branch (h : Site b i) (pc : s.pc = loc b i) :
    fetch image s = some (.base (.BEQ .x4 .x6 576)) :=
  (CodeAt.fetch_at (block h) 0 _ rfl s (by rw [pc]; exact (BitVec.add_zero _).symm)).trans rfl

theorem window (h : Site b i) : TopHash.PairBlock image (origin b i) := by
  have here : CodeAt image (origin b i+136) (OwnerMatched.code i) := by rw [at_entry]; exact block h
  constructor
  · intro s pc
    rw [at_entry] at pc
    exact ⟨576,branch h pc⟩
  · have a := CodeAt.sub here 1 12 (by rw [OwnerMatched.code_length]; decide)
    rw [BitVec.add_assoc] at a
    exact a
  · intro s pc
    exact (CodeAt.fetch_at here 13 0x73 rfl s (by rw [pc,BitVec.add_assoc]; rfl)).trans decode_ecall
  · have a := CodeAt.sub here 14 1 (by rw [OwnerMatched.code_length]; decide)
    rw [BitVec.add_assoc] at a
    exact a
  · have a := CodeAt.sub here 15 10 (by rw [OwnerMatched.code_length]; decide)
    rw [BitVec.add_assoc] at a
    exact a
  · have a := CodeAt.sub here 25 18 (by rw [OwnerMatched.code_length]; decide)
    rw [BitVec.add_assoc] at a
    exact a

theorem twins (h : Site b i) : TopTwins.ScanAt image (loc b (i+43)) := by
  have a := CodeAt.sub (block h) 43 11 (by rw [OwnerMatched.code_length]; decide)
  rw [shift] at a
  exact a

/-- A root dispatch jumps directly to offer, without a HASH or stores. -/
theorem root (h : Site b i) (pc : s.pc = loc b i) (eq : s.getReg .x4 = s.getReg .x6) :
    Steps image s 1 1 (s.setPC (loc b (i+144))) := by
  refine .step (branch h pc) ?_ (.refl _)
  rw [classify_sound (m := .branch .eq .x4 .x6 576) rfl, Micro.exec,CmpOp.eval,eq,
    if_pos (by simp),pc,← shift]
  rfl

private theorem same_end {k c d : Nat} (p : Steps Signer.image s k c t)
    (q : Steps Signer.image s k d u) : t = u := by
  induction p generalizing d u with
  | refl => cases q; rfl
  | @step s v t op k c f g _ ih =>
    cases q with
    | step fetch step tail =>
      rw [f] at fetch
      cases fetch
      rw [g] at step
      cases step
      exact ih tail

/-- The parser and store run to the installed endpoint on both images.
Use that equality to recover the packet, reply, links and fresh entry. -/
theorem reply (site : Site b i) (pc : s.pc = loc b i)
    (pair : PairReady s) (table : Table s n m) (a : BitVec 256) :
    ∃ t, Steps image (writeHash (pairState s (origin b i)) a) 29 47 t ∧
      t.pc = loc b (i+43) ∧ Fresh s t a n m ∧ Receipt s t a := by
  have entry := pc.trans at_entry.symm
  obtain ⟨parse,next,data⟩ := pair.reply_shared (window site) entry a
  obtain ⟨space,_,_⟩ := table.space.move data.toFrame
  have store := space.steps_shared (window site) next
  obtain ⟨t,old,here,vals⟩ := OwnerMatched.reply site pc pair table a
  have oldPath := (pair.reply_shared site.pair entry a).1.trans (space.steps_shared site.pair next)
  have eq := same_end old oldPath
  exact ⟨_,parse.trans store,eq ▸ here,eq ▸ vals⟩

structure Path (b : Word) (i : Nat) (h : Hash) (s t : MachineState) : Prop where
  prep : Steps image s 13 13 (pairState s (origin b i))
  op : Issued.QueryAt image (request s) (pairState s (origin b i))
  tail : Steps image (writeHash (pairState s (origin b i)) (h (request s))) 29 47 t

theorem Path.prefix {h : Hash} (run : Path b i h s t) :
    TPrefix image h (Eq t) s [request s] 1 60 :=
  .steps run.prep (.hash run.op (.steps run.tail (.next rfl)))

theorem run (site : Site b i) (pc : s.pc = loc b i)
    (pair : PairReady s) (table : Table s n m) (h : Hash) :
    ∃ t, Path b i h s t ∧ t.pc = loc b (i+43) ∧
      Fresh s t (h (request s)) n m ∧ Receipt s t (h (request s)) := by
  have call := pair.call_shared (window site) (pc.trans at_entry.symm)
  obtain ⟨t,post,out⟩ := reply site pc pair table (h (request s))
  exact ⟨t,⟨call.prep,⟨call.op,call.ports.mode,call.valid,call.input⟩,post⟩,out⟩

#print axioms root
#print axioms twins
#print axioms run
#print axioms Path.prefix
end Alias29.U2752.SignerLog.PairStore
