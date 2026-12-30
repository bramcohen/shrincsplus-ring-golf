import HT3LoopBatchLinks2752
import SignTopTokens
import SignSaveTopStep

/-! See SignLogHT3BatchOccupied2752.md. The memory argument extends
HT3LoopRecordLinks2752 to both payload words. -/
namespace Alias29.U2752.SignerLog.HT3Walk
open Alias29.U2752.HT3
open Alias29.U2752.HT3.Loop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items read Valid w small)
open TopCombine (loc)
open TopHash (start slot)
open Uniform2752.JoinLabel
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 1650000

variable {im : Image} {b : Word} {s t u v : MachineState} {g : HT3.Loop.Layout}
variable {p m n i j k : Nat} {xs ys : Items} {c : ExecCost} {a : BitVec 256}

private theorem retainPayload (h : Matched.Table s n m) (out : Matched.Inserted b s t a n m)
    (lt : k < n) (d : Word) (width : d.toNat ≤ 16) :
    t.getMem (Matched.old s k+d) = s.getMem (Matched.old s k+d) := by
  obtain ⟨v,f,done⟩ := out.scan
  obtain ⟨r,data,pos,e⟩ := f.saved
  obtain ⟨y,result,_,mem⟩ := done.scan
  have count := h.count
  have hi := h.space.dest.hi
  have lo := h.space.nodeFrame.lo
  have before := h.before
  have small : MEMORY_BYTES < 2^64 := by decide
  have atOld := h.old lt
  have top : (24 : Word).toNat = 24 := rfl
  have addr : (Matched.old s k+d).toNat = (start s).toNat+32*k+d.toNat := by
    rw [BitVec.toNat_add_of_lt (by omega),atOld]
  rw [mem _ (by rw [f.frame]; exact ne_of_apply_ne BitVec.toNat (by omega))]
  have orig : v.getMem (Matched.old s k+d) = s.getMem (Matched.old s k+d) := by
    rw [e.mem _ (by rw [pos]; omega),data.mem _ (.inr (by omega))]
  rcases result with ⟨_,_,same⟩ | ⟨l,live,_,_,_,mark⟩
  · rw [same,orig]
  have old := f.layout.slot_bound live
  rw [f.cursor] at old
  have newNe : Matched.old s k+d ≠ slot s + 24 := by
    intro eq
    rw [eq,BitVec.toNat_add_of_lt (by omega)] at addr
    omega
  have oldNe : Matched.old s k+d ≠ TopTwins.slot v l + 24 := by
    intro eq
    rw [eq,BitVec.toNat_add_of_lt (by omega)] at addr
    omega
  rw [mark,f.record,if_neg newNe,if_neg oldNe,orig]

private theorem appendPayload (h : Matched.Table s n m) (out : Matched.Appended b s t a n m)
    (apart : (slot s).toNat+32 ≤ (TopCombine.used s).toNat) (lt : k < n) (d : Word) (width : d.toNat ≤ 16) :
    t.getMem (Matched.old s k+d) = s.getMem (Matched.old s k+d) := by
  obtain ⟨u,ins,_,saved⟩ := out.prior
  have count := h.count
  have hi := h.space.dest.hi
  have before := h.before
  have small : MEMORY_BYTES < 2^64 := by decide
  have atOld := h.old lt
  let q := Matched.old s k+d
  have addr : q.toNat = (start s).toNat+32*k+d.toNat := by
    unfold q
    rw [BitVec.toNat_add_of_lt (by omega),atOld]
  have field : q ≠ alignToDword (u.getReg .x4+52) := by
    intro eq
    rw [eq,alignToDword_toNat,ins.regs .x4 (by decide),
      BitVec.toNat_add_of_lt (by change (s.getReg .x4).toNat + 52 < 2^64; omega),
      show (52 : Word).toNat = 52 from rfl] at addr
    omega
  have arr : q ≠ alignToDword (TopCombine.used u) := by
    intro eq
    rw [eq,alignToDword_toNat,(ins.cursors h).1] at addr
    omega
  have same : t.getMem q = (TopCombine.inserted u (slot s)).getMem q := congrFun saved.mem q
  rw [TopCombine.inserted,WordMem.setWord32_eq,MachineState.getMem_setMem_ne field,
    WordMem.setWord32_eq,MachineState.getMem_setMem_ne arr] at same
  exact same.trans (retainPayload h ins lt d width)


def bounded (s : MachineState) (x : Word) : Prop :=
  (Signer.TopTokens.child (s.getMem x) (s.getMem (x+8))).toNat < 131 * 2^120

private theorem replyBound (a : BitVec 256) :
    (Signer.TopTokens.child (a.extractLsb' 0 64) (TopHash.high a)).toNat < 131 * 2^120 := by
  have bound : (TopHash.mid a).toNat < 2^56 := by
    rw [TopHash.mid, bv_shl_shr_toNat _ 8 (by decide)]
    exact Nat.mod_lt _ (by decide)
  have dig : (TopHash.digit a).toNat = (a.extractLsb' 128 64).toNat % 131 := rfl
  have small : (TopHash.digit a).toNat <<< 56 < 2^64 := by
    rw [dig,Nat.shiftLeft_eq]
    omega
  rw [Signer.TopTokens.child,BitVec.toNat_setWidth_of_le (by decide),BitVec.toNat_append,
    ← Nat.shiftLeft_add_eq_or_of_lt (a.extractLsb' 0 64).isLt,Nat.shiftLeft_eq,
    TopHash.high,BitVec.or_comm,BitVec.toNat_or,BitVec.toNat_shiftLeft,
    Nat.mod_eq_of_lt small,nat_lor_eq_add_of_shift bound,dig]
  omega

theorem appendedWords (live : Live g p m n s xs i j) (h : Bounds g p m)
    (out : Matched.Appended b s t a n m) :
    (∀ k < n, ∀ d : Word, d.toNat ≤ 16 →
      t.getMem (w (g.a+32*k)+d) = s.getMem (w (g.a+32*k)+d)) ∧
    bounded t (w (g.a+32*n)) := by
  obtain ⟨table,pos,sep⟩ := live.table h
  have hi := g.array.2
  have apart : (slot s).toNat+32 ≤ (TopCombine.used s).toNat := by
    have := live.cur.valid.2
    rw [pos,live.cur.ready.position,small (by omega),small (by omega)]
    unfold TopBatch.Next.Layout.pos
    omega
  have record := (out.fields table apart).1

  refine ⟨?_,?_⟩
  · intro k lt d width
    have first : start s = w g.a := by
      have := g.frame.2.2
      have := g.children.2
      have := g.slots.2
      rw [startRead s _ h.aligned.1 (by omega) live.cur.ready.ctl.frame,
        live.cur.ready.data.start]
    have addr : w (g.a+32*k) = Matched.old s k := by
      rw [Matched.old,first,bv_ofNat_add]
    rw [addr]
    exact appendPayload table out apart lt d width
  · rw [bounded,← pos,record.lo,record.hi]
    exact replyBound _

#print axioms appendedWords
end Alias29.U2752.SignerLog.HT3Walk
