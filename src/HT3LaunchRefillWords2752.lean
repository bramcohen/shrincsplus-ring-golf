import HT3LaunchRefillTable2752

/-! Identify the frame 256 packet from the second left tip reply, the
live right slot and the original tree word. Either tip scan leaves the two
payload limbs intact. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek
open LeafMark (Mode)
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s z y t : MachineState}
  {k : Nat}

def refillWords (s t : MachineState) (a : BitVec 256) : Nat → Word
  | 0 => 0x3200
  | 1 => s.getMem 0x2008
  | 2 => a.extractLsb' 0 64
  | 3 => TopHash.high a
  | 4 => t.getMem 0x4bbcb8
  | 5 => t.getMem 0x4bbcc0
  | _ => 0

theorem Compared256.payload (b : Compared256 m h s z y t k) :
    let a := h (TopHash.packet (reloadWords s))
    t.getMem 0x4bbb70 = a.extractLsb' 0 64 ∧ t.getMem 0x4bbb78 = TopHash.high a := by
  obtain ⟨u,v,_,_,words,_,_,_,out⟩ := b.source.trace
  obtain ⟨_,scan,_,rest⟩ := out.twins.scan
  have keep (p : Word) (hp : p = 0x4bbb70 ∨ p = 0x4bbb78) : t.getMem p = v.getMem p := by
    rw [b.result.keep _ (by rcases hp with rfl|rfl <;> decide),
      rest _ (by rw [out.offer.frame]; rcases hp with rfl|rfl <;> decide)]
    rcases scan with ⟨_,_,same⟩ | ⟨i,hi,_,_,_,stored⟩
    · exact same p
    have eq : i = 0 := by omega
    rw [stored,out.offer.slot,eq,TopTwins.slot_zero,out.offer.cursor,
      if_neg (by rcases hp with rfl|rfl <;> decide),if_neg (by rcases hp with rfl|rfl <;> decide)]
  have lo := out.offer.record.lo
  have hi := out.offer.record.hi
  rw [tipAnswer,words] at lo hi
  exact ⟨(keep _ (.inl rfl)).trans lo,(keep _ (.inr rfl)).trans hi⟩

theorem Compared256.words (b : Compared256 m h s z y t k) (a : Pair256 m t) :
    TopHash.pairWords t = refillWords s t (h (TopHash.packet (reloadWords s))) := by
  obtain ⟨lo,hi⟩ := b.payload
  funext i
  match i with
  | 0 => exact a.header
  | 1 => exact b.live.tree
  | 2 => rw [TopHash.pairWords,a.left]; exact lo
  | 3 => rw [TopHash.pairWords,a.left]; exact hi
  | 4 => rw [TopHash.pairWords,a.right]; rfl
  | 5 => rw [TopHash.pairWords,a.right]; rfl
  | _+6 => rfl

#print axioms Compared256.payload
#print axioms Compared256.words
end Alias29.U2752.HT3.Launch.Group
