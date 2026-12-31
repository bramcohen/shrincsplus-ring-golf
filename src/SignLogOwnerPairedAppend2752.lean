import SignLogHeadSites2752
import SignLogOwnerLive2752

/-! Compare both bounded append walks using occupied label words.
See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.LogHeads.Append (Chain Accept Different Outcome)
open PathWire (Occupied CommonRecords)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {s t u v : MachineState} {p q : Word} {xs : List Word} {d : Height} {c : ℕ → ℕ}

structure Candidates (s t : MachineState) (xs : List Word) : Prop where
  link : t.getReg .x1 = s.getReg .x1
  address : t.getReg .x8 = s.getReg .x8
  low : t.getReg .x13 = s.getReg .x13
  high : t.getReg .x15 = s.getReg .x15
  labels : ∀ x ∈ xs, PathWire.words t x = PathWire.words s x

theorem candidates (live : CommonRecords d c s t) (used : ∀ x ∈ xs, Occupied d c s x)
    (link : t.getReg .x1 = s.getReg .x1) (addr : t.getReg .x8 = s.getReg .x8)
    (low : t.getReg .x13 = s.getReg .x13) (high : t.getReg .x15 = s.getReg .x15) :
    Candidates s t xs :=
  ⟨link,addr,low,high,fun x hx => live.label x (used x hx)⟩

theorem Candidates.accept (a : Candidates s t xs) : Accept t xs 256 ↔ Accept s xs 256 := by
  have eq (x : Word) (hx : x ∈ xs) : Different t x ↔ Different s x := by
    have same := Prod.mk.inj (a.labels x hx)
    rw [Different,Different,same.1,same.2,a.low,a.high]
  exact ⟨fun h => ⟨h.1,fun x hx => (eq x hx).mp (h.2 x hx)⟩,
    fun h => ⟨h.1,fun x hx => (eq x hx).mpr (h.2 x hx)⟩⟩

structure Appended (s t u v : MachineState) (q : Word) (xs : List Word) : Prop where
  left : Outcome s u q xs 256
  right : Outcome t v q xs 256
  pc : v.pc = u.pc
  saved : Accept s xs 256 → ∃ w : BitVec 32,
    u.mem = (s.setWord32 q w).mem ∧ v.mem = (t.setWord32 q w).mem
  miss : ¬ Accept s xs 256 → u.mem = s.mem ∧ v.mem = t.mem

theorem Candidates.matched (a : Candidates s t xs) (lu : Outcome s u q xs 256)
    (rv : Outcome t v q xs 256) : Appended s t u v q xs := by
  have miss : ¬ Accept s xs 256 → ¬ Accept t xs 256 := fun bad ok => bad (a.accept.mp ok)
  refine ⟨lu,rv,?_,?_,?_⟩
  · by_cases ok : Accept s xs 256
    · rw [(rv.saved (a.accept.mpr ok)).1,(lu.saved ok).1,a.link]
    · rw [(rv.miss (miss ok)).1,(lu.miss ok).1,a.link]
  · intro ok
    refine ⟨_,(lu.saved ok).2,?_⟩
    rw [(rv.saved (a.accept.mpr ok)).2,a.address]
  · exact fun bad => ⟨(lu.miss bad).2,(rv.miss (miss bad)).2⟩

theorem paired_append (a : Candidates s t xs) (l : Chain s p xs q) (r : Chain t p xs q)
    (x : LogHeads.Append.Cursor s p 256) (y : LogHeads.Append.Cursor t p 256) :
    ∃ u v i j, Steps SignerLog.image s i i u ∧ Steps SignerLog.image t j j v ∧
      i ≤ 2560 ∧ j ≤ 2560 ∧ Appended s t u v q xs := by
  obtain ⟨u,i,left,hi,lu⟩ := LogHeads.Append.append LogHeads.appendSite l x
  obtain ⟨v,j,right,hj,rv⟩ := LogHeads.Append.append LogHeads.appendSite r y
  exact ⟨u,v,i,j,left,right,hi,hj,a.matched lu rv⟩

#print axioms Candidates.matched
#print axioms candidates
#print axioms Candidates.accept
#print axioms paired_append
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
