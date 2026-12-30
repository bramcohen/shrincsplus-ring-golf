import SignLogCapSeekCache2752
import SignLogCapSeekSuspendMove2752

/-! The twin flags move across a slot-and-frame keep that also keeps x26 (twins_move of
docs/reduction/SignLogSeekInvariant2752.md). Every slot the flags read is below the
node's count, so below its capacity by `Suspended`. -/
namespace Alias29.U2752.LogHeads.Bucket.Site.S11
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.OwnerOffer (Tree)
set_option autoImplicit false

variable {s t : M} {l : Tree} {n : Counts}

theorem valueAt_keep (k : SlotKeep s t) {i a : ℕ} (hi : i < 2^(height l+1)) (ha : a < cap l i) :
    valueAt t (slot l i a) = valueAt s (slot l i a) := by
  have e0 : t.getMem (slot l i a) = s.getMem (slot l i a) := by
    have := mem_slot k.slots l hi ha (c := 0) (by decide) (by decide)
    simpa only [show BitVec.ofNat 64 0 = (0 : Word) from rfl,add_zero] using this
  have e8 : t.getMem (slot l i a + 8) = s.getMem (slot l i a + 8) :=
    mem_slot k.slots l hi ha (c := 8) (by decide) (by decide)
  unfold valueAt
  rw [e0,e8]

theorem duplicateAt_keep (k : SlotKeep s t) {i j : ℕ} (hi : i < 2^(height l+1))
    (hc : n i ≤ cap l i) (hj : j < n i) :
    duplicateAt l t n i j ↔ duplicateAt l s n i j := by
  unfold duplicateAt
  constructor
  · rintro ⟨a,ha,ne,e⟩
    refine ⟨a,ha,ne,?_⟩
    rwa [valueAt_keep k hi (by omega),valueAt_keep k hi (by omega)] at e
  · rintro ⟨a,ha,ne,e⟩
    refine ⟨a,ha,ne,?_⟩
    rwa [valueAt_keep k hi (by omega),valueAt_keep k hi (by omega)]

theorem decideTwin_keep (k : SlotKeep s t) {i j : ℕ} (hi : i < 2^(height l+1))
    (hc : n i ≤ cap l i) (hj : j < n i) :
    decideTwin l t n i j = decideTwin l s n i j := by
  unfold decideTwin
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,List.mem_range]
  constructor
  · rintro ⟨a,ha,e⟩
    refine ⟨a,ha,?_⟩
    rwa [valueAt_keep k hi (by omega),valueAt_keep k hi (by omega)] at e
  · rintro ⟨a,ha,e⟩
    refine ⟨a,ha,?_⟩
    rwa [valueAt_keep k hi (by omega),valueAt_keep k hi (by omega)]

theorem Twins.move (k : SlotKeep s t) (x26 : t.getReg .x26 = s.getReg .x26)
    (hs : Suspended l n s) (tw : Twins l n s) : Twins l n t := by
  obtain ⟨flags,bit,iff⟩ := tw
  refine ⟨fun i hn j hj => ?_,by rw [x26]; exact bit,?_⟩
  · have hc := (hs i hn).1
    have f := flags i hn j hj
    by_cases h4 : i < 4
    · rw [if_pos h4] at f ⊢
      rwa [duplicateAt_keep k hn.2 hc hj]
    · rw [if_neg h4] at f ⊢
      have e : rd t (slot l i j + 28) = rd s (slot l i j + 28) :=
        rd_slot k.slots l hn.2 (j := j) (by omega) (by decide)
      rw [e,f,decideTwin_keep k hn.2 hc hj]
  · rw [x26,iff]
    constructor
    · rintro ⟨i,hn,four,j,hj,d⟩
      exact ⟨i,hn,four,j,hj,(duplicateAt_keep k hn.2 (hs i hn).1 hj).mpr d⟩
    · rintro ⟨i,hn,four,j,hj,d⟩
      exact ⟨i,hn,four,j,hj,(duplicateAt_keep k hn.2 (hs i hn).1 hj).mp d⟩

#print axioms valueAt_keep
#print axioms duplicateAt_keep
#print axioms decideTwin_keep
#print axioms Twins.move
end Alias29.U2752.LogHeads.Bucket.Site.S11
