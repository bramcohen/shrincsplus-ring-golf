import HT3ResumeKeygen2752

/-! See docs/reduction/SignLogHT3Saved2752.md. Word reconstruction follows HT3BeforeTransfer2752. -/
namespace Alias29.U2752.HT3
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items read)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

def SavedWords (s t : MachineState) :=
  ∀ q ∈ ([16,24,0x58200] : List Word), t.getMem q = s.getMem q

namespace SavedWords
variable {s t u : MachineState} {im : Image} {g : Loop.Layout} {b : Word}
  {p m i : Nat} {ys : Items} {c : ExecCost} {a : BitVec 256}

theorem trans (left : SavedWords s u) (right : SavedWords u t) : SavedWords s t :=
  fun q h => (right q h).trans (left q h)

theorem of_mem (h : t.mem = s.mem) : SavedWords s t := fun q _ => congrFun h q

private theorem combine (x y : Word)
    (lo : (extractWord32 x 0).toNat = (extractWord32 y 0).toNat)
    (hi : (extractWord32 x 1).toNat = (extractWord32 y 1).toNat) : x = y := by
  apply BitVec.eq_of_toNat_eq
  simp only [extractWord32,BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow] at lo hi
  omega

theorem batch (out : Loop.Batch im b g p m s t ys c)
    (fr : 0x58208 ≤ g.f) (base : 0x58208 ≤ g.a) : SavedWords s t := by
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact combine _ _
      (out.unchanged 16 ⟨by decide,by decide⟩ (by decide) (by omega) (by omega) (by omega) (.inl (by omega)))
      (out.unchanged 20 ⟨by decide,by decide⟩ (by decide) (by omega) (by omega) (by omega) (.inl (by omega)))
  · exact combine _ _
      (out.unchanged 24 ⟨by decide,by decide⟩ (by decide) (by omega) (by omega) (by omega) (.inl (by omega)))
      (out.unchanged 28 ⟨by decide,by decide⟩ (by decide) (by omega) (by omega) (by omega) (.inl (by omega)))
  · exact combine _ _
      (out.unchanged 360960 ⟨by decide,by decide⟩ (by decide) (by omega) (by omega) (by omega) (.inl (by omega)))
      (out.unchanged 360964 ⟨by decide,by decide⟩ (by decide) (by omega) (by omega) (by omega) (.inl (by omega)))

theorem insert (v : Matched.Table s i m) (out : Matched.Inserted b s t a i m)
    (fr : 0x58208 ≤ (s.getReg .x4).toNat) (base : 0x58208 ≤ (TopHash.start s).toNat) :
    SavedWords s t := by
  intro q h
  have ok : ∀ w ∈ ([16,24,0x58200] : List Word), w.toNat < 0x58208 ∧
      (w.toNat < 0x2000 ∨ 0x2060 ≤ w.toNat) := by
    intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl <;> decide
  obtain ⟨lt,pkt⟩ := ok q h
  exact PendingRead.insertion_keeps v out q pkt (fun eq => (lt.trans_le fr).ne (congrArg BitVec.toNat eq)) (.inl (lt.trans_le base))

#print axioms batch
#print axioms insert
end SavedWords
end Alias29.U2752.HT3
