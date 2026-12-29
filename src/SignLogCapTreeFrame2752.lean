import SignLogCapTree2752

/-! See docs/reduction/SignLogCapTreeFrame2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan
open Lower (children)
open PathWire (words)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def Allocated (P : Word → Prop) (s : MachineState) : Nat → Word → Prop
  | 0,x => P x
  | j+1,x => P x ∧ Allocated P s j (children s x).1 ∧ Allocated P s j (children s x).2

structure TreeFrame (P : Word → Prop) (s t : MachineState) : Prop where
  outside : ∀ q : Word, q.toNat < 0x18f8 ∨
    (0x80000 ≤ q.toNat ∧ q.toNat < 0x100000) ∨ 0x800000 ≤ q.toNat →
    t.getMem q = s.getMem q
  first : ∀ x, P x → t.getMem x = s.getMem x
  second : ∀ x, P x → t.getMem (x+8) = s.getMem (x+8)
  pair : ∀ x, P x → t.getMem (x+16) = s.getMem (x+16)

variable {P : Word → Prop} {s t : MachineState} {j : Nat} {x : Word}

theorem TreeFrame.move (same : TreeFrame P s t) (tree : EntryTree s j x)
    (area : Allocated P s j x) : EntryTree t j x ∧ Allocated P t j x := by
  have keep {q : Word} (hq : P q) (small : payloadBound s q) : payloadBound t q := by
    unfold payloadBound words
    rw [same.first q hq,same.second q hq]
    exact small
  induction tree with
  | @leaf q valid small menu data =>
    have clean : OpeningMemory (s.setReg .x17 q) (t.setReg .x17 q) := by
      intro w hw
      rcases hw with low|mid|high|eq
      · exact same.outside w (.inl low)
      · exact same.outside w (.inr (.inl mid))
      · exact same.outside w (.inr (.inr high))
      · rw [eq]
        exact same.pair q area
    obtain ⟨links,openings⟩ := clean.opening rfl valid menu data
    exact ⟨.leaf valid (keep (q := q) area small) links openings,area⟩
  | @join q i valid small _ _ left right =>
    rw [Allocated] at area
    obtain ⟨l,al⟩ := left area.2.1
    obtain ⟨r,ar⟩ := right area.2.2
    have eq : children t q = children s q := by
      simp only [children,same.pair q area.1]
    rw [Allocated,eq]
    refine ⟨.join valid (keep area.1 small) ?_ ?_,area.1,al,ar⟩
    · rw [eq]; exact l
    · rw [eq]; exact r

end Alias29.U2752.LogHeads.Bucket.Site
