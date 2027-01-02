import SignLogA5RingReaders2752

/-! Preserve numeric bounds through the two conditional writes.
See SignLogA5RingBounds2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.Twin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

def cell (k : ℕ) := w (8192+32*k)
def capAtCell (k : ℕ) : ℕ := if k = 0 then 135 else 131
def Bounded (k : ℕ) (s : MachineState) := fits s (cell k) (capAtCell k)
def Preserves (s t : MachineState) := ∀ k, k ≤ 46 → Bounded k s → Bounded k t

variable {s t u : MachineState} {j k n : ℕ} {p a : Word}

theorem cellSlot (j : ℕ) : cell (j+1) = slot j := by
  unfold cell slot
  rw [show 8192+32*(j+1) = 8224+32*j by omega]

theorem Preserves.trans (a : Preserves s t) (b : Preserves t u) : Preserves s u :=
  fun k hk old => b k hk (a k hk old)

theorem Preserves.frame (f : ∀ q : Word, 8192 ≤ q.toNat → q.toNat < 9700 →
    t.getMem q = s.getMem q) : Preserves s t := by
  intro k hk old
  have base : 8192 ≤ (cell k).toNat ∧ (cell k).toNat ≤ 9664 := by
    simp only [cell,w,BitVec.toNat_ofNat]
    omega
  unfold Bounded fits
  rw [f (cell k + 16) (by rw [BitVec.toNat_add,show (16 : Word).toNat = 16 by rfl]; omega)
      (by rw [BitVec.toNat_add,show (16 : Word).toNat = 16 by rfl]; omega),
    f (cell k + 8) (by rw [BitVec.toNat_add,show (8 : Word).toNat = 8 by rfl]; omega)
      (by rw [BitVec.toNat_add,show (8 : Word).toNat = 8 by rfl]; omega),
    f (cell k) base.1 (by omega)]
  exact old

private theorem paintedAt (s : MachineState) (p : Word) (x : Word)
    (ne : x ≠ p + 16) (ne' : x ≠ p + 8) (ne'' : x ≠ p + 0) :
    painted s p x = s.getMem x := by rw [painted,if_neg ne,if_neg ne',if_neg ne'']

theorem Marked.bounded (m : Marked s t p a) (dest : p = cell j) (hj : j ≤ 46)
    (valid : s.getReg .x28 = a → Small s (capAtCell j)) :
    Preserves s t ∧ (s.getReg .x28 = a → Bounded j t) := by
  subst p
  have save (hit : s.getReg .x28 = a) : Bounded j t := by
    have small := valid hit
    unfold Bounded fits
    rw [m.memory,m.memory,m.memory,if_pos hit,if_pos hit,if_pos hit]
    simpa [painted,Small] using small
  refine ⟨?_,save⟩
  intro k hk old
  by_cases yes : s.getReg .x28 = a
  · by_cases eq : k = j
    · subst k; exact save yes
    have off (x : Word) (hx : Lane (cell k) x) : t.getMem x = s.getMem x := by
      rw [m.memory,if_pos yes]
      apply paintedAt <;> rcases hx with rfl|rfl|rfl <;> intro e <;>
        have h := congrArg BitVec.toNat e <;>
        simp only [cell,w,BitVec.toNat_add,BitVec.toNat_ofNat,
          show (0 : Word).toNat = 0 by rfl,show (8 : Word).toNat = 8 by rfl,
          show (16 : Word).toNat = 16 by rfl] at h <;> omega
    unfold Bounded fits
    rw [off (cell k+16) (.inr (.inr rfl)),off (cell k+8) (.inr (.inl rfl)),
      off (cell k) (.inl (by simp))]
    exact old
  · unfold Bounded fits
    simp only [m.memory,if_neg yes]
    exact old

theorem Turn.bounded (turn : Turn s t) (b : SerialBound j n s) (hj : j ≤ 45)
    (path : s.getReg .x30 = slot j)
    (skip : j = 45 → n = 34 → s.getReg .x28 ≠ s.getReg .x29) :
    SerialBound j n t ∧ Preserves s t ∧
    (s.getReg .x28 = s.getReg .x29 → Bounded (j+1) t) ∧
    (s.getReg .x28 = s.getReg .x31 → Bounded 0 t) := by
  obtain ⟨u,v,x,y,z,mem⟩ := turn.changes
  obtain ⟨p,save⟩ := x.bounded (path.trans (cellSlot j).symm) (by omega)
    (fun hit => b.sibling (by
      by_cases e : j = 45
      · exact .inr (fun f => skip e f hit)
      · exact .inl e))
  have ub := b.move x.value
  obtain ⟨q,guard⟩ := y.bounded (j := 0) rfl (by decide) (fun _ => ub.guard)
  have last : Preserves v t := .frame (fun a _ _ => congrFun mem a)
  exact ⟨(ub.move y.value).move z,p.trans (q.trans last),
    fun hit => last _ (by omega) (q _ (by omega) (save hit)),
    fun hit => last _ (by decide) (guard (x.serial.trans (hit.trans (x.reg .x31 (by decide)).symm)))⟩

#print axioms cellSlot
#print axioms Preserves.trans
#print axioms Preserves.frame
#print axioms Marked.bounded
#print axioms Turn.bounded
end Alias29.U2752.Signer.Scan.RingRows.Twin
