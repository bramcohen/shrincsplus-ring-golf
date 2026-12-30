import SignLogA5LinkCell2752

/-! See SignLogA5LinkCell2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

open Stores.Owner.LogRows (committed Tagged)
open Alias29.U2752.LogHeads.Append (pointer)
variable {h : Height} {s t u v : MachineState} {A c : ℕ → ℕ} {j b n : ℕ}
  {q : Word} {a : BitVec 32} {L : Finset (Slot h)}

def LinkedAt (s u : MachineState) (q : Word) (a : BitVec 32) :=
  ∀ z : Word, 0x104000 ≤ z.toNat → u.getMem z = (s.setWord32 q a).getMem z

theorem committedLink (save : AtSave h t j n) (hi : j < 128)
    (mem : t.mem = (s.setWord32 q a).mem) : LinkedAt s (committed h t) q a := by
  intro z hz
  have loc := Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.frame_nat hi
  have off : (4 : Word).toNat = 4 := rfl
  have addr : (alignToDword (t.getReg .x4+4)).toNat < 0x103000 := by
    rw [save.node,alignToDword_toNat,BitVec.toNat_add_of_lt (by omega)]
    omega
  change (t.setWord32 (t.getReg .x4+4) ((t.getReg .x8+32).truncate 32)).getMem z = _
  rw [setWord32_eq,MachineState.getMem_setMem_ne (by rintro rfl; omega)]
  exact congrFun mem z

theorem LinkedAt.full (l : LinkedAt s u q a) (min : 0x104000 ≤ b) (max : b+32 ≤ 0x800000)
    (gap : ClearOf q b) (i : ℕ) (off : i = 0 ∨ i = 8) :
    u.getMem (w (b+i)) = s.getMem (w (b+i)) := by
  have pos : (w (b+i)).toNat = b+i := small (by omega)
  rw [l _ (by omega),setWord32_eq]
  apply MachineState.getMem_setMem_ne
  intro eq
  rw [eq,alignToDword_toNat] at pos
  unfold ClearOf at gap
  omega

theorem LinkedAt.half (l : LinkedAt s u q a) (min : 0x104000 ≤ b) (max : b+32 ≤ 0x800000)
    (i : ℕ) (hi : i < 32) :
    u.getWord32 (w (b+i)) = (s.setWord32 q a).getWord32 (w (b+i)) := by
  rw [getWord32_eq,getWord32_eq,l _ (by rw [alignToDword_toNat,small (by omega)]; omega)]

theorem LinkedAt.before (l : LinkedAt s u q a) (min : 0x104000 ≤ b) (max : b+32 ≤ 0x800000)
    (al : b%8 = 0) (aq : q.toNat%4 = 0) (gap : ClearOf q b) (i : ℕ)
    (hi : i < 28) (ai : i%4 = 0) :
    u.getWord32 (w (b+i)) = s.getWord32 (w (b+i)) := by
  rw [l.half min max i (by omega)]
  apply getWord32_setWord32_ne _ _ _ _ aq
  · rw [small (by omega)]
    omega
  · intro eq
    have pos : (w (b+i)).toNat = b+i := small (by omega)
    rw [← eq] at pos
    unfold ClearOf at gap
    omega

theorem LinkedAt.cell (l : LinkedAt s u q a) (r : LinkedAt t v q a)
    (min : 0x104000 ≤ b) (max : b+32 ≤ 0x800000) (al : b%8 = 0) (aq : q.toNat%4 = 0)
    (gap : ClearOf q b) (old : Cell A c L s t j b) : Cell A c L u v j b := by
  refine ⟨(r.full min max gap 0 (.inl rfl)).trans (old.low.trans (l.full min max gap 0 (.inl rfl)).symm),
    (r.full min max gap 8 (.inr rfl)).trans (old.high.trans (l.full min max gap 8 (.inr rfl)).symm),
    ?_,?_,?_⟩
  · unfold read
    rw [l.before min max al aq gap 24 (by decide) (by decide),
        r.before min max al aq gap 24 (by decide) (by decide)]
    exact old.label
  · unfold read
    rw [l.half min max 28 (by decide),r.half min max 28 (by decide)]
    by_cases eq : q = w (b+28)
    · rw [eq,getWord32_setWord32_same,getWord32_setWord32_same]
    · have align : (w (b+28)).toNat % 4 = 0 := by rw [small (by omega)]; omega
      rw [getWord32_setWord32_ne _ _ _ _ aq align eq,getWord32_setWord32_ne _ _ _ _ aq align eq]
      exact old.flag
  · intro e he
    obtain ⟨x,target,one,two⟩ := old.links e he
    refine ⟨x,target,?_,?_⟩
    · rw [Nat.add_assoc,l.before min max al aq gap _ (by omega) (by omega)]
      rw [Nat.add_assoc] at one
      exact one
    · rw [Nat.add_assoc,r.before min max al aq gap _ (by omega) (by omega)]
      rw [Nat.add_assoc] at two
      exact two

theorem LinkedAt.payload (l : LinkedAt s u q a)
    (min : 0x104000 ≤ b) (max : b+32 ≤ 0x800000) (gap : ClearOf q b) :
    Fit s (w b) → Fit u (w b) := by
  have add : w b+8 = w (b+8) := by change w b+w 8 = _; unfold w; rw [BitVec.ofNat_add]
  unfold Fit
  rw [add,l.full min max gap 8 (.inr rfl)]
  have low : u.getMem (w b) = s.getMem (w b) := l.full min max gap 0 (.inl rfl)
  rw [low]
  exact id

theorem LinkedAt.tagged (l : LinkedAt s u q a) (min : 0x104000 ≤ b) (max : b+32 ≤ 0x800000)
    (al : b%8 = 0) (aq : q.toNat%4 = 0) (gap : ClearOf q b) :
    Tagged s (w b) → Tagged u (w b) := by
  have add : w b+24 = w (b+24) := by change w b+w 24 = _; unfold w; rw [BitVec.ofNat_add]
  have low : u.getMem (w b) = s.getMem (w b) := l.full min max gap 0 (.inl rfl)
  unfold Tagged pointer
  rw [add,low,l.before min max al aq gap 24 (by decide) (by decide)]
  exact id

#print axioms committedLink
#print axioms LinkedAt.full
#print axioms LinkedAt.half
#print axioms LinkedAt.before
#print axioms LinkedAt.cell
#print axioms LinkedAt.payload
#print axioms LinkedAt.tagged
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
