import SignLogCapLowerFrames2752

namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count addr)
open LowerFrames (base addr_nat count_le)
variable {l : Layer} {s t : MachineState} {i j n m : Nat} {x y : Word}

theorem offset_num (hi : i < count l) (small : x.toNat < 64) :
    (addr i + x).toNat = base i + x.toNat := by
  have h := hi.trans_le (count_le l)
  rw [BitVec.toNat_add,addr_nat h.le,Nat.mod_eq_of_lt (by unfold base; omega)]

theorem offset_eq (hi : i < count l) (hj : j < count l)
    (hx : x.toNat < 64) (hy : y.toNat < 64) (eq : addr i + x = addr j + y) :
    i = j ∧ x = y := by
  have h := congrArg BitVec.toNat eq
  rw [offset_num hi hx,offset_num hj hy,base,base] at h
  exact ⟨by omega,BitVec.eq_of_toNat_eq (by omega)⟩

def Later (s t : MachineState) (j : Nat) := ∀ x : Word, x = 8 ∨ x = 16 ∨ x = 40 →
  t.getMem (addr j+x) = s.getMem (addr j+x)

theorem FrameRead.update (f : FrameRead l j n s) (same : Later s t j)
    (first : TopSeek.word t (addr j) 0 = lists l j) (last : TopSeek.word t (addr j) 4 = record l j m) :
    FrameRead l j m t := by
  refine ⟨first,last,?_,?_,?_,?_,?_⟩
  · rw [← f.limit,TopSeek.word,TopSeek.word,same _ (by left; rfl)]
  · rw [← f.md,TopSeek.word,TopSeek.word,same _ (by left; rfl)]
  · rw [← f.left,TopSeek.word,TopSeek.word,same _ (by right; left; rfl)]
  · rw [← f.par,TopSeek.word,TopSeek.word,same _ (by right; left; rfl)]
  · intro tip
    have tr := f.triple tip
    rw [TopSeek.word,same _ (by right; right; rfl)]
    exact tr

theorem FrameRead.move (f : FrameRead l j n s) (same : Later s t j)
    (first : t.getMem (addr j) = s.getMem (addr j)) : FrameRead l j n t := by
  apply f.update same
  · rw [← f.base,TopSeek.word,TopSeek.word,show alignToDword (BitVec.ofNat 64 0) = 0#64 from rfl,
      BitVec.add_zero,first]
  · rw [← f.finish,TopSeek.word,TopSeek.word,show alignToDword (BitVec.ofNat 64 4) = 0#64 from rfl,
      BitVec.add_zero,first]
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count addr)
open LowerFrames (base count_le)
variable {l : Layer} {s t : MachineState} {a b : Account} {i j : Nat} {x : Word}

def FixedOffset (x : Word) := x = 0 ∨ x = 8 ∨ x = 16 ∨ x = 40

theorem FixedOffset.bound (h : FixedOffset x) : x.toNat < 64 := by
  rcases h with rfl|rfl|rfl|rfl <;> decide

theorem FixedOffset.safe (h : FixedOffset x) (hi : i < count l) :
    Untouched (addr i + x) := by
  have high := hi.trans_le (count_le l)
  have small := h.bound
  unfold Untouched OffArena
  rw [offset_num hi small,base]
  omega

theorem Frames.move (fs : Frames l a s) (same : b.len = a.len)
    (keep : ∀ j, 1 ≤ j → j < count l → ∀ x, FixedOffset x →
      t.getMem (addr j+x) = s.getMem (addr j+x)) : Frames l b t := by
  refine ⟨?_,by rw [same,fs.root]⟩
  intro j lo hi
  rw [same]
  have h := keep j lo hi 0#64 (.inl rfl)
  rw [BitVec.add_zero] at h
  exact (fs.read j lo hi).move (fun x hx => keep j lo hi x (.inr hx)) h

theorem Frames.cursor (fs : Frames l a s) (same : b.len = a.len)
    (hi : i < count l)
    (keep : ∀ z, z ≠ addr i + 24 → t.getMem z = s.getMem z) : Frames l b t := by
  apply fs.move same
  intro j _ hj x hx
  apply keep
  intro eq
  have bad := (offset_eq hj hi hx.bound (by decide : (24 : Word).toNat < 64) eq).2
  rw [bad] at hx
  exact absurd hx (by unfold FixedOffset; decide)

theorem Frames.changed (fs : Frames l a s) (same : b.len = a.len)
    (hi : i < count l) (ptr : s.getReg .x4 = addr i) (chg : TopSeek.Deep.Changed s t x) :
    Frames l b t := by
  apply fs.cursor same hi
  intro z ne
  exact chg.keep z (by rw [TopSeek.stateAddr,ptr]; exact ne)

theorem Frames.root_step (fs : Frames l a s) (e : ExceptRoot s t) : Frames l a t :=
  fs.cursor rfl (show 1 < count l by cases l <;> decide) e
end

end Alias29.U2752.LogHeap.Meter
