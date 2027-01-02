import SignUpperCounts
import SignLogCapGuard2752
import SignLogWrite2752
import SignLogCapPads2752
import SignSavedPath
import Uniform2752PhysJob

/-! See docs/reduction/SignLogCapState2752.md. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.Contest.SaltWire.Machine
open Alias29.U2752.Signer.Scan
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History)
open SignerLog.Scan (Both)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000
attribute [local irreducible] SaltWire.index SaltWire.hide

structure Carry (entry tree : MachineState) (h : Hash) (mark : Mark) (s : MachineState) : Prop where
  saved : Saved entry h s
  table : Alias29.Images.Hot.Table s
  tokens : ∀ x : Digest.Packet,
    (s.getMem (if x.1.2.2.2.val < 256 then 5000 else 4992)).toNat = (mark x).val
  path : SavedPath.Data tree s
  high : ∀ x : Word, 0xff6000 ≤ x.toNat → s.getMem x = entry.getMem x
  seed : ∀ x : Word, x = 16 ∨ x = 24 → s.getMem x = entry.getMem x
  counts : allCounts (Bitmap.mem s)
  stored : StoredRoot tree s mark
  pads : PadZero s

structure ScanAt (entry tree : MachineState) (h : Hash) (mark : Mark) (fs : History Place)
    (i j : ℕ) (s : MachineState) : Prop where
  live : Active i j
  order : j ≤ i
  pc : s.pc = 0x1238
  header : Header entry s 3
  lo : s.getReg .x8 = (h (SaltWire.seed entry)).extractLsb' 0 64
  hi : s.getReg .x9 = ((h (SaltWire.seed entry)).extractLsb' 64 64 <<< (36 : Nat)) >>> (36 : Nat)
  ix : s.getReg .x25 = BitVec.ofNat 64 i
  bound : s.getReg .x26 = limit j
  paid : (s.getMem 0x18d8).toNat = j
  length : fs.length = j
  both : Both fs s
  target : TargetReady s mark
  carry : Carry entry tree h mark s

def Ready (entry tree : MachineState) (h : Hash) (mark : Mark) : Index :=
  fun i j s => ∃ fs, ScanAt entry tree h mark fs i j s

def Pay (entry tree : MachineState) (h : Hash) (mark : Mark) : Index :=
  fun i j t => ∃ fs s p, ScanAt entry tree h mark fs i j s ∧
    Phys.selectPhys mark fs (h (SaltWire.index entry h i)) = some p ∧
    Paying s t i (h (SaltWire.index entry h i)) p

variable {entry tree s t : MachineState} {h : Hash} {mark : Mark} {i j : ℕ}

theorem Ready.active (r : Ready entry tree h mark i j s) : Active i j := by
  obtain ⟨_,d⟩ := r
  exact d.live

theorem Pay.active (r : Pay entry tree h mark i j t) : Active i j := by
  obtain ⟨_,_,_,d,_⟩ := r
  exact d.live

def SavedWord (x : Word) : Prop :=
  RetryWord x ∨ SavedPath.region x ∨ (x = 16 ∨ x = 24) ∨ PackWord x

def StableWord (x : Word) : Prop := SavedWord x ∨ CountCell x

theorem Carry.of_counts (d : Carry entry tree h mark s)
    (counts : allCounts (Bitmap.mem t))
    (keep : ∀ x, SavedWord x → t.getMem x = s.getMem x) :
    Carry entry tree h mark t := by
  refine ⟨d.saved.keep (fun x hx => keep x (.inl hx)),?_,?_,
    d.path.transfer (fun x hx => keep x (.inr (.inl hx))),
    fun x hx => (keep x (.inl (.inr hx))).trans (d.high x hx),
    fun x hx => (keep x (.inr (.inr (.inl hx)))).trans (d.seed x hx),counts,
    d.stored.transfer ?_,fun x hx =>
      (keep x (.inr (.inr (.inr (.inl hx))))).trans (d.pads x hx)⟩
  · intro i hi
    refine Eq.trans ?_ (d.table i hi)
    unfold MachineState.getWord32
    rw [keep _ (.inl (.inr ?_))]
    rw [alignToDword_toNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 16736256+4*i < 2^64)]
    omega
  · intro x
    rw [keep _ (.inl (.inl (by split <;> decide)))]
    exact d.tokens x
  · rintro x (token|root)
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at token
      rcases token with rfl|rfl <;> exact keep _ (.inl (.inl (by decide)))
    · exact keep x (.inr (.inr (.inr (.inr root))))

theorem Carry.transfer (d : Carry entry tree h mark s)
    (keep : ∀ x, StableWord x → t.getMem x = s.getMem x) :
    Carry entry tree h mark t :=
  d.of_counts (allCounts.preserve d.counts (fun x hx => keep x (.inr hx)))
    (fun x hx => keep x (.inl hx))

theorem StableWord.away {x : Word} (hx : StableWord x) :
    x.toNat < 4096 ∨ 4192 ≤ x.toNat := by
  rcases hx with hx|cell
  case inr => have := cell.bounds; omega
  rcases hx with (d|d)|d|(rfl|rfl)|pack
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at d
    rcases d with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · omega
  · unfold SavedPath.region at d
    omega
  · decide
  · decide
  · have := pack.bounds; omega

#print axioms Ready.active
#print axioms Pay.active
#print axioms Carry.of_counts
#print axioms Carry.transfer
#print axioms StableWord.away
end Alias29.U2752.LogCap
