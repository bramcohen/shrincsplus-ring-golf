import SignOwnerRanges

/-! Sufficient bounds entirely before the offer, independent of its
answer. Only values actually used by the opening require bounds. -/
namespace Alias29.U2752.Signer.Scan.OwnerFinish
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open OwnerCodec (Head tip replacement)
open Lower (Pairs)
open Reveal.Opening (Row half quarter)
open Reveal (atN lowerValue)
open Stores.OwnerOffer.Callback (decoded)
open Uniform2752.CountScreen (newNX unrank_ok)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1100000

/-- One of the 54 alternatives for each of the 21 HT0 chains. -/
def bank (j : Fin 21) (d : Fin 54) := atN (0x800000 + 24 * (54*j.val+d.val))

/-- Fields retained by the opening, two menu records, the nonce and
all possible HT0 chain marks. The old digit values are unrestricted. -/
structure SourceBounds (k : Fin 4) (u : MachineState) : Prop where
  fixed : ∀ i, i < 144 → i ≠ 2 → i ≠ 3 → i ≠ 138 → (i < 48 ∨ 69 ≤ i) →
    (PackValue.triple u.mem i).toNat < capacity k i
  halfMark : (OwnerCodec.bytes (Reveal.Opening.record u
    (Row.half.sibling u (u.getReg .x17)))).toNat < 2^121 * 131
  quarterMark : (OwnerCodec.bytes (Reveal.Opening.record u
    (Row.quarter.sibling u (half u)))).toNat < 2^121 * 131
  nonce : (u.getWord32 (quarter u + 48)).toNat < 5
  mid : u.getMem 0x70cf8 = 0
  high : u.getMem 0x70d00 = 0
  choices : ∀ j d, (OwnerCodec.bytes (lowerValue u (bank j d))).toNat < 2^121 * 131

variable {s u : MachineState} {p : Pairs} {r : Nat} {k : Fin 4}

theorem winningMark_bank (a : BitVec 256) (j : Fin 21) :
    ∃ d : Fin 54, d.val + decoded a j = 53 ∧ winningMark a j = bank j d := by
  have sm : Stores.OwnerOffer.Callback.index a < newNX 0 := Nat.mod_lt _ (by decide)
  have ok := (unrank_ok (l:=0) (by decide) sm).1 j
  rw [Uniform2752.CountScreen.geometry.2.2 0 (by decide) j] at ok
  change decoded a j < 54 at ok
  refine ⟨⟨53 - decoded a j,by omega⟩,?_,rfl⟩
  dsimp only
  omega

private theorem mark_limit (k : Fin 4) (i : Nat) (low : 2 ≤ i) (hi : i ≤ 132) :
    capacity k i = 2^121 * 131 := by
  have h := mark_capacity k ⟨i-2,by omega⟩
  dsimp only at h
  rwa [show 2+(i-2) = i by omega] at h

theorem SourceBounds.ranges (h : SourceBounds k (tip r p s)) (a : BitVec 256) :
    Ranges (input r p s a) := by
  let z := tip r p s
  apply Ranges.of_layout k
  intro i hi
  change ((expected z a i).getD (PackValue.triple z.mem i)).toNat < capacity k i
  rw [expected]
  split
  · rename_i marks
    obtain ⟨d,_,eq⟩ := winningMark_bank a ⟨i-48,by omega⟩
    rw [eq,mark_limit k i (by omega) (by omega)]
    exact h.choices _ d
  · rename_i other
    rw [replacement]
    split
    · subst i
      rw [mark_limit k 2 (by decide) (by decide)]
      exact h.halfMark
    split
    · subst i
      rw [mark_limit k 3 (by decide) (by decide)]
      exact h.quarterMark
    split
    · subst i
      rw [nonce_capacity]
      change (z.getMem 0x70d00 ++ (z.getMem 0x70cf8 ++
        (z.getWord32 (quarter z + 48)).zeroExtend 64)).toNat < 5
      have mid : z.getMem 0x70cf8 = 0 := h.mid
      have high : z.getMem 0x70d00 = 0 := h.high
      rw [mid,high,BitVec.toNat_append,BitVec.toNat_append,
        BitVec.toNat_setWidth_of_le (by decide)]
      simpa using h.nonce
    exact h.fixed i hi (by assumption) (by assumption) (by assumption) (by omega)

theorem SourceBounds.winning (h : SourceBounds k (tip r p s)) (a : BitVec 256) :
    Winning (h.ranges a).head r p s a :=
  (h.ranges a).winning

end Alias29.U2752.Signer.Scan.OwnerFinish
