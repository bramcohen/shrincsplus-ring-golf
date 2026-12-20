import Uniform2754IncompleteTerminalLive
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
namespace Terminal
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {k : Fin 3} {B : ℕ} {r : Ticket} {b : Bucket n} {s : Finset (Fin n)}
open _root_.Uniform2754.IncompleteWord (liveLen)
variable {x : Ticket} {bs : List Bool} {w j d : ℕ}

def tails (pre : List Bool) (n : ℕ) := (words n).image (pre ++ ·)

theorem tailsSum (pre : List Bool) (n : ℕ) :
    (∑ a ∈ tails pre n, (1:ℚ)/2^a.length) ≤ (2:ℚ)⁻¹^pre.length := by
  have inj : Function.Injective (fun a : List Bool => pre ++ a) :=
    fun _ _ h => List.append_cancel_left h
  rw [tails,sum_image inj.injOn]
  calc
    _ = (2:ℚ)⁻¹^pre.length * ∑ a ∈ words n, (1:ℚ)/2^a.length := by
      rw [mul_sum]
      apply sum_congr rfl
      intro a _
      rw [List.length_append,pow_add,inv_pow]
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (wordsSum n)

theorem liveTail (lo : B ≤ w) (hi : w+4 ≤ 44) (eq : bs = readBits r B (46-B))
    (lj : j ≤ d) (hd : d ≤ 4)
    (h : ∀ i, j ≤ i → i < 4 →
      slot (Event.path k x) (Event.path k r) w i = (Run.initial d).atSlot i) :
    readBits x (w+j) (46-(w+j)) = livePrefix B bs w j d ++
      readBits x (w+j+liveLen j d) (46-(w+j+liveLen j d)) := by
  have le : j+liveLen j d ≤ 4 := by unfold liveLen;split <;> omega
  rw [←forcedPrefix lo hi eq h,←splitRead,show liveLen j d+(46-(w+j+liveLen j d))=46-(w+j) by omega]

theorem survivorTail (lo : B ≤ w) (hi : w+4 ≤ 44) (eq : bs = readBits r B (46-B))
    (lj : j ≤ 4)
    (h : ∀ i, j ≤ i → i < 4 →
      slot (Event.path k x) (Event.path k r) w i = (Run.initial 4).atSlot i) :
    readBits x (w+j) (46-(w+j)) = livePrefix B bs w j 4 ++
      readBits x (w+4) (46-(w+4)) := by
  rw [liveTail lo hi eq lj le_rfl h,show w+j+liveLen j 4 = w+4 by
    simp only [liveLen,lt_self_iff_false,if_false]; omega]

#print axioms tailsSum
#print axioms survivorTail
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
