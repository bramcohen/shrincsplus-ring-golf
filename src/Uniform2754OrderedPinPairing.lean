import Uniform2754OrderedPinEvent
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrderedViews.Pins
open Contacts Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000

open Partial Batch PhysicalRanks
open _root_.Alias29.Digest (Ticket)
variable {n : ℕ}

open Paths

def replace (u : Core 0) (d : Bits 8) := Window.patch 0 36 u d

theorem bits_replace (u : Core 0) (d : Bits 8) : bitsOf (replace u d) = d :=
  Window.patchBits 0 (by decide : 36+8 ≤ 44) u d

theorem restore_bits (u : Core 0) (d : Bits 8) :
    replace (replace u d) (bitsOf u) = u := by
  refine Prod.ext rfl ?_
  funext i
  by_cases h : 36 ≤ i.val ∧ i.val < 36+8
  · simp only [replace,Window.patch,dif_pos h,bitsOf,read,Nat.add_sub_of_le h.1,
      routeOf,dif_pos i.isLt]
  simp only [replace,Window.patch,dif_neg h]

abbrev Extras (n : ℕ) := (Fin n → Copy) × (Fin n → Bits 8)
abbrev Raw (n : ℕ) := Ticket × (Fin n → Site) × Bucket n × Extras n
abbrev Noise (n : ℕ) := Event.Other 0 × (Fin n → Event.Other 0) × (Fin n → Core 0)
abbrev Drawn (n : ℕ) :=
  Core 0 × (Fin n → Sample) × Paired.Ranks (Fin n) × (Fin n → Column) × Column × Noise n

def pack (r : Raw n) : Drawn n :=
  let y := draw 0 r.1
  let b := drawAll 0 (Fin n) r.2.2.1
  (y.1,fun j => ((r.2.1 j,bitsOf (b.1 j)),r.2.2.2.1 j),(b.2.1,y.2.1),
    b.2.2.2,y.2.2.1,y.2.2.2,b.2.2.1,fun j => replace (b.1 j) (r.2.2.2.2 j))

def unpack (s : Drawn n) : Raw n :=
  let t := s.2.2
  let noise := t.2.2.2
  ((draw 0).symm (s.1,t.1.2,t.2.2.1,noise.1),fun j => (s.2.1 j).1.1,
    (drawAll 0 (Fin n)).symm ((fun j => replace (noise.2.2 j) (s.2.1 j).1.2),
      t.1.1,noise.2.1,t.2.1),fun j => (s.2.1 j).2,fun j => bitsOf (noise.2.2 j))

def pairing (n : ℕ) : Raw n ≃ Drawn n where
  toFun := pack
  invFun := unpack
  left_inv r := by simp [unpack,pack,restore_bits,bits_replace]
  right_inv s := by simp [pack,unpack,restore_bits,bits_replace]

#print axioms pairing
