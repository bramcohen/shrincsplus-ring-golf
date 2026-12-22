import Uniform2754ChainLateProofDpDirectPaid
import Uniform2754ChainPrefixProofIndexRun
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.PacketRows
open Contacts Paths _root_.Alias29.Radix
set_option maxRecDepth 12000
open Finset
noncomputable section
set_option maxHeartbeats 1500000

abbrev Bank := ℕ → ℕ → Bool → _root_.Uniform2754.DirectKernel.Packet
def matrix (A : Deck) (N k d : ℕ) (i : Bool) : _root_.Alias29.PairLite.Matrix :=
  fun h => _root_.Alias29.PairLite.flat (atCell A N k h (d-h) i)

structure Certified (B : Bank) (v s n N : ℕ) (A : Deck) : Prop where
  entry : ∀ k d i, k+d ≤ n → (B k d i).rates s (d+1) ((k+d+1)*6) (matrix A N k d i)
  room : ∀ k d i, k+d ≤ n →
    _root_.Alias29.PairLite.sumRows (d+1) ((k+d+1)*6) (matrix A N k d i) * ((k+d+1)*6 * 2^v) < 2^s

variable (B : Bank) (v s u b n k : ℕ) (i : Bool) (L : List Packed.Pair)
  (g : ℕ → _root_.Uniform2754.DirectKernel.Packet)

def charge (d : ℕ) : Cell :=
  let R := Packed.base L
  let Z := Packed.packed L n
  times (den u b ^ (n-d)) (times ((16*radix b)^(n-(k+d)))
    (_root_.Uniform2754.DirectKernel.paid v s n k d (B k d i) (g d) (fun e => (Z / R ^ slot n d e) % R)))

def segment (cut stop : ℕ) : Cell :=
  let lo := min (n+1) cut
  series (fun j => charge B v s u b n k i L g (lo+j)) (min (n+1) stop-lo)

variable {A : Deck} {N : ℕ} (bits : ℕ) (G : ℕ → Gain)
  (a : Certified B v s n N A)
  (h : ∀ d, k+d ≤ n → (g d).covers v ((k+d+1)*6) (_root_.Alias29.PairLite.flat (G d)))
include a h

theorem chargeOK (d : ℕ) :
    Sound (charge B v s u b n k i L g d)
      (batchRow n (den u b) (Packed.base L) (Packed.packed L n)
        (Packed.bump b n k fun e l => applyPacked A bits N k (e+l) i (G (e+l)) e) d) := by
  unfold charge batchRow
  apply timesOK
  have eq : ∀ e ∈ range (d+1),
      unpack (Packed.base L) (Packed.packed L n) (slot n d e) *
        Packed.bump b n k (fun e l => applyPacked A bits N k (e+l) i (G (e+l)) e) e (d-e) =
      (16*radix b)^(n-(k+d)) * (((Packed.packed L n / Packed.base L ^ slot n d e) % Packed.base L) *
        ∑ j ∈ range ((k+d+1)*6), matrix A N k d i e j * _root_.Alias29.PairLite.flat (G d) j) := by
    intro e he
    have le := Nat.le_of_lt_succ (mem_range.mp he)
    rw [unpackAt, Packed.bump, Nat.add_assoc k e, Nat.add_sub_of_le le, applyPacked,
      _root_.Alias29.PairLite.dotEq _ _ _ _ _ _ (by omega), mul_left_comm]
    rfl
  rw [sum_congr rfl eq, ← mul_sum]
  apply timesOK
  exact fun _ ok => _root_.Uniform2754.DirectKernel.paid_eq (a.entry k d i) (h d) (a.room k d i) ok

theorem segmentOK (cut stop : ℕ) (hc : cut ≤ stop) :
    Sound (segment B v s u b n k i L g cut stop)
      (compact u b n k L stop (fun e l => applyPacked A bits N k (e+l) i (G (e+l)) e) -
       compact u b n k L cut (fun e l => applyPacked A bits N k (e+l) i (G (e+l)) e)) := by
  have eq := sum_range_add (fun d => batchRow n (den u b) (Packed.base L)
      (Packed.packed L n) (Packed.bump b n k fun e l => applyPacked A bits N k (e+l) i (G (e+l)) e) d)
      (min (n+1) cut) (min (n+1) stop - min (n+1) cut)
  rw [Nat.add_sub_of_le (by omega)] at eq
  unfold compact
  rw [eq,Nat.add_sub_cancel_left]
  exact seriesOK _ fun j _ => chargeOK B v s u b n k i L g bits G a h _

#print axioms segmentOK
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.PacketRows
