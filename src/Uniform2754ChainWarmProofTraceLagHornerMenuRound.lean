import Uniform2754ChainWarmProofTraceLagHornerMenuStack
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open Wide.History2754.Draws Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


open Polynomial





namespace MenuDP
namespace BatchMenu
namespace Scalar
namespace Direct
namespace General


open _root_.Uniform2754.Small.Packed (limb)

/-- Each slot holds a 29-bit mantissa followed by an 11-bit binary exponent. -/
def readUpper (packed i : ℕ) :=
  let x := (packed >>> (40*i)) % (1 <<< 40)
  (x % (1 <<< 29)) <<< (x >>> 29)

def chunk (q P i : ℕ) := (P >>> ((64*q+32)*i)) % (1 <<< (64*q+32))

def compare (q n s actual claim : ℕ) :=
  (List.range (n+1)).all fun j =>
    decide (chunk q actual (s*(q+1)+j) ≤ readUpper claim (s*(n+1)+j))

def within (q n maxS : ℕ) (quoted : ℕ → ℕ → ℕ) (claim : ℕ) :=
  decide (quoted 1 n < BatchMenu.radix q) &&
  (List.range (maxS+1)).all (fun s =>
    compare q n s (quoted (BatchMenu.radix q) n) claim)

theorem upperSlot {q n s j maxS : ℕ} {W : Stream} {T : Tickets} (h : Rep q T W)
    (quoted : ℕ → ℕ → ℕ) (claim : ℕ)
    (link : ∀ B,W n B = quoted B n) (pass : within q n maxS quoted claim = true)
    (hn : n ≤ q) (hs : s ≤ n) (hm : s ≤ maxS) (hj : j ≤ n) :
    T n s j ≤ readUpper claim (s*(n+1)+j) := by
  simp only [within,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range,compare] at pass
  have e := pass.2 s (by omega) j (by omega)
  rw [←BatchMenu.read h (BatchMenu.radix q) _ _ _ hn (hs.trans hn) (hj.trans hn)
    (by rw [link];exact pass.1),link]
  rw [chunk,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,one_mul,pow_mul] at e
  exact e

#print axioms upperSlot

def earlyCheck (q : ℕ) (d : Fin 4) (k : ℕ) (v : Mask) (big : Bool) (P : ℕ → ℕ) :=
  (List.range (q+1-k)).all fun n => within q n 0
    (fun B => combinedPrice q B q d k big (earlyStart q B q d v big)) (P n)

def rearCheck (q l : ℕ) (v : Mask) (big : Bool) (P : ℕ → ℕ) :=
  (List.range (q+1)).all fun n => within q n n
    (fun B => rearValue q B q l v big) (P n)

theorem earlyOk {q k : ℕ} {d : Fin 4} {v : Mask} {big : Bool} {P : ℕ → ℕ}
    (hq : q ≤ 28) (ok : earlyCheck q d k v big P = true)
    (n j : ℕ) (hn : k+n ≤ q) (hj : j ≤ n) :
    initialRows q d k v big n 0 j ≤ readUpper (P n) j := by
  have hp := List.all_eq_true.mp ok n (List.mem_range.mpr (by omega))
  have h := upperSlot (frontOk q q d k v big)
    (fun B => combinedPrice q B q d k big (earlyStart q B q d v big)) (P n)
    (fun B => fullFront _ _ _ _ _ _ _ n (by omega)) hp (by omega) (Nat.zero_le _) le_rfl hj
  simpa using h

theorem rearOk {q l : ℕ} {v : Mask} {big : Bool} {P : ℕ → ℕ}
    (hq : q ≤ 28) (ok : rearCheck q l v big P = true)
    (n s j : ℕ) (hn : n ≤ q) (hs : s ≤ n) (hj : j ≤ n) :
    finalRows q l v big n s j ≤ readUpper (P n) (s*(n+1)+j) := by
  have hp := List.all_eq_true.mp ok n (List.mem_range.mpr (by omega))
  exact upperSlot (backOk q q l v big) (fun B => rearValue q B q l v big) (P n)
    (fun B => fullBack _ _ _ _ _ _ n (by omega)) hp hn hs hs hj

#print axioms earlyOk
#print axioms rearOk
