import Uniform2754ChainWarmProofTraceLagHornerAnyLarge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)

set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Wide.History2754.Draws

namespace Forward.RoundedRates.Direct.Inverse.Frames
open Send.Sleep
open WarmCore.Intake (Occupancy)
open WarmCore.Intake.Light
open Send.Sleep
variable {i : Fin 28}


open Lag.Horner.Choice.Pool (payout)

namespace AnyLoad
namespace Large

namespace Generated
open PhysicalSum.ChainRim.PackedRow.MenuDP.BatchMenu
open PhysicalSum.ChainRim.PackedRow.MenuDP.BatchMenu.Scalar.Direct.General
open _root_.Uniform2754.Small.Packed (limb)
set_option maxHeartbeats 800000

/-- A common power-of-two radix permits sharing the same polynomial across
    all degrees. The fallback selects a strict radix from the coefficient
    sum, so no unproved carry bound is needed. -/
def unpack (q n s j : ℕ) (P : ℕ → ℕ → ℕ) :=
  if P 1 n < BatchMenu.radix q then
    BatchMenu.Scalar.Direct.General.chunk q (P (BatchMenu.radix q) n) (s*(q+1)+j)
  else
    let B := P 1 n + 1
    limb B (P B n) (s*(q+1)+j)

theorem unpackEq {q n s j : ℕ} {W : BatchMenu.Stream} {T : Tickets}
    (h : BatchMenu.Rep q T W) (P : ℕ → ℕ → ℕ)
    (link : ∀ B,W n B = P B n) (hn : n ≤ q) (hs : s ≤ q) (hj : j ≤ q) :
    unpack q n s j P = T n s j := by
  unfold unpack
  split
  · rename_i hB
    have e := BatchMenu.read h (BatchMenu.radix q) n s j hn hs hj (by rwa [link])
    rw [link] at e
    rw [BatchMenu.Scalar.Direct.General.chunk,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,one_mul,pow_mul]
    exact e
  have e := BatchMenu.read h (P 1 n+1) n s j hn hs hj (by rw [link];omega)
  rw [link] at e
  exact e

def left (q : ℕ) (d : Fin 4) (k : ℕ) (m : Mask) (big : Bool) (a h : ℕ) :=
  unpack q a 0 h (fun B => BatchMenu.Scalar.Direct.General.combinedPrice q B q d k big (earlyStart q B q d m big))

def right (q n : ℕ) (v : Mask) (big : Bool) (s e j : ℕ) :=
  unpack q e s j (fun B => rearValue q B q n v big)

theorem leftEq {q k a h : ℕ} (d : Fin 4) (m : Mask) (big : Bool) (hq : q ≤ 28)
    (ha : k+a ≤ q) (hh : h ≤ a) :
    left q d k m big a h = initialRows q d k m big a 0 h := by
  exact unpackEq (frontOk q q d k m big)
    (fun B => BatchMenu.Scalar.Direct.General.combinedPrice q B q d k big (earlyStart q B q d m big))
    (fun B => fullFront q B q d k m big a (by omega))
    (by omega) (Nat.zero_le _) (by omega)

theorem rightEq {q n s e j : ℕ} (v : Mask) (big : Bool) (hq : q ≤ 28)
    (he : e ≤ q) (hs : s ≤ e) (hj : j ≤ e) :
    right q n v big s e j = finalRows q n v big e s j := by
  exact unpackEq (backOk q q n v big)
    (fun B => rearValue q B q n v big) (fun B => fullBack q B q n v big e (by omega))
    he (by omega) (by omega)

def firstKey (q : ℕ) (big : Bool) (m : Mask) :=
  if 13 ≤ q ∧ big then m.card
  else if m.card = 3 then (if 0 ∈ m then 7 else 14)
  else (maskSlot m).val

def rearKey (q : ℕ) (big : Bool) (v : Mask) (n s : ℕ) : ℕ × ℕ :=
  if 13 ≤ q ∧ (big ∨ 4 ≤ s) then
    if (maskSlot v).val = 4 ∨ (maskSlot v).val = 8 then
      let h := n%12
      if h ≤ 5 ∨ h = 10 ∨ h = 11 then (1,PhysicalSum.ChainRim.PackedRow.MenuDP.special v h) else (h+2,PhysicalSum.ChainRim.PackedRow.MenuDP.special v h)
    else (0,v.card)
  else (n,(maskSlot v).val)

theorem isolatedKey (v : Mask) : PhysicalSum.ChainRim.PackedRow.isolated v ↔
    (maskSlot v).val = 4 ∨ (maskSlot v).val = 8 := by
  constructor
  · rintro ⟨i,h,rfl⟩
    have : i=2 ∨ i=3 := by omega
    rcases this with rfl|rfl <;> decide +kernel
  intro h
  have k : maskSlot v = 4 ∨ maskSlot v = 8 := by omega
  rw [←maskSlot_ok v]
  rcases k with h|h <;> rw [h] <;> unfold PhysicalSum.ChainRim.PackedRow.isolated <;> decide +kernel

def rates (q : ℕ) : Rates where
  q := q
  early := fun big f k a h =>
    (Finset.univ : Finset (Fin 16)).sup fun m =>
      if firstKey q big (masked m) = f then left q (EightMenu.owner8 m) k (masked m) big a h else 0
  late := fun big g s e j =>
    (Finset.univ : Finset (Fin 16 × Fin 12)).sup fun x =>
      if rearKey q big (masked x.1) x.2.val s = g ∧
         ((x.1.val = 4 ∨ x.1.val = 8) ∨ x.2.val = 0)
      then right q x.2.val (masked x.1) big s e j else 0

private theorem pick {A : Type} [Fintype A] {f : A → ℕ} {n : ℕ}
    (x : A) (h : n ≤ f x) : n ≤ Finset.univ.sup f :=
  Finset.le_sup_of_le (Finset.mem_univ x) h

theorem ratesOk {q : ℕ} (hq : q ≤ 28) : (rates q).valid := by
  constructor
  · intro d m hm big k a h hk hh
    have howner := (EightMenu.ordered (maskSlot m) d (by rwa [maskSlot_ok])).2
    refine le_trans (le_of_eq (leftEq d m big hq hk hh).symm) ?_
    dsimp only [rates]
    refine pick (maskSlot m) ?_
    simp only [maskSlot_ok,howner]
    rw [if_pos (by rfl)]
  intro n v hn big s e j he hs hj
  have lt : n < 12 := by
    have h : n ≤ min 11 q := hn.1
    omega
  have live : ((maskSlot v).val = 4 ∨ (maskSlot v).val = 8) ∨ n = 0 := by
    rw [← isolatedKey]
    by_cases h : PhysicalSum.ChainRim.PackedRow.isolated v
    · exact Or.inl h
    exact Or.inr (hn.2 h)
  refine le_trans (le_of_eq (rightEq (n:=n) v big hq he hs hj).symm) ?_
  dsimp only [rates]
  refine pick ((maskSlot v,⟨n,lt⟩) : Fin 16 × Fin 12) ?_
  simp only [maskSlot_ok]
  rw [if_pos (And.intro (by simp only [rearKey,Rates.lateSlot,rates,lastKey,isolatedKey]) live)]

#print axioms ratesOk
