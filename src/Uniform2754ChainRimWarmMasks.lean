import Uniform2754ChainRimWarmTotal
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

def band (n : ℕ) := if n ≤ 5 then n else if n = 10 then 6 else 7
def special (v : Mask) (n : ℕ) :=
  ((List.range 3).filter fun i => (band n).testBit i).length + if (3 : Fin 4) ∈ v then 1 else 0

def lastKey (x : ℕ × Mask) :=
  let n := x.1
  let v := x.2
  if isolated v then
    if n ≤ 5 ∨ n = 10 ∨ n = 11 then (1,special v n) else (n+2,special v n)
  else (0,v.card)

def ceilingOn {α : Type} [Fintype α] {β : Type} (eligible : α → Prop) (key : α → β)
    (a : α) (f : α → ℕ) :=
  letI : DecidablePred (fun x => eligible x ∧ key x = key a) := fun _ => Classical.propDecidable _
  ((univ : Finset α).filter fun x => eligible x ∧ key x = key a).sup f

theorem ceilingOn_le {α β : Type} [Fintype α] {eligible : α → Prop} {a : α}
    (h : eligible a) (key : α → β) (f : α → ℕ) :
    f a ≤ ceilingOn eligible key a f :=
  by
    letI : DecidablePred (fun x => eligible x ∧ key x = key a) := fun _ => Classical.propDecidable _
    unfold ceilingOn
    apply Finset.le_sup (b:=a)
    exact mem_filter.mpr ⟨mem_univ _,h,rfl⟩

def frontRow (q : ℕ) (d : Fin 4) (count : ℕ) (m : Mask) (big : Bool) (l j : ℕ) :=
  let f := fun x : Fin 4 × Mask => initialRows q x.1 count x.2 big l 0 j
  if 13 ≤ q ∧ big then
    ceilingOn (fun x => x.2 ∈ Bands.first x.1) (fun x => x.2.card) (d,m) f
  else f (d,m)

def allowed (q : ℕ) (x : ℕ × Mask) :=
  x.1 ≤ min 11 q ∧ (¬isolated x.2 → x.1 = 0)

def backRow (q n : ℕ) (v : Mask) (big : Bool) (s e j : ℕ) :=
  let f := fun x : Fin 12 × Mask => finalRows q x.1.val x.2 big e s j
  if 13 ≤ q ∧ (big ∨ 4 ≤ s) then
    ceilingOn (fun x : Fin 12 × Mask => allowed q (x.1.val,x.2))
      (fun x => lastKey (x.1.val,x.2)) (⟨n%12,by omega⟩,v) f
  else finalRows q n v big e s j

def sharedRaw : Raw where
  F := fun q d count m big l j => (frontRow q d count m big l j : ℚ) / factor l 0
  G := fun q n v big s e j => (backRow q n v big s e j : ℚ) / factor e s

theorem sharedReady : sharedRaw.expand.Ready := by
  apply Receipts.verified
  constructor
  · intro q lo hi d count hq m hm big l hl j hj
    refine le_trans (b:=actualRaw.F q d count m big l j) ?_ ?_
    · apply (le_div_iff₀ (factorOk l 0)).mpr
      simpa only [pow_zero,mul_one] using initialOk q d count m big l hl 0 j
    apply div_le_div_of_nonneg_right _ (factorOk l 0).le
    apply Nat.cast_le.mpr
    unfold frontRow
    dsimp only
    split
    · exact ceilingOn_le (eligible:=fun x : Fin 4 × Mask => x.2 ∈ Bands.first x.1)
        (a:=(d,m)) hm (fun x => x.2.card) (fun x => initialRows q x.1 count x.2 big l 0 j)
    exact le_rfl
  intro q lo hi v n hn z big s hs e he j hj
  refine le_trans (b:=actualRaw.G q n v big s e j) ?_ ?_
  · apply (le_div_iff₀ (factorOk e s)).mpr
    simpa only [pow_zero,mul_one] using finalOk q n v big e he s j
  apply div_le_div_of_nonneg_right _ (factorOk e s).le
  apply Nat.cast_le.mpr
  unfold backRow
  dsimp only
  split
  · have nn : n%12=n := Nat.mod_eq_of_lt (by omega)
    rw [show (⟨n%12, by omega⟩ : Fin 12) = ⟨n,by omega⟩ from Fin.ext nn]
    exact ceilingOn_le (eligible:=fun x : Fin 12 × Mask => allowed q (x.1.val,x.2))
      (a:=(⟨n,by omega⟩,v)) ⟨hn,z⟩ (fun x => lastKey (x.1.val,x.2)) (fun x => finalRows q x.1.val x.2 big e s j)
  exact le_rfl

#print axioms sharedReady
