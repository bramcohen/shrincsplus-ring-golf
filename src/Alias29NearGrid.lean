import Alias29TailBill
import Alias29RareBound
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Paths _root_.Alias29
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
def rowN (s q : ℕ) (z : Count) := if s=4 then 1 else min 6 (q-z.k-z.x)+1
def colN (s q : ℕ) (z : Count) (c : ℕ) :=
  if s≥2 then 1 else min (6-c) (min (q-z.k-z.x-z.y-z.z+z.z) (q-z.k-z.x-c))+1
def nearFee (u q b r : ℕ) (z : Count) (a c : ℕ) :=
  if 7 ≤ a+c then 0 else normalizedEntry u b q z (action q b z) (price u q (b+1)) r a c
def debtAt (u q b : ℕ) (z : Count) (a c : ℕ) : Integer.Triple :=
  let p := Integer.coef (rawPoly u b q z) a c
  if p=0 ∨ Integer.blocked (starts u b) a c then ⟨0,0,0⟩ else
    groupAt u q b (starts u b) a c p (den u b) z
theorem rowCap (s q : ℕ) (z : Count) : rowN s q z≤7 := by unfold rowN;split <;> omega
theorem colCap (s q : ℕ) (z : Count) (c : ℕ) : colN s q z c≤7 := by unfold colN;split <;> omega
variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Stage} {b u : ℕ} (o : Overlay b g)
local notation "Q" => Fintype.card H
theorem nearSupport (hu : Width u) (hb : b<11) (hq : Q ≤ 28) (r a c : ℕ)
    (ha : a<29) (hc : c<29) (hn : nearFee u Q b r o.count a c ≠ 0) :
    c < rowN (starts u b) Q o.count ∧ a < colN (starts u b) Q o.count c := by
  unfold nearFee at hn
  split at hn
  · contradiction
  by_cases hp : Integer.coef (rawPoly u b Q o.count) a c = 0
  · simp [normalizedEntry,hp] at hn
  have h := supportCoef o hu hb hq a c ha hc hp
  unfold normalizedEntry at hn
  dsimp only at hn
  split at hn
  · unfold rowN colN;split_ifs <;> omega
  contradiction
theorem nearCell (hu : Width u) (hb : b<11) (hq : Q≤28) (hs : VerifiedSize u Q)
    (e : eligible b o.count) (r a c : ℕ) (hr : r≤65) (ha : a<colN (starts u b) Q o.count c)
    (hc : c<rowN (starts u b) Q o.count) :
    Integer.Tallied (debtAt u Q b o.count a c) (2^464) ∧
      nearFee u Q b r o.count a c ≤ Integer.cost (debtAt u Q b o.count a c) r := by
  have hc' := hc.trans_le (rowCap ..)
  have ha' := ha.trans_le (colCap ..)
  have lim : a+c≤6 := by unfold colN at ha;split at ha <;> omega
  simp only [nearFee,if_neg (show ¬7≤a+c by omega),debtAt]
  split
  next h =>
    refine ⟨Integer.fixedTally (Nat.zero_le _),?_⟩
    rw [Integer.fixedCost]
    rcases h with h|h
    · simp [normalizedEntry,h,dyad]
    rw [entryZero _ _ _ _ _ _ _ _ _ (by simp [h])]
    simp [dyad]
  next h =>
    obtain ⟨hp,hx⟩ := not_or.mp h
    have hx' := Bool.eq_false_iff.mpr hx
    have ht := (supportCoef o hu hb hq a c (by omega) (by omega) hp).1
    rw [entryFact _ _ _ _ _ _ _ _ _ (by omega) hx']
    exact groupBill hs hq hb (soundOverlay o) e (legalStarts hu b) hx' ht hr lim
      (rateInfo hu hb).1 (smallCoef o hu hb hq a c lim)
#print axioms nearSupport
#print axioms nearCell
end
end Short2755.Primary.RootGame.Alias29.Reentry
