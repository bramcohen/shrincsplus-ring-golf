import Uniform2754IncompleteD1FeeWord
import Uniform2754IncompletePrefixRateProfile
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1

open _root_.Uniform2754.SideEval.Wide (digit)
open Layout

def countSize (v : RateCounts) := v.eight + v.four + v.two + v.one

def profileWord (w : ℕ) (v : RateCounts) :=
  feeWord w 8 ^ v.eight * feeWord w 4 ^ v.four * feeWord w 2 ^ v.two * feeWord w 1 ^ v.one

theorem profileEncoded (w : ℕ) (v : RateCounts) (room : 9^countSize v < 2^w) :
    Encodes w (countSize v) (profileWord w v) v.vector := by
  have lim (n : ℕ) (h : n ≤ countSize v) : 9^n < 2^w :=
    (Nat.pow_le_pow_right (by decide : 0 < 9) h).trans_lt room
  have h₀ := feeStart (w:=w) (by simpa using lim 0 (Nat.zero_le _))
  have h₈ := h₀.repeatFee (r:=8) le_rfl v.eight (lim _ (by unfold countSize; omega))
  have h₄ := h₈.repeatFee (r:=4) (by decide) v.four (lim _ (by unfold countSize; omega))
  have h₂ := h₄.repeatFee (r:=2) (by decide) v.two (lim _ (by unfold countSize; omega))
  have h₁ := h₂.repeatFee (r:=1) (by decide) v.one (lim _ (by unfold countSize; omega))
  simpa only [countSize,profileWord,RateCounts.vector,zero_add,one_mul,Nat.cast_ofNat,Nat.cast_one] using h₁

theorem tierSize {q : ℕ} (r : Fin q → ℚ) (s : Finset (Fin q))
    (h : ∀ a, r a = 1 ∨ r a = 2 ∨ r a = 4 ∨ r a = 8) :
    countSize (Layout.counts s r) = s.card := by
  induction s using Finset.induction_on with
  | empty => simp [countSize,Layout.counts]
  | @insert a s ha ih =>
    have fresh (v : ℚ) : a ∉ s.filter (fun i => r i = v) :=
      fun hv => ha (mem_filter.mp hv).1
    rw [card_insert_of_notMem ha,←ih]
    rcases h a with e|e|e|e <;>
      norm_num [countSize,Layout.counts,filter_insert,e,fresh] <;> omega

theorem profileDigit {q : ℕ} (hq : q ≤ 28) {j : Fin 44} {k : Fin 3} {x : Ticket}
    (z : Stopped.Term k q j.val x) (d : ℕ) :
    (profileOf (j:=j) z).vector d = (d.factorial : ℚ) *
      digit 89 d (profileWord 89 (profileOf (j:=j) z)) := by
  apply (profileEncoded _ _ _).value
  rw [profileOf,tierSize _ _ (rateTier z),card_univ,Fintype.card_fin]
  exact (Nat.pow_le_pow_right (by decide : 0 < 9) hq).trans_lt (by decide)

#print axioms profileDigit
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
