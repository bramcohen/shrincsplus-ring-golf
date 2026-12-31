import SignDirectList2752
import SignUpperDecision
import SignHT0Callback

/-! See docs/reduction/SignLogCapGate2752.md. -/
namespace Alias29.U2752.LogCap.Gate
open ShrincsGolf RiscvZkvm.Rv64
open Alias29.Shortage (Ans)
open Alias29.SearchCost (lost)
open Uniform2752 Uniform2752.CountScreen
open Uniform2752.GiveUp.DirectRows (strictHit matchOffer)
open Signer.Scan.Stores
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {i : ℕ} {ι : Type} {s : MachineState} {f : ι → Ans} {x : ι} {xs : List ι}

theorem tests (hi : i < 4) (c : Fin (newCT i)) (a : Ans) :
    let r := (Draw.read a).toNat
    let drawn := r < Draw.cutoff i ∧ r / newNX i % newCT i = c.val
    (matchOffer c a = true ↔ drawn) ∧
      (strictHit c a = true ↔ drawn ∧ (layer i).Screened (unrank (layer i) (r % newNX i))) := by
  dsimp only
  unfold matchOffer strictHit Draw.accept
  rw [Draw.decode_eq hi]
  split <;> simp [*,CarryPath.strict]

theorem play {G A : Ans → Bool} {d e : Prop} [Decidable d] [Decidable e]
    {r : BitVec 64} (small : r.toNat < 14)
    (gate : (A (f x) = true ↔ d) ∧ (G (f x) = true ↔ d ∧ e))
    (win : lost G A f (x::xs) (14-r.toNat) = false) :
    let status : BitVec 64 := if d then
      if e then 1 else if (r+1).toNat < 14 then 0 else 4
      else 0
    let next := if d ∧ ¬ e then r+1 else r
    status = 1 ∨ (status = 0 ∧ xs ≠ [] ∧ next.toNat < 14 ∧
      lost G A f xs (14-next.toNat) = false) := by
  have inc : (r+1).toNat = r.toNat+1 := by
    rw [BitVec.toNat_add,show (1 : BitVec 64).toNat = 1 from rfl,Nat.mod_eq_of_lt (by omega)]
  have budget : 14-r.toNat = 14-(r+1).toNat+1 := by omega
  rw [budget,lost] at win
  simp only [gate.1,gate.2] at win
  dsimp only
  by_cases yes : d
  · rw [if_pos yes]
    by_cases ok : e
    · exact .inl (if_pos ok)
    rw [if_neg ok,if_pos (And.intro yes ok)]
    rw [if_neg (fun a => ok a.2),if_pos yes] at win
    have room : (r+1).toNat < 14 := by
      by_contra no
      rw [show 14-(r+1).toNat = 0 by omega] at win
      cases xs <;> simp [lost] at win
    exact .inr ⟨if_pos room,by rintro rfl; simp [lost] at win,room,win⟩
  · rw [if_neg yes,if_neg (fun a => yes a.1)]
    rw [if_neg (fun a => yes a.1),if_neg yes,← budget] at win
    exact .inr ⟨rfl,by rintro rfl; simp [lost] at win,small,win⟩

theorem upper (l : UpperOffer.Tree) (c : Fin (newCT l.idx))
    (carry : (s.getMem 0x18f0).toNat = c.val) (small : (s.getMem 0x18f8).toNat < 14)
    (win : lost (strictHit c) (matchOffer c) f (x::xs) (14-(s.getMem 0x18f8).toNat) = false) :
    UpperOffer.Callback.status l s (f x) = 1 ∨
      (UpperOffer.Callback.status l s (f x) = 0 ∧ xs ≠ [] ∧
       (UpperOffer.Callback.refusals l s (f x)).toNat < 14 ∧
       lost (strictHit c) (matchOffer c) f xs
         (14-(UpperOffer.Callback.refusals l s (f x)).toNat) = false) := by
  have a := tests l.lt c (f x)
  dsimp only at a
  rw [← carry] at a
  exact play small a win

theorem owner (c : Fin (newCT 0))
    (carry : (s.getMem 0x18f0).toNat = c.val) (small : (s.getMem 0x18f8).toNat < 14)
    (win : lost (strictHit c) (matchOffer c) f (x::xs) (14-(s.getMem 0x18f8).toNat) = false) :
    OwnerOffer.Callback.status s (f x) = 1 ∨
      (OwnerOffer.Callback.status s (f x) = 0 ∧ xs ≠ [] ∧
       (OwnerOffer.Callback.refusals s (f x)).toNat < 14 ∧
       lost (strictHit c) (matchOffer c) f xs
         (14-(OwnerOffer.Callback.refusals s (f x)).toNat) = false) := by
  have a := tests (by decide) c (f x)
  dsimp only at a
  rw [← carry] at a
  exact play small a win

end Alias29.U2752.LogCap.Gate
