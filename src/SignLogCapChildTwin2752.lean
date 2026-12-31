import SignLogCapDescendant2752
import SignLogCapBucket2752
import SignLogCapChildPayload2752
import SignCachedParent
import OwnerMenu2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "Storage and the tip case". -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores
open Signer.OwnerTip (w read search_none_iff)
open Signer.OwnerMenu (reply plan Result)
open Uniform2752.GiveUp.LogRows.Orders (nodup_ne_prior)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
set_option autoImplicit false

theorem limbs (x : BitVec 256) : Encodes (decoded x) (Cached.low x) (Cached.high x) := by
  have eq := Cached.value_parent x
  rw [Signer.Scan.HT3.value, PathMerge.parent_value] at eq
  have low : (x.extractLsb' 0 120).toNat = x.toNat % 2^120 := by
    simp only [BitVec.extractLsb'_toNat,Nat.shiftRight_zero]
  rw [low] at eq
  change _ = payloadNat x at eq
  have l := (Cached.low x).isLt
  have h := (Cached.high x).isLt
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [decoded,BitVec.toNat_ofNat] <;> omega

variable {s t u : MachineState} {p : Word} {f a n : Nat} {q : Hash} {xs : List RowLabel}

theorem noTwin (ok : xs.Nodup) (live : n < xs.length)
    (older : ∀ j (hj : j < n), Record s (w (a+32*j)) (xs[j]'(lt_trans hj live)))
    (current : decoded (reply q s u f a n) = xs[n]) :
    (plan q s u f a n).found = none := by
  apply search_none_iff.mpr
  intro j hj same
  have item := older j hj
  have enc := limbs (reply q s u f a n)
  unfold Signer.OwnerTip.Same at same
  rw [current, ← same.1, ← same.2] at enc
  have plus : w (a+32*j+8) = w (a+32*j) + 8 := (bv_ofNat_add _ _).symm
  rw [plus] at enc
  have eq := Encodes.unique item enc
  exact nodup_ne_prior ok hj live eq

theorem noTwinStores (r : Result q s u t p f a n)
    (noneFound : (plan q s u f a n).found = none) (clear : s.getReg .x26 = 0) :
    t.getReg .x26 = 0 ∧ read t (a+32*n+28) = 0 := by
  rw [r.twins,r.twin,noneFound]
  exact ⟨clear,rfl⟩

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
