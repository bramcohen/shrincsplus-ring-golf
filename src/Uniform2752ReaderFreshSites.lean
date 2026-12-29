import Uniform2752ReaderRowSites
import Uniform2754ImagesFill

/-! Installation leaves the two fresh families untouched. -/
namespace Uniform2752.Reader.Cells
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.Alias29.External.Projection (Starts msg words)
open Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh (Rows)
open Alias29.U2754.Images (Address RawTable request install untouched)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000

theorem apart (sd : BitVec 128) (a : Address) (sk : SecretKey) (i : Index) :
    request sd a ≠ location sk i := by
  intro eq
  have h := Alias29.U2754.Images.header sd a
  rw [eq] at h
  rcases i with m | ⟨m,r⟩
  · have p : (unpackWord (location sk (.inl m)).2 0).toNat = 2 := by
      change (unpackWord (seedSite sk m).2 0).toNat = 2
      rw [seedSite, query_word _ _ _ (by decide)]
      rfl
    omega
  · have p : (unpackWord (location sk (.inr (m,r))).2 0).toNat = 3 := by
      change (unpackWord (msg r m).2 0).toNat = 3
      rw [msg, query_word _ _ _ (by decide)]
      rfl
    omega

private theorem seed_at {X : Type} [Fintype X] (addr : Index ↪ X) (f : X → ReplyWord)
    (m : Message) :
    divide (f (addr (.inl m))) = ((splitTable addr f).1.2 m,(splitTable addr f).2.1 m) := rfl

variable (D : Finset Query) (sk : SecretKey) (cover : ∀ i, location sk i ∈ D)
    (sd : BitVec 128) (sites : ∀ a, request sd a ∈ D) (raw : RawTable)
    (w : Rest ↥D) (r : Starts) (h : Rows)

def reassembled : ↥D → ReplyWord :=
  install sd D sites raw ((splitTable (addresses D sk cover)).symm (w,r,h))

theorem seed_value (m : Message) :
    (reassembled D sk cover sd sites raw w r h (addresses D sk cover (.inl m))).toNat =
      (w.2 m).val * 2^92 + (r m).val := by
  rw [reassembled, untouched _ _ _ _ _ _ (fun a => apart sd a sk (.inl m))]
  have back : divide ((splitTable (addresses D sk cover)).symm (w,r,h)
      (addresses D sk cover (.inl m))) = (w.2 m,r m) := by
    rw [seed_at, Equiv.apply_symm_apply]
  rw [show (splitTable (addresses D sk cover)).symm (w,r,h) (addresses D sk cover (.inl m)) =
      divide.symm (w.2 m,r m) from divide.eq_symm_apply.mpr back]
  change (BitVec.ofNat 256 ((w.2 m).val * 2^92 + (r m).val)).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have := (w.2 m).isLt
  have hr := ZMod.val_lt (r m)
  omega

theorem row_value (m : Message) (s : Salt) :
    (reassembled D sk cover sd sites raw w r h (addresses D sk cover (.inr (m,s)))).toFin =
      h m s := by
  rw [reassembled, untouched _ _ _ _ _ _ (fun a => apart sd a sk (.inr (m,s)))]
  rw [← row_at (addresses D sk cover), Equiv.apply_symm_apply]

end
end Uniform2752.Reader.Cells
