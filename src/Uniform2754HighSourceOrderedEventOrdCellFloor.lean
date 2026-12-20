import Uniform2754ChainOrderedProofLateMass
import Uniform2754HighSourceOrderedEventOrdNegativeFresh

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {k : Fin 3} {n j : ℕ} {m : Fin 9} {g : List Tile}

/-- The filter accounts for the initial width as well as the elapsed days. -/
theorem floor_fee (a : g ∈ filtered k n j m) (r : Ticket) (z : Tile) (hz : z ∈ g) :
    probability (Reentry.Uniform2754.HighSource.occupied k r j z) ≤ 1/2048 := by
  have hf := (mem_filter.mp a).2.2 z hz
  unfold Return.floor at hf
  have hi := inTime a z hz
  have hw : 1024 < Event.width k * 2^(j+1+z.1) := by
    have e : Event.width k * 2^(j+1+z.1) = 2^(4+k.val+(j+1+z.1)) := by
      conv_rhs => rw [pow_add,pow_add]
      rfl
    rw [e]
    exact lt_of_lt_of_le (by decide : 1024 < 2^11)
      (Nat.pow_le_pow_right (by decide) (by omega))
  let P := Reentry.Uniform2754.HighSource.occupied k r j z
  by_cases h : ∃ x, P x
  · obtain ⟨x,hx⟩ := h
    let s := (Event.path k x).site (j+1+z.1)
    have hs := EventObl.VisitBound.fresh_flat k (H := fun _ => True)
      (fun _ _ _ => Iff.rfl) (by omega : j+1+z.1 ≤ 46) hw {s}
    simp only [mem_singleton,card_singleton,Nat.cast_one,one_mul,true_and] at hs
    apply (probMono (Q := fun y => (Event.path k y).site (j+1+z.1) = s) fun y hy =>
      FrameOf.siteUnique (show (firstFrame k r j).atSite z.1 _ _ from hy) hx).trans
    simpa [probability,Masks.ind,avgConst] using hs
  have he : ∀ x, ¬ Reentry.Uniform2754.HighSource.occupied k r j z x := not_exists.mp h
  simp [probability,Masks.ind,he,avgConst]

#print axioms floor_fee
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
