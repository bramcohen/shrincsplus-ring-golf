import Uniform2754ChainPrefixProofBeginning
import Uniform2754ChainPrefixProofCompress
import Uniform2754ChainPrefixProofBalance
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 14000

open Reentry.Uniform2754.HighSource.LateCount.Full
open Reentry.Uniform2754.HighSource.Return.OrbitBill
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
namespace Census
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


open Reentry.Uniform2754.HighSource
open Reentry.Paired Reentry.Paired.Forest

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest (LivePacket atTime free live)


open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest (LivePacket)
local notation "creditS" => Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.credit


variable {b : Fin 11} {c : ℕ} {p : Fin 44} {m : Fin 9} {K : Type} [DecidableEq K]



open Reentry.Paired.Forest.Single
open Reentry.Paired.Forest.Single.Prefix
open Mixed.Coarse


open Mixed


open Mixed.Packed


open Mixed.Ending

def startBoosted (u n : ℕ) (b : Fin 11) (C : Cuts) (T : Packed.Page) :=
  beginning u n (Badges.book u n b C T 0).detailed

theorem computeBoosted {i : Fin 28} (lo : 32 ≤ p.val) (eq : 4*b.val+c=p.val) (hc : c<4)
    (merge : Bool) (s : ℕ) (hs : 0<s) (C : Cuts) (T : Packed.Page)
    (cap : Controls (i.val+1) b.val (coarseLast k p b c) (unpackPool s T.pooled))
    (last : ∀ a e (g : Fin (i.val+1) → Paired.Status) w, Mixed.Tracks b.val g w →
      groupedLast k p b c merge a e g ≤ decode s T.detailed a e (Badges.boost w)) :
    Late.direct p k i ≤ Late.scale k i * (Load.unitCap k *
      ((startBoosted (Event.width k) (i.val+1) b C T : ℚ) / ((Event.width k:ℚ)^(i.val+1)*s))) := by
  let F := Badges.book (Event.width k) (i.val+1) b C T
  have z : F b.val = Badges.compress T := by simp [F,Badges.book,Badges.back] 
  let r : Receipt p k i b c := {
    merge := merge, S := s, Q := fun a => (F a).detailed, B := fun a => (F a).pooled,
    C := Badges.cuts C, date := eq, partialSize := hc,
    table := Badges.checked (Event.width k) (i.val+1) b C T (widthOK k) s hs,
    cap := by rw [z];exact cap,
    last := by rw [z];exact last }
  rw [startBoosted,←beginningEq]
  exact r.valid lo

#print axioms computeBoosted
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
