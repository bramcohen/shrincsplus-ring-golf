import Uniform2754ChainPrefixProofRewind
import Uniform2754ChainPrefixProofNatGrid
import Uniform2754ChainPrefixProofJoint
import Uniform2754ChainRepairGapClipGrow
import Uniform2754ChainPrefixProofSettlement
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}



namespace Mixed


namespace Packed
open _root_.Alias29.Radix







def beginning (u n : ℕ) (Q : Table) :=
  ∑ k ∈ range (n+1), n.choose k * ((u-1)^(n-k) * Q false false (origin k))

theorem beginningEq (u n s : ℕ) (Q : Table) :
    starting u n false (decode s Q) = (beginning u n Q : ℚ) / ((u:ℚ)^n*s) := by
  rw [starting,beginning,Nat.cast_sum,mul_comm ((u:ℚ)^n) (s:ℚ),div_mul_eq_div_div]
  simp only [Nat.cast_mul,Nat.cast_pow,decode,mul_div_assoc,sum_div]

def rootCharge (u n : ℕ) (b : Fin 11) (C : Coarse.Cuts) (T : Page) :=
  beginning u n (atBlock u n b C T 0).detailed

#print axioms beginningEq
end Packed
end Mixed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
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

theorem compute {i : Fin 28} (lo : 32 ≤ p.val) (eq : 4*b.val+c=p.val) (hc : c<4)
    (merge : Bool) (s : ℕ) (hs : 0<s) (C : Cuts) (T : Packed.Page)
    (cap : Controls (i.val+1) b.val (coarseLast k p b c) (unpackPool s T.pooled))
    (last : ∀ a e (g : Fin (i.val+1) → Paired.Status) w, Mixed.Tracks b.val g w →
      groupedLast k p b c merge a e g ≤ decode s T.detailed a e w) :
    Late.direct p k i ≤ Late.scale k i * (Load.unitCap k *
      ((Packed.rootCharge (Event.width k) (i.val+1) b C T : ℚ) / ((Event.width k:ℚ)^(i.val+1)*s))) := by
  let F := atBlock (Event.width k) (i.val+1) b C T
  have z : F b.val = T := lastBlock .. 
  let r : Receipt p k i b c := {
    merge := merge, S := s, Q := fun a => (F a).detailed, B := fun a => (F a).pooled,
    C := C, date := eq, partialSize := hc,
    table := Packed.checked (Event.width k) (i.val+1) b C T (widthOK k) s hs,
    cap := by rw [z];exact cap,
    last := by rw [z];exact last }
  rw [Packed.rootCharge,←beginningEq]
  exact r.valid lo

#print axioms compute
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
