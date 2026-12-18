import Uniform2754ChainPrefixProofRealize
import Uniform2754ChainOrderedProofNativeJoint
import Uniform2754ChainLateProofSwitch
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

structure Receipt (p : Fin 44) (k : Fin 3) (i : Fin 28) (b : Fin 11) (c : ℕ) where
  merge : Bool
  S : ℕ
  Q : ℕ → Table
  B : ℕ → Pool
  C : Cuts
  date : 4*b.val+c=p.val
  partialSize : c < 4
  table : Packed.checks (Event.width k) (i.val+1) S b Q B C
  cap : Controls (i.val+1) b.val (coarseLast k p b c) (unpackPool S (B b.val))
  last : ∀ a e (g : Fin (i.val+1) → Paired.Status) w, Mixed.Tracks b.val g w →
      groupedLast k p b c merge a e g ≤ decode S (Q b.val) a e w

def Receipt.price {i : Fin 28} (r : Receipt p k i b c) :=
  Late.scale k i * (Load.unitCap k * starting (Event.width k) (i.val+1) false (decode r.S (r.Q 0)))

theorem Receipt.valid {i : Fin 28} (r : Receipt p k i b c) (lo : 32 ≤ p.val) :
    Late.direct p k i ≤ r.price := by
  have h := Packed.realize (u:=Event.width k) (b:=b) (n:=i.val+1) (s:=r.S)
    (widthOK k) r.Q r.B r.C r.table
  unfold Receipt.price
  exact pricedJoint (b:=b) (c:=c) p k i lo r.date r.partialSize r.merge
    (fun a => decode r.S (r.Q a)) (fun a => unpackPool r.S (r.B a)) r.C h.1 h.2 r.cap r.last

theorem settle (r : ∀ p : Fin 44, 32 ≤ p.val → ∀ k (i : Fin 28), 3 ≤ i.val+1 →
    ∃ b c, ∃ a : Receipt p k i b c,
      a.price + Late.projected p k i + Late.incomplete p k i ≤ Late.Switch.ticks p k i) :
    Edge.late * 10^6 ≤ mixedTargets.late := by
  apply Late.Switch.fit
  intro p h k i hi
  obtain ⟨b,c,a,ok⟩ := r p h k i hi
  rw [Late.splitCell]
  exact le_trans (add_le_add (add_le_add (a.valid h) le_rfl) le_rfl) ok

#print axioms settle
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
