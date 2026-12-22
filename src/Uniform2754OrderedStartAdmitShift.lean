import Uniform2754CompleteRelative
import Uniform2754OrderedStartLift
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000
set_option Elab.async false

namespace Forest.Physical.Start
open Coins Coins.Account Coins.Account.CarrierEncode
open Paired PhysicalRanks Paths Coins.Account.CarrierPaid Coins.Account.CarrierFits
open Coins.Account.CarrierAlign Coins.Account.CarrierValid Coins.Account.CarrierFirst
open Coins.Account.CarrierEvent
open HighSource.Return.OrbitBill

open _root_.Short2755.Primary.RootGame.Alias29 (Site)

open _root_.Uniform2754.OrderedStart.Pivot (prior depth seenExposure bounded)

namespace Seeds

variable {k : Fin 3} {d s : ℕ} {P : Ticket → Prop} {T : Finset Seed}


variable {B : ℕ} {y : Site}


variable {n j : ℕ} {b : Bucket n} {x : Ticket} {vs : Fin n → Role}



open Wide.Repair.Hybrid

theorem admitShift {t t' : Tape} {c : Fin n → Coins.Account} {u : Archive n} {g : ℕ}
    {bs : List ℕ} {T K : Finset (Fin n)} {x : Fin n → Seed}
    (hs : s ≤ 36) (ht : remaining s t = remaining s t')
    (ok : u.admits B t s g c bs T K x) :
    ∃ x', u.admits B t' s g c bs T K x' := by
  let z := (goal B t).site s
  let z' := (goal B t').site s
  let moved := fun i : Fin n =>
    Density.restore (s:=s) ((Density.key s (x i)).1 - z + z',(Density.key s (x i)).2)
      (fun _ => false)
  have w := Density.targetTranslated hs B (t:=t) (t':=t') (congrFun ht)
  have lane (i) : Density.Translated s (Density.displacement s B t t')
      (play (x i)) (play (moved i)) := by
    apply Density.seedTranslated hs
    simp only [moved,Density.keyRestore,z,z',add_sub_cancel_right,and_self]
  have fin (i) : Account.live (play (moved i)) (goal B t') 36 =
      Account.live (play (x i)) (goal B t) 36 := by
    unfold Account.live Reentry.slot
    simp only [Nat.add_zero,copies.event hs (lane i 36 hs) (w 36 hs)]
  refine ⟨moved,?_,?_,ok.2.2⟩
  · intro i
    obtain ⟨a,b,d⟩ := ok.1 i
    exact ⟨a,(lane i).reads w le_rfl a b,d.trans (fin i).symm⟩
  intro i
  rw [fin]
  exact ok.2.1 i

theorem admitTails {D : Finset Tape} {c : Fin n → Coins.Account} {u : Archive n} {g : ℕ}
    {bs : List ℕ} {T K : Finset (Fin n)} (hs : s ≤ 36)
    (ok : ∀ t ∈ D, ∃ x, u.admits B t s g c bs T K x) :
    ∀ t ∈ tailsOf s D, ∃ x, u.admits B t s g c bs T K x := by
  intro t ht
  obtain ⟨t',h,e⟩ := mem_image.mp (mem_filter.mp ht).2
  obtain ⟨x,a⟩ := ok t' h
  exact admitShift hs e a

#print axioms Seeds.admitTails
end Seeds
end Forest.Physical.Start
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
