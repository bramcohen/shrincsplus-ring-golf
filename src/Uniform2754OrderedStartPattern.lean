import Uniform2754OrderedStartPrefix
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



open Wide.Repair.Hybrid Coins.Account.CarrierTapePaid

variable {bs : List ℕ} {g : ℕ} {K T : Finset (Fin n)} {v : DrawRanks n}
    {S : Fin n → Finset Seed} {t : Tape} {q f : ℕ} {R : Ranks (Fin n)}
    {M : Policies} {u : Archive n} {flags : Fin n → Bool}

open HighSource.Rolling Coins.Account.Colors Coins.Account.CarrierClose
open Coins.Account.CarrierSupply Coins.Account.CarrierRolled Coins.Account.CarrierAccept

namespace Prefix

variable {m : Fin 9}

structure Pattern (n j : ℕ) where
  target : PrefixBits (j+1)
  helper : Fin n → PrefixBits (j+1)
  marks : List (Cover.Mark (Fin n))

def pattern (k : Fin 3) (j : ℕ) (z : Bucket n × Ticket) : Pattern n j :=
  ⟨word (j+1) z.2,fun i => word (j+1) (z.1 i),
    HighSource.selected k n j (span j) (span_le j) z.2 z.1⟩

def realizes (k : Fin 3) (m : Fin 9) (a : Pattern n j) (z : Bucket n × Ticket) :=
  completeClass j (span j) (span_le j) m k n z.1 z.2 ∧ pattern k j z = a

def support (k : Fin 3) (n j : ℕ) (m : Fin 9) :=
  (univ.filter fun z : Bucket n × Ticket =>
    completeClass j (span j) (span_le j) m k n z.1 z.2).image (pattern k j)

theorem memSupport {a : Pattern n j} :
    a ∈ support k n j m ↔ ∃ z, realizes k m a z := by
  simp only [support,mem_image,mem_filter,mem_univ,true_and,realizes]

def codes (s : ℕ) (k : Fin 3) (m : Fin 9) (a : Pattern n j) : Finset (PrefixCode n) :=
  univ.filter fun c => ∃ z, realizes k m a z ∧ ∃ u,
    (CarrierEncode.owners z, CarrierEncode.front s (drawOf z) u) = c

theorem selectedShape (hj : j < 26) (z : Bucket n × Ticket) {a : Pattern n j}
    (h : realizes k m a z) :
    Cover.Complete (firstFrame k z.2 j) (Event.tapes k z.1) (j+1) 11 a.marks ∧
      HighSource.shape k (Event.path k z.2) j a.marks z.1 := by
  have e := h.1.1
  have p := (physicalShapes k n j (span j) z.2 z.1 e (span_le j)).choose_spec
  have eq : a.marks = (physicalShapes k n j (span j) z.2 z.1 e (span_le j)).choose := by
    rw [←h.2,pattern]
    dsimp only
    rw [HighSource.selected,dif_pos e]
  rw [eq]
  refine ⟨?_,p.2.2⟩
  have t : span j = 11 := by unfold span;omega
  exact t ▸ p.1

attribute [local irreducible] support codes

def origin (a : ↥(support k n j m)) : Bucket n × Ticket :=
  (memSupport.mp a.property).choose

theorem originOk (a : ↥(support k n j m)) : realizes k m a.val (origin a) :=
  (memSupport.mp a.property).choose_spec

def row (hj : j < 26) (hc : validCut j s) (a : ↥(support k n j m)) : PhysicalRow k n j s where
  y := (Event.path k (origin a).2).site (j+1)
  P := fixed a.val.target
  H := fun i => fixed (a.val.helper i)
  w := Event.path k (origin a).2
  xs := a.val.marks
  cut := hc
  codes := codes s k m a.val
  exposed := fixedExposure k (by omega) _
  site := fun x hx => sameSite k (hx.2.trans
    (congrArg Pattern.target (originOk a).2).symm) _ le_rfl
  past := fun _ => fixedExposure k (by omega) _
  complete := ⟨_,_,(selectedShape hj _ (originOk a)).1⟩

#print axioms row
end Prefix
end Seeds
end Forest.Physical.Start
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
