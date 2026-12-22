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

theorem idleOfNone (u : Operation) (p : Lane) (b : Bool)
    (ok : u.agrees p) (e : u.advances b p = .none) : u = .idle ∧ p = .none := by
  cases u <;> cases p <;> cases b <;>
    simp_all [Operation.advances,Operation.agrees,Operation.finishes]

theorem idleOfView (r : Run) (vs : List Visit) (b : ℕ) (d : Coins.Account)
    (h : view r vs = .idle) : Account.choose b d r vs = .idle := by
  by_cases eq : r = .dark
  · subst r
    cases vs with
    | nil => rfl
    | cons a l =>
      simp only [view,if_true] at h
      split at h <;> contradiction
  simp only [view,if_neg eq] at h
  split_ifs at h

theorem idleScript (g : ℕ) (m : Account.Masks) (X : Tracks n) (z : Lanes n)
    (bs : List ℕ) (us : Atlas (Fin n)) (i : Fin n) (d : Coins.Account)
    (ok : Account.compatible g m X z bs us) (h : Account.backward g m X z bs us i = .none) :
    z i = .none ∧ ∀ a ∈ Account.script g i m (X i) d bs us, a = .idle := by
  induction bs generalizing us d with
  | nil => exact ⟨h,by simp [Account.script]⟩
  | cons b bs ih =>
    cases us with
    | nil => exact ⟨h,by simp [Account.script]⟩
    | cons y ys =>
      rw [Account.compatible] at ok
      rw [Account.backward] at h
      obtain ⟨e,p⟩ := idleOfNone _ _ (decide (b=32)) (ok.1 i) h
      refine ⟨(ih ys d ok.2 p).1,?_⟩
      rw [Account.script]
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact idleOfView _ _ _ _ e
      exact (ih ys _ ok.2 p).2 a ha

def occupied (z : Lanes n) := univ.filter fun i => z i ≠ .none

theorem occupiedOrders {u : Archive n} {g : ℕ} {bs : List ℕ} {T K : Finset (Fin n)}
    (c : Fin n → Coins.Account) (ok : Account.compatible g u.masks u.tracks (terminalLane T K) bs u.rows) :
    T ⊆ occupied (u.initial g bs T K) ∧
    ∀ i, i ∉ occupied (u.initial g bs T K) → ∀ a ∈ u.orders g c bs i, a = .idle := by
  have aux (i) (hi : i ∉ occupied (u.initial g bs T K)) :=
    idleScript g _ _ _ _ _ i (c i) ok
      (show u.initial g bs T K i = .none from by simpa [occupied] using hi)
  refine ⟨?_,fun i hi => (aux i hi).2⟩
  intro i hi
  by_contra no
  have a := (aux i no).1
  unfold terminalLane at a
  rw [if_pos hi] at a
  split at a <;> contradiction

#print axioms Seeds.occupiedOrders
end Seeds
end Forest.Physical.Start
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
