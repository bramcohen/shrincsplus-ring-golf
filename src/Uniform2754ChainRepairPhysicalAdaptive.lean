import Uniform2754ChainRepairPhysicalBackward
import Uniform2754ChainRepairPhysicalLaneCount
import Uniform2754ChainRepairPhysicalDispatch
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid Rolling

def demand (z : Lanes n) := (census z).b+(census z).c+(census z).d
abbrev Policies := ℕ → ℕ → Menu

def pick (r : ℕ) (m : Masks) (X : Tracks n) (z : Lanes n)
    (M : Policies) (all : List ℕ) : Choose (Fin n) :=
  fun b ys => M b (demand (backward r m X z (all.filter fun i => decide (b < i)) ys))

def guided (r q g : ℕ) (a : Fin n → Contacts.Path) (w : Contacts.Path)
    (R : Ranks (Fin n)) (X : Tracks n) (z : Lanes n) (M : Policies) :
    List ℕ → Atlas (Fin n) → Prop
  | [],[] => True
  | b::bs,x::xs =>
    let m := Wide.Repair.missing a w R
    let h := demand (backward r m X z bs xs)
    plan (M b h) r q g b a w (m b) (Wide.busy a w b) x ∧ guided r q g a w R X z M bs xs
  | _,_ => False

variable {a : Fin n → Contacts.Path} {q g r : ℕ} {bs : List ℕ} {us : Atlas (Fin n)}
    {R : Ranks (Fin n)} {M : Policies} {z : Lanes n} {X : Tracks n}

theorem ascending (dates : calendar s bs) : bs.Pairwise (· < ·) ∧ ∀ i∈bs,s ≤ i := by
  induction bs generalizing s with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨rfl,_,e⟩ := dates
    obtain ⟨x,h⟩ := ih e
    exact ⟨List.pairwise_cons.mpr ⟨fun y hy => by have := h y hy;omega,x⟩,
      List.forall_mem_cons.mpr ⟨le_rfl,fun y hy => by have := h y hy;omega⟩⟩

theorem adaptive {all : List ℕ} (ord : bs.Pairwise (· < ·))
    (ok : ∀ b∈bs,(all.filter fun i => decide (b < i))=(bs.filter fun i => decide (b < i)))
    (h : Wide.Repair.Hybrid.possible (pick r (Wide.Repair.missing a w R) X z M all)
      r q g a w R bs us) : guided r q g a w R X z M bs us := by
  induction bs generalizing us with
  | nil =>
    cases us with
    | nil => trivial
    | cons => simp [Wide.Repair.Hybrid.possible] at h
  | cons b bs ih =>
    cases us with
    | nil => simp [Wide.Repair.Hybrid.possible] at h
    | cons x xs =>
      obtain ⟨k,e⟩ := List.pairwise_cons.mp ord
      rw [Wide.Repair.Hybrid.possible] at h
      rw [guided]
      refine ⟨?_,ih e ?_ h.2⟩
      · have same : (all.filter fun i => decide (b < i))=bs := by
          rw [ok b List.mem_cons_self]
          simp only [List.filter_cons,lt_self_iff_false,decide_false,Bool.false_eq_true,if_false]
          exact List.filter_eq_self.mpr (fun i hi => decide_eq_true (k i hi))
        have t := h.1
        unfold pick at t
        rw [same] at t
        exact t
      intro j hj
      rw [ok j (List.mem_cons_of_mem _ hj)]
      simp [List.filter_cons,not_lt.mpr (k j hj).le]

#print axioms adaptive
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

