import Uniform2754LatePrefixOwner
import Uniform2754LatePrefixTrace

/-! Price a route sum on full tickets, partitioned into independent
target and helper events. The target directions are still fresh. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Batch Finset RankMask
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

namespace Prefix

abbrev Bill (n : ℕ) := Ticket → (Fin n → Ticket) → ℚ
abbrev Conditions (n : ℕ) := Fin n → Ticket → Prop

def chargeOn (B : Bill n) (P : Ticket → Prop) (H : Conditions n) : ℚ :=
  avg (fun x => avg (fun y => if P x ∧ history H y then B x y else 0))

def weight (P : Ticket → Prop) (H : Conditions n) : ℚ :=
  probability P * probability (history H)

theorem constantCharge (P : Ticket → Prop) (H : Conditions n) (u : ℚ) :
    chargeOn (fun _ _ => u) P H = weight P H * u := by
  have split (x : Ticket) (y : Fin n → Ticket) :
      (if P x ∧ history H y then u else 0) = (u * Masks.ind (P x)) * Masks.ind (history H y) := by
    by_cases h : P x <;> by_cases g : history H y <;> simp [h,g,Masks.ind]
  unfold chargeOn weight probability
  simp_rw [split,avgTimes]
  have e (x : Ticket) : u * Masks.ind (P x) * avg (fun y => Masks.ind (history H y)) =
      (u * avg (fun y => Masks.ind (history H y))) * Masks.ind (P x) := by ring
  simp_rw [e,avgTimes]
  ring

def routeBill {A L : Type} (s : Finset A) (q : A → RouteQuote (Fin n) L) : Bill n :=
  fun x y => ∑ a ∈ s, (q a x.1 (fun i => (y i).1)).price

theorem trace_on_tickets {A L : Type} (s : Finset A) (q : A → RouteQuote (Fin n) L) :
    traceTotal s q = avg (fun x => avg (routeBill s q x)) := by
  let _ : Nonempty Paths.Vector11 := ⟨fun i => ⟨0,(Paths.limits i.val).1⟩⟩
  have h := joint_split (I:=Fin n) (fun r u _ _ => ∑ a ∈ s, (q a r u).price)
  simp only [avgConst] at h
  exact h.symm

variable (k : Fin 3)

def fixedOwner (o : Fin (Event.width k)) : Ticket :=
  ((⟨o.val,o.isLt.trans_le (Event.limits k).2⟩,0),0)

theorem fixed_eq (o : Fin (Event.width k)) : Event.owner k (fixedOwner k o) = o :=
  Fin.ext (Nat.mod_eq_of_lt o.isLt)

def parentEvent (o : Fin (Event.width k)) (x : Ticket) := Event.owner k x = o

theorem sum_boxes (B : Bill n) :
    avg (fun x => avg (B x)) =
      ∑ o, ∑ S ∈ (univ : Finset (Fin n)).powerset,
        chargeOn B (parentEvent k o) (ownerLane k (fixedOwner k o) S) := by
  unfold chargeOn
  simp_rw [←ownerExact]
  simp_rw [←avgFinset]
  apply congrArg avg
  funext x
  apply congrArg avg
  funext y
  symm
  rw [sum_eq_single_of_mem (Event.owner k x) (mem_univ _)]
  · let z := fixedOwner k (Event.owner k x)
    rw [sum_eq_single_of_mem (matchSet k z y) (mem_powerset.mpr (subset_univ _))]
    · exact if_pos ⟨rfl,rfl⟩
    · intro S _ h
      exact if_neg fun e => h e.2.symm
  · intro o _ h
    exact sum_eq_zero fun S _ => if_neg fun e => h e.1.symm

theorem box_root (B : Bill n) (j : ℕ) (f : State → ℚ)
    (h : ∀ o (S : Finset (Fin n)),
      chargeOn B (parentEvent k o) (ownerLane k (fixedOwner k o) S) ≤
      weight (parentEvent k o) (ownerLane k (fixedOwner k o) S) * f (startState S.card)) :
    avg (fun x => avg (B x)) ≤ root ⟨Event.width k,n,j⟩ f := by
  rw [sum_boxes k]
  refine le_trans (sum_le_sum fun o _ => sum_le_sum fun S _ => h o S) ?_
  have each (o : Fin (Event.width k)) :
      ∑ S ∈ (univ : Finset (Fin n)).powerset,
        weight (parentEvent k o) (ownerLane k (fixedOwner k o) S) * f (startState S.card) =
        (1/(Event.width k:ℚ)) * root ⟨Event.width k,n,j⟩ f := by
    have p : probability (parentEvent k o) = 1/(Event.width k:ℚ) := by
      change probability (fun y => Event.owner k y = o) = _
      simpa only [fixed_eq] using ownerProb k (fixedOwner k o)
    rw [←root_eq (n:=n) k (fixedOwner k o),mul_sum]
    apply sum_congr rfl
    intro S _
    rw [weight,p,ownerExact,mul_assoc]
  simp only [each,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have pos := (Event.limits k).1
  apply le_of_eq
  field_simp

#print axioms box_root
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
