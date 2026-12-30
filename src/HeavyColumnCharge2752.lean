import HeavyColumnAlign2752

namespace Uniform2752.Heavy.Middle
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace GuardPower.Exchange


open _root_.Short2755.Primary.RootGame.Alias29
open Contacts PhysicalRanks Reentry
open _root_.Alias29.Digest (Ticket)
set_option maxRecDepth 14000

variable {L : Type} [Fintype L] [DecidableEq L] {c n : ℕ} (k : Fin 3)
  (w : ((Unit ⊕ L) → Ticket) → ℚ) (d : Fin n → ↥shifts)
  (G : ListKey L c n → ChargeAt k (Unit ⊕ L))

def charge (v : (Unit ⊕ L) → Ticket) (g : Fin n → L) :=
  ∑ e ∈ canonical (L:=L) c n, if extra e = g then
    raw k (names e) (G e) (testColumn 0 d) v else 0

structure Covers (k : Fin 3) (w : ((Unit ⊕ L) → Ticket) → ℚ) (d : Fin n → ↥shifts)
    (G : ListKey L c n → ChargeAt k (Unit ⊕ L)) : Prop where
  stable : ∀ e ∈ canonical (L:=L) c n, blind k (names e) (G e)
  pos : ∀ e ∈ canonical (L:=L) c n, ∀ v, 0 ≤ observed k (G e) v
  size : ∀ v, 0 < w v → Guard (helper k v) (target k v) → (centers k v).card = c
  pays : ∀ e ∈ canonical (L:=L) c n, ∀ v, 0 < w v → leftNames e = centers k v →
    useful (helper k v) (target k v) (extra e) d → w v ≤ observed k (G e) v

theorem raw_pos (h : Covers k w d G) (e : ListKey L c n) (he : e ∈ canonical c n)
    (v : (Unit ⊕ L) → Ticket) : 0 ≤ raw k (names e) (G e) (testColumn 0 d) v := by
  change 0 ≤ observed k (G e) v * testColumn 0 d ((drawAll k (Unit ⊕ L) v).2.2.2 ∘ names e)
  apply mul_nonneg (h.pos e he v)
  unfold testColumn
  split <;> norm_num

theorem charge_nn (h : Covers k w d G) (v : (Unit ⊕ L) → Ticket) (g : Fin n → L) :
    0 ≤ charge k d G v g := by
  refine sum_nonneg fun e he => ?_
  split
  · exact raw_pos k w d G h e he v
  exact le_rfl

theorem useful_guard {g : Fin n → L} {a : L → End} {b : End} (h : useful a b g d) :
    Guard a b := by
  rw [Contacts.Masks.splitGuard]
  intro i
  rcases h.2.2 i with ⟨l,_,hl⟩|⟨j,hj⟩
  · exact ⟨l,hl⟩
  exact ⟨g j,hj⟩

#print axioms raw_pos
#print axioms charge_nn
#print axioms useful_guard
end GuardPower.Exchange
end
end Uniform2752.Heavy.Middle
