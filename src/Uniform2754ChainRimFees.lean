import Uniform2754ChainRimRelease
import Uniform2754ChainRimLedger
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Pool Pool.BatchData Assignment
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

variable {H : Type} [Fintype H] [DecidableEq H] {D : Type} [Fintype D]
    {r : H → Choice} {b : H → Run}

open Wide.History2754.Witness.Repeated Bands

variable {g : H → Status} {u : ℕ} {j : H}


def padded (k : ℕ) (f : Bool → ℚ) : Cost := (max (f false) (k*f true),f true)

def Bounded (f : Bool → ℚ) (a : ℚ) (g : Bool → ℚ) :=
  ∀ b, 0 ≤ f b ∧ f b ≤ a * g b

theorem within {f g : Bool → ℚ} {a : ℚ} (h : Bounded f a g) (pos : 0 ≤ a) (k : ℕ) :
    quoted k f (a,padded k g) := by
  have p := h false
  have q := h true
  refine ⟨p.1,q.1,pos,p.2.trans (mul_le_mul_of_nonneg_left (le_max_left ..) pos),?_,q.2⟩
  refine (mul_le_mul_of_nonneg_left q.2 (Nat.cast_nonneg k)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (le_max_right ..) pos

theorem feeNN (i j : ℕ) (D : Finset ℤ) (b : Bool) : 0 ≤ Repeated.fee i j D 1 b := by
  unfold Repeated.fee
  split_ifs <;> (try simp only [Flex.reused,Full2754.Positive.reused]) <;> positivity

def menu (C : Finset Wide.Ticket) (cost : Wide.Ticket → Bool → ℚ) (b : Bool) :=
  ∑ t ∈ C, cost t b

def fresh (C : Finset Wide.Ticket) (r : ℕ) (b : Bool) :=
  ∑ t ∈ C,(slotUnits r t : ℚ) * lateUnit t b

theorem tickets (C : Finset Wide.Ticket) (co : Wide.Ticket → Bool → ℚ)
    (rate cap : Wide.Ticket → ℚ) (a : ℚ) (f : Bool → ℚ)
    (eq : ∀ b,f b = ∑ t ∈ C,rate t * co t b)
    (prices : ∀ t ∈ C,0 ≤ rate t ∧ rate t ≤ a*cap t)
    (pos : ∀ t b, 0 ≤ co t b) :
    Bounded f a (fun b => ∑ t ∈ C,cap t * co t b) := by
  intro b
  rw [eq,mul_sum]
  refine ⟨sum_nonneg fun t ht => mul_nonneg (prices t ht).1 (pos t b),?_⟩
  exact sum_le_sum fun t ht => (mul_le_mul_of_nonneg_right (prices t ht).2 (pos t b)).trans_eq
    (mul_assoc _ _ _)

theorem tableCap (C : Finset Wide.Ticket) (co : Wide.Ticket → Bool → ℚ)
    (rate : Wide.Ticket → ℚ) (a : ℚ) (f : Bool → ℚ)
    (eq : ∀ b,f b = ∑ t ∈ C,rate t * co t b)
    (prices : ∀ t ∈ C,0 ≤ rate t ∧ rate t ≤ a)
    (pos : ∀ t b, 0 ≤ co t b) :
    Bounded f a (menu C co) := by
  simpa only [Bounded,menu,one_mul] using tickets C co rate (fun _ => 1) a f eq
    (fun t h => by simpa using prices t h) pos

theorem shareCap (C : Finset Wide.Ticket) {f row co : Bool → ℚ} {a : ℚ}
    (eq : ∀ b,f b = row true * (∑ t ∈ C,lateUnit t b))
    (init : Bounded row a co) :
    Bounded f (a * co true) (menu C lateUnit) := by
  intro b
  have pos : 0 ≤ ∑ t ∈ C,lateUnit t b := sum_nonneg fun t _ => feeNN _ _ _ _
  rw [eq]
  exact ⟨mul_nonneg (init true).1 pos,mul_le_mul_of_nonneg_right (init true).2 pos⟩

theorem freshCap (C : Finset Wide.Ticket) (w : ℕ) (u : ℕ) (s : Status) (f : Bool → ℚ)
    (eq : ∀ b,f b = ∑ t ∈ C,t.rate u 8 s * lateUnit t b)
    (high : ∀ t ∈ C,t.rate u 8 s ≤ (slotUnits w t : ℚ) / 2048) :
    Bounded f (1/2048) (fresh C w) := by
  refine tickets C lateUnit (fun t => t.rate u 8 s) (fun t => (slotUnits w t : ℚ))
    (1/2048) f eq ?_ (fun _ _ => feeNN _ _ _ _)
  intro t ht
  exact ⟨t.nonneg _ _ _,(high t ht).trans_eq (by ring)⟩

#print axioms within
#print axioms freshCap
#print axioms shareCap
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
