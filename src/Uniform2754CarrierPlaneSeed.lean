import Uniform2754CarrierPlaneShift
import Uniform2754CarrierWindow

/-! Pack the old count before multiplying by the rank price. This makes
the packed seed common to all masks in one demand group. -/
namespace Uniform2754.CarrierDerivative.SecondMenu
open Finset
noncomputable section
set_option maxHeartbeats 1500000

def seedLine (H N B stride : ℕ) (codes : ℕ → ℕ → ℕ) (g i : ℕ) :=
  place N stride (fun x => horner B (reversed (fun h =>
    (if g = demandGroup h then CarrierPacked.field (codes x i / 2^(20*h)) else 0) *
      h.factorial * 512^(H-h)) (H+1)))

def lookup (f : ℕ → ℕ → ℕ) (g i : ℕ) :=
  match g with
  | 0 => CarrierRawMenu.atIndex (f 0) i
  | 1 => CarrierRawMenu.atIndex (f 1) i
  | 2 => CarrierRawMenu.atIndex (f 2) i
  | j+3 => CarrierRawMenu.atIndex (f (j+3)) i

theorem lookup_eq (f : ℕ → ℕ → ℕ) (g i : ℕ) : lookup f g i = f g i := by
  unfold lookup
  split <;> rw [CarrierRawMenu.atIndex_eq]

def rankLine (B : ℕ) (seeds : ℕ → ℕ → ℕ) (r : SecondMenu) :=
  total (fun i => r.weights i * (lookup seeds r.group i * (B+1)^(r.a-i))) (r.a+1)

theorem rankLine_eq (H N B stride : ℕ) (r : SecondMenu) :
    rankLine B (seedLine H N B stride r.codes) r = place N stride (r.base H B) := by
  simp only [rankLine,lookup_eq,seedLine,place,total_eq,base,Nat.shiftLeft_eq,coeffs,atSeed,
    sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
  ac_rfl

def shared (N B stride : ℕ) (seeds : ℕ → ℕ → ℕ) : List SecondMenu → ℕ
  | [] => 0
  | r::rs => place N stride (fun v => r.menu.run v (B*512)) * rankLine B seeds r +
      shared N B stride seeds rs

theorem shared_eq (H N B stride : ℕ) (codes : ℕ → ℕ → ℕ) (rs : List SecondMenu)
    (same : ∀ r ∈ rs, r.codes = codes) :
    shared N B stride (seedLine H N B stride codes) rs = binary H N B stride rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [shared,binary,ih (fun x hx => same x (List.mem_cons_of_mem _ hx)),
      ← same r (by simp),rankLine_eq]

#print axioms shared_eq
end
end Uniform2754.CarrierDerivative.SecondMenu
