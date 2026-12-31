import Uniform2752LargeFirstSupport

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset Contacts Paths Batch Contacts.Sieve.Large Contacts.Sieve.Small
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

theorem avg_bool {A : Type} [Fintype A] (g : Bool → A → ℚ) :
    avg (fun x => ∑ b, g b x) = ∑ b, avg (g b) := by
  unfold avg
  rw [sum_comm, sum_div]

theorem gated_bool {A B : Type} [Fintype A] [Fintype B]
    (ok : A → B → Prop) [∀ x y, Decidable (ok x y)] (g : Bool → A → B → ℚ) :
    (avg fun x => avg fun y => if ok x y then ∑ b, g b x y else 0) =
      ∑ b, avg fun x => avg fun y => if ok x y then g b x y else 0 := by
  rw [← avg_bool (fun b x => avg fun y => if ok x y then g b x y else 0)]
  refine congrArg avg (funext fun x => ?_)
  rw [← avg_bool (fun b y => if ok x y then g b x y else 0)]
  refine congrArg avg (funext fun y => ?_)
  by_cases h : ok x y <;> simp [h]

def fourth (k : Fin 3) (q : ℕ) := decide (k.val = 1 ∧ q = 29)

def supported (k : Fin 3) (j : ℕ) (b : Bool) : Prop := b = true → 7-k.val ≤ j+2

variable {q : ℕ}

def selected (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (a : Bucket q) (r : Ticket) : ℚ :=
  ∑ xs ∈ routes with triple xs = b,
    routePrice (firstFrame k r j) (Event.tapes k a) (j+1) xs (P.len xs) (P.need xs)

def value (P : Plan q) (k : Fin 3) (e j : ℕ) (b : Bool) : ℚ :=
  avg fun a : Bucket q => avg fun r : Ticket =>
    if prefixOK k j a r ∧ MiddleBand.atPeak k false (fourth k q) e a r
    then selected P k j b a r else 0

theorem unsupported (P : Plan q) (k : Fin 3) (e j : ℕ) (b : Bool)
    (h : ¬ supported k j b) : value P k e j b = 0 := by
  have hb : b = true := by by_contra hn; exact h (fun h' => (hn h').elim)
  have early : j+2 < 7-k.val := Nat.lt_of_not_ge (fun h' => h (fun _ => h'))
  have z (a : Bucket q) (r : Ticket) : selected P k j b a r = 0 := by
    refine sum_eq_zero fun xs hx => triple_zero k j early a r ?_ _ _
    exact of_decide_eq_true ((mem_filter.mp hx).2.trans hb)
  simp [value,z,avg]

abbrev Rate := ℕ → ℕ → Bool → ℕ

def total (k : Fin 3) (q : ℕ) (J : Finset ℕ) (R : Rate) : ℚ :=
  ∑ e ∈ MiddleBand.endpoints false (fourth k q), ∑ j ∈ J,
    ∑ b : Bool, if supported k j b then value (firstPlan q (R e j b)) k e j b else 0

attribute [local irreducible] avg Finset.univ

theorem dates_le (lo : 29 ≤ q) (hi : q ≤ 45) (k : Fin 3) (J : Finset ℕ)
    (hj : ∀ j ∈ J, j < 36) (R : Rate) :
    (∑ j ∈ J, prob q (fun a r =>
      deepAt j k q a r ∧ MiddleBand.allowed (MiddleBand.physical k q) a r)) ≤ total k q J R := by
  refine (band_sum (fun e j b => firstPlan q (R e j b)) lo hi k (fourth k q) J hj).trans_eq ?_
  refine sum_congr rfl fun e _ => sum_congr rfl fun j _ => ?_
  have eq := gated_bool (fun (a : Bucket q) (r : Ticket) =>
    prefixOK k j a r ∧ MiddleBand.atPeak k false (fourth k q) e a r)
    (fun b => selected (firstPlan q (R e j b)) k j b)
  refine Eq.trans ?_ (eq.trans ?_)
  · unfold bandPrice
    refine congrArg avg (funext fun a => congrArg avg (funext fun r => ?_))
    rfl
  refine sum_congr rfl fun b _ => ?_
  trans value (firstPlan q (R e j b)) k e j b
  · unfold value
    refine congrArg avg (funext fun a => congrArg avg (funext fun r => ?_))
    rfl
  by_cases h : supported k j b
  · rw [if_pos h]
  · rw [if_neg h]
    exact unsupported _ _ _ _ _ h

#print axioms dates_le
#print axioms avg_bool
#print axioms gated_bool
#print axioms unsupported

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
