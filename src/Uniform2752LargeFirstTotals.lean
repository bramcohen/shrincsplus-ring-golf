import Uniform2752LargeFirstBands
import Alias29ContactsInitial
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
noncomputable section
open Finset Contacts Paths Batch Contacts.Sieve.Large Contacts.Sieve.Small
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

theorem central_pick {xs : List Arc} (h : xs ∈ triples) (ys : List Marker) :
    ∃ i : Pick xs ys, age xs ys i = 1 ∧ coordX xs ys i = 1 := by
  simp only [triples,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl <;> exact ⟨.inl ⟨1,by decide⟩,rfl,rfl⟩

theorem no_central (s x : ℕ) (b : Bool) (hs : s < 512) (hx : x < 1024) :
    (if b then 2*(s:ℤ)-x+1 else (x:ℤ)-2*s) % 2049 ≠ 1025 % 2049 := by
  have sep : ∀ z : ℤ, -1024 < z → z < 1025 → z % 2049 ≠ 1025 % 2049 := by intro z lo hi; omega
  apply sep <;> split <;> omega

theorem owner_limit (k : Fin 3) (j : ℕ) (early : j + 2 < 7-k.val) :
    16*2^k.val*2^j ≤ 256 := by
  rw [mul_assoc,← pow_add]
  have h : k.val+j ≤ 4 := by omega
  exact Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by decide) h)

variable {q : ℕ}

theorem no_early_marker (k : Fin 3) (j : ℕ) (early : j + 2 < 7-k.val)
    (a : Bucket q) (r : Ticket) (l : Fin q) :
    ¬ (firstFrame k r j).marker (Event.tapes k a) (j+1) 1 1 l := by
  have small := owner_limit k j early
  change Event.width k * 2^j ≤ 256 at small
  have hw := (pathWidth (Event.path k r) (Event.owner k r).isLt j).trans_le small
  have hs : (firstFrame k r j).site.val < 512 := by
    change (2*((Event.path k r).site j).val + (!(Event.path k r).dir j).toNat)%2049 < 512
    apply lt_of_le_of_lt (Nat.mod_le _ _)
    cases (Event.path k r).dir j <;> simp <;> omega
  have hx : ((Event.tapes k a).pos l (j+1+1)).val < 1024 := by
    have h := pathWidth (Event.path k (a l)) (Event.owner k (a l)).isLt (j+1+1)
    refine h.trans_le ?_
    rw [pow_succ,pow_succ,← mul_assoc,← mul_assoc]
    omega
  intro hit
  exact no_central _ _ (firstFrame k r j).reverse hs hx hit.2.2

theorem triple_zero (k : Fin 3) (j : ℕ) (early : j + 2 < 7-k.val)
    (a : Bucket q) (r : Ticket) {xs : List Arc} (h : xs ∈ triples) (n c : ℕ) :
    routePrice (firstFrame k r j) (Event.tapes k a) (j+1) xs n c = 0 := by
  unfold routePrice
  apply choices_zero
  intro ys _
  obtain ⟨i,ha,hx⟩ := central_pick h ys
  unfold markerPrice assignments
  split
  · apply sum_eq_zero
    intro e _
    apply if_neg
    intro all
    have hit := all i
    rw [ha,hx] at hit
    exact no_early_marker k j early a r (e i) hit
  · rfl
end
noncomputable section
open Finset Contacts Paths Batch Contacts.Sieve.Large Contacts.Sieve.Small
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

theorem avg_bool {A : Type} [Fintype A] (g : Bool → A → ℚ) :
    avg (fun x => ∑ b, g b x) = ∑ b, avg (g b) := by
  unfold avg
  rw [sum_comm, sum_div]

theorem gated_bool {A B : Type} [Fintype A] [Fintype B]
    (ok : A → B → Prop) (g : Bool → A → B → ℚ) :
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

theorem dates_le (lo : 29 ≤ q) (hi : q ≤ 45) (k : Fin 3) (J : Finset ℕ)
    (hj : ∀ j ∈ J, j < 36) (R : Rate) :
    (∑ j ∈ J, prob q (fun a r =>
      deepAt j k q a r ∧ MiddleBand.allowed (MiddleBand.physical k q) a r)) ≤ total k q J R := by
  refine (band_sum (fun e j b => firstPlan q (R e j b)) lo hi k (fourth k q) J hj).trans_eq ?_
  refine sum_congr rfl fun e _ => sum_congr rfl fun j _ => ?_
  have eq := gated_bool (fun (a : Bucket q) (r : Ticket) =>
    prefixOK k j a r ∧ MiddleBand.atPeak k false (fourth k q) e a r)
    (fun b => selected (firstPlan q (R e j b)) k j b)
  refine eq.trans (sum_congr rfl fun b _ => ?_)
  by_cases h : supported k j b
  · rw [if_pos h] <;> rfl
  · rw [if_neg h]
    exact unsupported _ _ _ _ _ h
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
