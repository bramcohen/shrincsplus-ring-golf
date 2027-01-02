import Uniform2752LargeFirstOwners
import Uniform2752LargeFirstWordContact

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false

section
variable {S U : Type} [Fintype U]

def plainAt {n : ℕ} (B : Fin n → Pieces S U)
    (s : Fin (n+1) → S) (u : Fin n → U) (z : Fin n) :=
  (B z).x true (s z.castSucc) (s z.succ) (u z)

def changeAt {n : ℕ} (B : Fin n → Pieces S U)
    (s : Fin (n+1) → S) (u : Fin n → U) (z : Fin n) :=
  (B z).y true (s z.castSucc) (s z.succ) (u z)

def specialSum {n : ℕ} (x y : Fin n → ℚ) :=
  ∑ i : Fin n, ∏ z : Fin n, if z = i then y z else x z

theorem special_succ {n : ℕ} (x y : Fin (n+1) → ℚ) :
    specialSum x y = x 0 * specialSum (fun i => x i.succ) (fun i => y i.succ) +
      y 0 * ∏ i : Fin n, x i.succ := by
  have ne (i : Fin n) : (0 : Fin (n+1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
  unfold specialSum
  rw [Fin.sum_univ_succ,add_comm,mul_sum]
  simp only [Fin.prod_univ_succ,Fin.succ_ne_zero,ne,if_true,if_false,
    Fin.succ_inj]

theorem plain_prod {n : ℕ} (g : S → ℚ) (B : Fin n → Pieces S U)
    (s : Fin (n+1) → S) (u : Fin n → U) :
    plainPath true g B (s 0) (fun z => s z.succ) u =
      (∏ z, plainAt B s u z) * g (s (Fin.last n)) := by
  induction n with
  | zero => simp [plainPath,Fin.last]
  | succ n ih =>
    rw [plainPath,Fin.prod_univ_succ, mul_assoc]
    exact congrArg (_ * ·) (ih (fun i => B i.succ) (fun i => s i.succ) (fun i => u i.succ))

theorem change_prod {n : ℕ} (g : S → ℚ) (B : Fin n → Pieces S U)
    (s : Fin (n+1) → S) (u : Fin n → U) :
    changedPath true g B (s 0) (fun z => s z.succ) u =
      specialSum (plainAt B s u) (changeAt B s u) * g (s (Fin.last n)) := by
  induction n with
  | zero => simp [specialSum,changedPath]
  | succ n ih =>
    rw [changedPath,special_succ,add_mul,mul_assoc,mul_assoc]
    exact congrArg₂ (· + ·)
      (congrArg (_ * ·) (ih (fun i => B i.succ) (fun i => s i.succ) (fun i => u i.succ)))
      (congrArg (_ * ·) (plain_prod g (fun i : Fin n => B i.succ)
        (fun i => s i.succ) (fun i => u i.succ)))

theorem history_product {n : ℕ} (v g : S → ℚ) (a : ℚ) (B : Fin n → Pieces S U)
    (s : Fin (n+1) → S) (u : Fin n → U) :
    historyCost true v g a B s u =
      v (s 0) * ((a * ∏ z, plainAt B s u z) +
        specialSum (plainAt B s u) (changeAt B s u)) * g (s (Fin.last n)) := by
  rw [historyCost,plain_prod,change_prod]
  ring

theorem special_erase {n : ℕ} (x y : Fin n → ℚ) :
    specialSum x y =
      ∑ i : Fin n, y i * ∏ z ∈ univ.erase i, x z := by
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_prod_erase _ _ (mem_univ i),if_pos rfl]
  refine congrArg (_ * ·) (prod_congr rfl fun z hz => ?_)
  exact if_neg (mem_erase.mp hz).1

end

def remaining {S U : Type} [Fintype U] {n : ℕ} (g : S → ℚ) (a : ℚ)
    (B : Fin n → Pieces S U) (s : Fin (n+1) → S) (u : Fin n → U) :=
  ((a * ∏ z, plainAt B s u z) +
    ∑ i : Fin n, changeAt B s u i * ∏ z ∈ univ.erase i, plainAt B s u z) *
      g (s (Fin.last n))

theorem factor_initial {S U : Type} [Fintype U] {n : ℕ} (v g : S → ℚ) (a : ℚ)
    (B : Fin n → Pieces S U) (s : Fin (n+1) → S) (u : Fin n → U) :
    historyCost true v g a B s u = v (s 0) * remaining g a B s u := by
  rw [history_product,special_erase,remaining,mul_assoc]

def scheduleBill (r : Rates) (words : Fin 11 → List Rank.Letter) (v : Front)
    (k : Fin 3) (q e j : ℕ) (t : Timeline) :=
  remaining (fun i : FirstState => r.guard (decide (4 ≤ i.2.val)) i.1)
    v.normal (r.exactFlow words v k j (past (fourth k q) e) e) t.state t.arrivals

theorem scheduled_contact {k : Fin 3} {q e j : ℕ} (P : Plan q) (b : Bool)
    (he : e ∈ MiddleBand.endpoints false (fourth k q)) (hj : j < 36)
    {r : Rates} {words : Fin 11 → List Rank.Letter}
    (ok : ∀ z, Rank.realized (words z) (r.law z)) (v : Front)
    (hg : ∀ d c, 0 ≤ r.guard d c)
    (contact : ∀ t, admissible k q e t → ∀ S : Finset (Fin q), S.card = (t.state 0).1.val →
      avg (fun x => Start.fiber (Start.unpackTicket k) (Event.owner k x) S
        (fun a => Start.fee P k e j b t a x)) ≤
        (((Event.width k - 1)^(q-(t.state 0).1.val) : ℕ) : ℚ) *
          scheduleBill r words v k q e j t) :
    FirstCover.value P k e j b ≤
      ((r.inputs v j).makeRow k j (past (fourth k q) e) e hj).cost k q e := by
  refine word_contact P b he hj ok v hg fun t ht => ?_
  rw [pathBill,factor_initial]
  exact Start.initial P k e j b t ht _ (contact t ht)

#print axioms history_product
#print axioms factor_initial
#print axioms scheduled_contact
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
