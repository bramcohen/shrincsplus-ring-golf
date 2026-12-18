import Uniform2754OrdinaryHistoryProbeOneMore
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Signed
variable {X B : Type} [Fintype X] [DecidableEq B]
variable (hit : X → Finset B) (d : X)

def eval : List (X → ℚ) → Finset B → ℚ
  | [],S => if S=∅ then 1 else 0
  | p::ps,S => ∑ x,p x * eval ps (S \ hit x)

def cut (q : B) (p : X → ℚ) (x : X) := if q ∈ hit x then 0 else p x

def Good (m : ℕ) (p : X → ℚ) :=
  (∀ x,x ≠ d → 0 ≤ p x) ∧
    ∀ S : Finset B,S.card ≤ m → 0 ≤ ∑ x,if ∀ q ∈ S,q ∉ hit x then p x else 0

theorem perm {L K : List (X → ℚ)} (h : List.Perm L K) (S : Finset B) :
    eval hit L S = eval hit K S := by
  induction h generalizing S with
  | nil => rfl
  | cons _ _ ih => simp only [eval,ih]
  | swap x y L =>
    simp only [eval,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    have e : (S \ hit b) \ hit a = (S \ hit a) \ hit b := by ext;simp;tauto
    rw [e,mul_left_comm]
  | trans _ _ ih jh => exact (ih _).trans (jh _)

theorem dropTest (L : List (X → ℚ)) (S : Finset B) (q : B) :
    eval hit L S - eval hit L (insert q S) = eval hit (L.map (cut hit q)) S := by
  induction L generalizing S with
  | nil => simp [eval]
  | cons p L ih =>
    rw [eval,eval,List.map_cons,eval,←sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    by_cases hx : q ∈ hit x
    · have eq : insert q S \ hit x = S \ hit x := by ext; simp; grind
      rw [eq,cut,if_pos hx,sub_self,zero_mul]
    have eq : insert q S \ hit x = insert q (S \ hit x) := by ext; simp; grind
    rw [eq,←mul_sub,ih,cut,if_neg hx]

theorem Good.weaken {p : X → ℚ} {n m : ℕ} (h : Good hit d m p)
    (e : n ≤ m) : Good hit d n p :=
  ⟨h.1,fun T b => h.2 T (b.trans e)⟩

theorem Good.restrict {p : X → ℚ} {n : ℕ} (h : Good hit d (n+1) p)
    (q : B) : Good hit d n (cut hit q p) := by
  constructor
  · intro x hx
    unfold cut
    split
    · exact le_rfl
    exact h.1 x hx
  intro S hs
  have v := h.2 (insert q S) ((card_insert_le _ _).trans (by omega))
  refine v.trans (le_of_eq ?_)
  apply sum_congr rfl
  intro x _
  by_cases hx : q ∈ hit x <;> simp [cut,hx]

#print axioms dropTest
#print axioms Good.restrict
end Signed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
