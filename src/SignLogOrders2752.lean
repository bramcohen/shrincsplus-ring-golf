import SignLogRowLimits2752
import Alias29PortShape

/-! Ordered offer indices from the first pass. See docs/reduction/SignLogOrders2752.md. -/
namespace Uniform2752.GiveUp.LogRows.Orders
open Alias29.Shortage (Ans)
open Alias29.SearchCost (lost)
open ShrincsGolfCandidate.Match (disc newp disc_nodup disc_prefix pr pr_equiv pr_fst)
open Uniform2752.CountScreen (data newCT)
open Uniform2752.Reuse.Mask (DrawSplit FirstPass)
open DirectRows (listSeries strictHit matchOffer refusal)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

abbrev Label := Fin (2^128)
abbrev Index := Fin (2^256)

def pack (p : Label × Label) : Index :=
  ⟨p.1.val + 2^128 * p.2.val, by omega⟩

theorem pack_injective : Function.Injective pack := by
  rintro ⟨a,b⟩ ⟨x,y⟩ h
  have e : a.val + 2^128 * b.val = x.val + 2^128 * y.val := congrArg Fin.val h
  exact Prod.ext (Fin.ext (by change a.val = x.val; omega))
    (Fin.ext (by change b.val = y.val; omega))

def oldWidth : ℕ → ℕ
  | 0 => 9667
  | 1 => 10611
  | 2 => 9270
  | _ => 10988

def width : ℕ → ℕ
  | 0 => 12250
  | 1 => 11800
  | i => oldWidth i

theorem width_le (i : Fin 4) : oldWidth i.val ≤ width i.val := by
  fin_cases i <;> decide +kernel

structure Root where
  left : List Label
  right : List Label
  agree : Label → Label → Bool

namespace Root
variable (x : Root) (i : Fin 4)

def draws (m : ℕ) : List Index :=
  (disc x.agree x.left x.right (2*m)).map pack

def order := (x.draws (width i.val)).take (offers i.val)

theorem square (m t : ℕ) (ht : t ≤ 2*m) :
    disc x.agree (x.left.take m) (x.right.take m) t =
      disc x.agree x.left x.right t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [disc, disc, ih (by omega)]
    have a : t / 2 < m := by omega
    simp only [newp, List.getElem?_take, if_pos a, List.take_take,
      Nat.min_eq_left a.le, Nat.min_eq_left (Nat.succ_le_of_lt a)]

theorem prefix : x.draws (oldWidth i.val) <+: x.draws (width i.val) := by
  obtain ⟨l, e⟩ := disc_prefix x.agree x.left x.right (Nat.mul_le_mul_left 2 (width_le i))
  exact ⟨l.map pack, by unfold draws; rw [← List.map_append, e]⟩

def Good : Prop :=
  x.left.Nodup ∧ x.right.Nodup ∧
    (data i.val).offers ≤ (x.draws (oldWidth i.val)).length

theorem unique (h : x.Good i) : (x.order i).Nodup :=
  ((disc_nodup x.agree x.left x.right h.1 h.2.1 (2 * width i.val)).map
    pack_injective).sublist (List.take_sublist _ _)

theorem size (h : x.Good i) :
    ((x.order i).take (data i.val).offers).length = (data i.val).offers := by
  have enough := h.2.2.trans (x.prefix i).length_le
  rw [order, List.take_take, Nat.min_eq_left (priced_le i), List.length_take,
    Nat.min_eq_left enough]

theorem priced (h : x.Good i) :
    (x.order i).take (data i.val).offers =
      (x.draws (oldWidth i.val)).take (data i.val).offers := by
  obtain ⟨l, e⟩ := x.prefix i
  rw [order, List.take_take, Nat.min_eq_left (priced_le i), ← e,
    List.take_append_of_le_length h.2.2]

theorem full (h : offers i.val ≤ (x.draws (width i.val)).length) :
    (x.order i).length = offers i.val := by
  rw [order, List.length_take, Nat.min_eq_left h]

end Root

variable {J : Type} [Fintype J] [DecidableEq J]

def fromOrders (sp : DrawSplit J) (B : (J → Ans) → Prop) (i : Fin 4)
    (c : Fin (newCT i.val)) (root : (sp.N → Ans) → Root)
    (small : pr (fun z => ¬ (root z).Good i) ≤ (Uniform2753.CountScreen.Rates.loss i.val : ℝ))
    (simulation : ∀ v : J → Ans, (root (sp.equiv v).1).Good i → B v →
      lost (strictHit c) (matchOffer c) (fun j => BitVec.ofFin ((sp.equiv v).2 j))
        ((root (sp.equiv v).1).order i) 14 = true) :
    FirstPass i.val J B where
  sp := sp
  short z := ¬ (root z).Good i
  pairs z ok := listSeries _ ((root z).size i (of_not_not ok))
    (((root z).unique i (of_not_not ok)).sublist (List.take_sublist _ _))
  carry := c
  first v ok bad := by
    have g := of_not_not ok
    exact (refusal c (fun j => BitVec.ofFin ((sp.equiv v).2 j)) _
      ((root _).size i g) (((root _).unique i g).sublist (List.take_sublist _ _)) 14).trans
        (failed_take _ _ _ _ _ _ (simulation v g bad))
  loss := ((pr_equiv sp.equiv (fun z => ¬ (root z.1).Good i)).trans
    (pr_fst (Ω' := CarryPath.Table (2^256)) (fun z => ¬ (root z).Good i))).le.trans small

end
end Uniform2752.GiveUp.LogRows.Orders
