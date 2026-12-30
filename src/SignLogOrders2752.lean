import SignLogRowExecution2752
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

def wire (p : Label × Label) : Fin 4 → BitVec 64
  | 0 => BitVec.ofNat 64 p.1.val
  | 1 => BitVec.ofNat 64 (p.1.val / 2^64)
  | 2 => BitVec.ofNat 64 p.2.val
  | _ => BitVec.ofNat 64 (p.2.val / 2^64)

theorem wire_injective : Function.Injective wire := by
  intro x y h
  have a := congrArg BitVec.toNat (congrFun h 0)
  have b := congrArg BitVec.toNat (congrFun h 1)
  have c := congrArg BitVec.toNat (congrFun h 2)
  have d := congrArg BitVec.toNat (congrFun h 3)
  simp only [wire, BitVec.toNat_ofNat] at a b c d
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

def pack (p : Label × Label) : Index := payload.symm (wire p)

theorem pack_injective : Function.Injective pack :=
  payload.symm.injective.comp wire_injective

theorem payload_pack (p : Label × Label) : payload (pack p) = wire p :=
  payload.apply_symm_apply _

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

theorem draws_prefix : x.draws (oldWidth i.val) <+: x.draws (width i.val) := by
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
  have enough := h.2.2.trans (x.draws_prefix i).length_le
  rw [order, List.take_take, Nat.min_eq_left (priced_le i), List.length_take,
    Nat.min_eq_left enough]

theorem priced (h : x.Good i) :
    (x.order i).take (data i.val).offers =
      (x.draws (oldWidth i.val)).take (data i.val).offers := by
  obtain ⟨l, e⟩ := x.draws_prefix i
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

namespace Uniform2752.GiveUp.LogRows
open ShrincsGolf RiscvZkvm.Rv64
open Alias29.Shortage (Ans)
open Alias29.SearchCost (lost)
open Alias29.U2752.OfferClass (packet)
open DirectRows (strictHit matchOffer)
open Uniform2752.CountScreen (newCT)
open Uniform2752.Reuse.Mask (FirstPass)
open ShrincsGolfCandidate.Match (pr)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1400000

variable {D : Finset Query} {i : Fin 4} {p : Digest.Place} {b c : ℕ}

def Header.fromOrders (h : Header D i p b c) (s : MachineState) (n : ℕ)
    (u : D → Ans) (tape : Fin (2^25) → Ans)
    (B : (D → Ans) → Prop) (carry : Fin (newCT i.val))
    (root : ((drawSplit h.draw).N → Ans) → Orders.Root)
    (small : pr (fun z => ¬ (root z).Good i) ≤ (Uniform2753.CountScreen.Rates.loss i.val : ℝ))
    (simulation : ∀ v : R D i.val p → Ans, (root (((drawSplit h.draw).equiv v).1)).Good i →
      B ((place (R D i.val p)).install u v) →
      lost (strictHit carry) (matchOffer carry)
        (fun j => Refresh.prefixHash s n ((place (R D i.val p)).install u v,tape)
          (packet i.val b c (payload j))) ((root (((drawSplit h.draw).equiv v).1)).order i)
            14 = true) :
    FirstPass i.val (R D i.val p) (fun v => B ((place (R D i.val p)).install u v)) :=
  Orders.fromOrders (drawSplit h.draw) _ i carry root small fun v ok fail => by
    have e := simulation v ok fail
    rw [h.answer s n u tape v] at e
    exact e

end
end Uniform2752.GiveUp.LogRows
