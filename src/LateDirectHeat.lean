import LateDirectTags
import Uniform2754ChainOrderedProofNativeReady

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.Invoice.Heat
open Finset Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Kernel.Sat.Tags
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

theorem same (L : List Census.Tick) : List.Forall₂ Below L L := by
  induction L with
  | nil => exact .nil
  | cons x xs ih => exact .cons (belowSelf x) ih

theorem strip_le (p : Fin 44) (j : ℕ) {g : ℕ} (hg : g ≤ 2) (D : ℕ) {x y : ℕ}
    (h : x ≤ y) :
    List.Forall₂ Below (strip (detailed p j) g D x) (strip (detailed p j) g D y) := by
  induction D generalizing x y with
  | zero => simp [strip]
  | succ d ih =>
    cases x with
    | zero =>
      cases y with
      | zero => exact same _
      | succ y =>
        have t := ih (x:=0) (y:=y) (by omega)
        simp only [strip,Nat.min_zero,Nat.sub_zero,List.replicate_zero,List.nil_append] at t
        simp only [strip,Nat.min_zero,Nat.sub_zero,List.replicate_zero,List.nil_append,
          Nat.succ_sub_succ_eq_sub,show min (d+1) (y+1)=min d y+1 by omega,List.replicate_succ,
          List.cons_append]
        exact .cons (capped hg (by decide : 1 ≤ 4) p j) t
    | succ x =>
      cases y with
      | zero => omega
      | succ y =>
        simp only [strip,Nat.succ_sub_succ_eq_sub,show min (d+1) (x+1)=min d x+1 by omega,
          show min (d+1) (y+1)=min d y+1 by omega,List.replicate_succ,List.cons_append]
        exact .cons (belowSelf _) (ih (x:=x) (y:=y) (by omega))

variable {a : ℕ} {w v : Window} {p : Fin 44}

theorem shape_le (p : Fin 44) (n j : ℕ) (r : Raises a w v) (hz : w.z = v.z)
    (o : Bool) (u c : ℕ) :
    List.Forall₂ Below (shape (detailed p j) n w o u c) (shape (detailed p j) n v o u c) := by
  have hot {x y : ℕ} (h : x ≤ y) : badges x ≤ badges y := by
    unfold badges
    split_ifs <;> omega
  simp only [shape,r.x,r.y,hz]
  exact cat (cat (same _) (cat (strip_le p j (by decide : 1 ≤ 2) _ (hot r.tx))
    (cat (strip_le p j (by decide : 2 ≤ 2) _ (Nat.add_le_add (hot r.ty) (hot r.tz)))
      (same _)))) (same _)

theorem fine_le (n : ℕ) (r : Raises a w v) (hz : w.z = v.z)
    (o : Bool) (u c : ℕ) : fine n w p o u c ≤ fine n v p o u c := by
  unfold fine
  exact sum_le_sum fun j _ => ticksLE _ (shape_le p n j r hz o u c) j 0 0

theorem ready_le {b : Fin 11} (H : Cert p b) {n : ℕ} (hn : n ≤ 28)
    (r : Raises a w v) (hz : w.z = v.z) (o : Bool) (u c : ℕ) :
    ready n p n w o u c ≤ ready n p n v o u c := by
  by_cases h : w.x + max u c ≤ n
  · rw [readyEq H n n w o u c h le_rfl hn,readyEq H n n v o u c (r.x ▸ h) le_rfl hn]
    exact fine_le n r hz o u c
  rw [ready,if_neg h]
  exact Nat.zero_le _

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.Invoice.Heat
