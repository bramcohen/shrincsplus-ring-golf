import Uniform2754HighSourceExposure
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Batch Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

structure Stop where
  time : ℕ
  site : Site
  out : Option Bool
  resume : ℕ

namespace Stop
def valid (s : Stop) (r : ℕ) := r ≤ s.time ∧
  s.time + (if s.out.isSome then 1 else 0) ≤ s.resume ∧ s.resume≤46
def price (s : Stop) (r : ℕ) : ℚ :=
  (1/2^min 11 (s.time-r)) * (if s.out.isSome then 1/2 else 1)
def keep (s : Stop) (k : Fin 3) (H : Ticket → Prop) (x : Ticket) :=
  (H x ∧ (Event.path k x).site s.time=s.site) ∧ ∀ d, s.out=some d → Event.turn x s.time=d

theorem nonneg (s : Stop) (r : ℕ) : 0 ≤ s.price r := by unfold price;split <;> positivity

theorem applyStop {k : Fin 3} {r : ℕ} {H : Ticket → Prop} {s : Stop}
    (h : Exposed k r H) (ok : s.valid r) :
    Exposed k s.resume (s.keep k H) ∧ probability (s.keep k H) ≤ probability H * s.price r := by
  obtain ⟨t,y,_|b,u⟩ := s <;> simp only [valid,Option.isSome_none,Option.isSome_some,
    Bool.false_eq_true,if_false,if_true] at ok
  · have eq : keep ⟨t,y,none,u⟩ k H = (fun x => H x ∧ (Event.path k x).site t=y) := by
      funext x; simp [keep]
    rw [eq]
    refine ⟨((h.later ok.1).both (exposedSite k (by omega) y)).later (show t≤u by omega),?_⟩
    simpa [price] using pointAfter h ok.1 (by omega) y
  have eq : keep ⟨t,y,some b,u⟩ k H =
      (fun x => (H x ∧ (Event.path k x).site t=y) ∧ Event.turn x t=b) := by
    funext x;simp [keep]
  rw [eq]
  have e := (h.later ok.1).both (exposedSite k (by omega) y)
  have z := bitAfter e (by omega) y (fun _ p => p.2) b
  refine ⟨((e.later (Nat.le_succ t)).both (exposedDir k (by omega) b)).later (show t+1≤u by omega),?_⟩
  simpa [price,mul_assoc] using z.trans (mul_le_mul_of_nonneg_right
    (pointAfter h ok.1 (by omega) y) (by norm_num : (0:ℚ)≤1/2))
end Stop

def legal : ℕ → List Stop → Prop
  | _, [] => True
  | r, s::ss => s.valid r ∧ legal s.resume ss

def chainPrice : ℕ → List Stop → ℚ
  | _, [] => 1
  | r, s::ss => s.price r * chainPrice s.resume ss

def chain (k : Fin 3) : (Ticket → Prop) → List Stop → Ticket → Prop
  | H, [] => H
  | H, s::ss => chain k (s.keep k H) ss

theorem chainNN (r : ℕ) (ss : List Stop) : 0 ≤ chainPrice r ss := by
  induction ss generalizing r with
  | nil => simp [chainPrice]
  | cons s ss ih => exact mul_nonneg (s.nonneg r) (ih s.resume)

theorem repeated {k : Fin 3} {r : ℕ} {H : Ticket → Prop} (ss : List Stop)
    (h : Exposed k r H) (ok : legal r ss) :
    probability (chain k H ss) ≤ probability H * chainPrice r ss := by
  induction ss generalizing r H with
  | nil => simp [chain,chainPrice]
  | cons s ss ih =>
    obtain ⟨e,cost⟩ := Stop.applyStop h (s:=s) ok.1
    rw [chain,chainPrice,←mul_assoc]
    exact (ih e ok.2).trans (mul_le_mul_of_nonneg_right cost (chainNN _ _))
#print axioms repeated
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
