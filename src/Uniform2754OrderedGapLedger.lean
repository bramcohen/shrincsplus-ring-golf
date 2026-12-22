import Uniform2754OrderedGapLink
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
open Contacts Paths Batch Finset _root_.Alias29 _root_.Alias29.PairLite
open _root_.Uniform2754.Small.Packed.Columns
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 15000

variable {s m n u a : ℕ} {i : Bool} {w : Paired.Window}
    {v : ℕ → ℕ} {A : ℕ → ℕ → ℕ} {W : ℕ → Paired.Window}


structure Ledger where
  rows : Finset ℕ
  items : ℕ → Team
  carry : ℕ → ℕ

namespace Ledger
variable (L M : Ledger) {P : Policy}

def bill (n : ℕ) := teamRows L.rows L.items n L.carry

structure Ready (n u a : ℕ) (P : Policy) : Prop where
  left : feasible L.rows L.items Team.left n
  right : feasible L.rows L.items Team.right n
  good : ∀ j ∈ L.rows, (L.items j).Valid n u a P

structure Next (n u a : ℕ) (P : Policy) : Prop where
  ready : L.Ready n u a P
  carry : M.carry = roll L.rows L.items n u a L.carry
  links : ∃ (T : Finset Paired.Window) (t : Paired.Window → ℕ → ℕ)
      (f : Position Paired.Window Port → Position ℕ Bool),
    Routing n (cells L.rows (fun j => (L.items j).cutoff)) (fun j => (L.items j.1).row)
      (fun j => (L.items j.1).sent n u a) (fun j => j.2) T t ∧
    Sheet.Fits (landed T t) (teamSheet M.rows M.items) f

theorem step (hu : Width u) (hn : n ≤ 73) (ha : a < 6) (h : L.Next M n u a P) :
    Step n u a P (L.bill n) (M.bill n) := by
  obtain ⟨T,t,_,route,reorder⟩ := h.links
  unfold bill
  rw [h.carry]
  exact Step.after (run_reserve L.rows L.items T t hu (by omega) hn h.ready.left
    h.ready.right h.ready.good route) (receive_rows M.rows M.items T t reorder n _)

variable (J : ℕ → Ledger)

def bills (n u a : ℕ) : Bill := if a = 0 then root n u else (J a).bill n

theorem scan (hu : Width u) (hn : n ≤ 73)
    (start : CoveredBy n (root n u) ((J 0).bill n))
    (next : ∀ a < 6, (J a).Next (J (a+1)) n u a P) :
    Physical.Scan n u P (bills J n u) := by
  refine ⟨if_pos rfl,?_⟩
  intro a ha
  have h := step _ _ hu hn ha (next a ha)
  simp only [bills, Nat.succ_ne_zero,if_false]
  split
  · subst a
    exact Step.before h start
  exact h

#print axioms scan
end Ledger

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
