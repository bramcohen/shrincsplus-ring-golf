import Uniform2754LatePrefixPicked
import Uniform2754LatePrefixWaive
import Uniform2754LatePrefixInduction

/-! At a node the positive completions share a count, a rank
register, and an account for dormant lanes. Only sites needed for
the next exposure are required to be fixed. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
structure Sample (n j : ℕ) where
  x : Ticket
  y : Fin n → Ticket
  tr : Trace n j

def Sample.hit (q : Tariff n j) (t : ℕ) (u : Frame n j) (w : Sample n j) :=
  0 < q w.tr w.x w.y ∧ Frame.holds t u w.x w.y w.tr

def Sample.pick (k : Fin 3) (t : ℕ) (w : Sample n j) :=
  picked k w.x w.y w.tr t

def Sample.legal (k : Fin 3) (w : Sample n j) := Legal k w.x w.y w.tr

structure FixedSites (k : Fin 3) (t : ℕ) (u : Frame n j) (w : Sample n j) : Prop where
  target : ∀ v, u.P v → (Event.path k v).site t = (Event.path k w.x).site t
  last : ∀ v, u.P v → previous v t = previous w.x t
  lane : ∀ i ∈ busy k w.x w.y w.tr t, ∀ v, u.H i v →
    (Event.path k v).site t = (Event.path k (w.y i)).site t

structure LocalFacts (k : Fin 3) (t : ℕ) (u : Frame n j)
    (μ : Fin n → ℕ) (p : ℚ) (D : Finset (Fin n)) (w : Sample n j) : Prop where
  core : Core k w.x w.y w.tr t u.state μ p
  flags : Recorded k w.x w.y w.tr t u.state
  disc : Discounts k w.x w.y w.tr t D
  fixed : FixedSites k t u w
  rest : ∀ i ∉ busy k w.x w.y w.tr t, Dormant k w.x j (u.H i)
    (observed k w.x w.y w.tr t i) (owed k w.x w.y w.tr t D i)
  paid : u.factor = p * ∏ i, (owed k w.x w.y w.tr t D i : ℚ)

structure Same (k : Fin 3) (t : ℕ) (w v : Sample n j) : Prop where
  center : active k w.x w.y w.tr t = active k v.x v.y v.tr t
  dates : observed k w.x w.y w.tr t = observed k v.x v.y v.tr t

structure Stable (k : Fin 3) (q : Tariff n j) (t : ℕ) (u : Frame n j)
    (μ : Fin n → ℕ) (p : ℚ) (D : Finset (Fin n)) : Prop where
  target : Exposed k t u.P
  lanes : ∀ i, Exposed k t (u.H i)
  nn : 0 ≤ p
  localFacts : ∀ w, Sample.hit q t u w → LocalFacts k t u μ p D w
  same : ∀ w v, Sample.hit q t u w → Sample.hit q t u v → Same k t w v

def validFrame (k : Fin 3) (q : Tariff n j) (t : ℕ) (u : Frame n j) :=
  0 ≤ u.factor ∧ ∃ μ p D, Stable k q t u μ p D

variable {t : ℕ} {u : Frame n j} {D : Finset (Fin n)} {p : ℚ} {μ : Fin n → ℕ}
variable {q : Tariff n j} {w v : Sample n j} {i : Fin n}

theorem LocalFacts.resting (z : LocalFacts k t u μ p D w) (hw : w.hit q t u) :
    Prefix.resting k w.x w.y w.tr t :=
  fun i off => ⟨_,_,z.rest i off,hw.2.2.1 i⟩

theorem hits_agree (hw : w.hit q t u) (hv : v.hit q t u) : agrees t w.tr v.tr :=
  fun i lt => (hw.2.2.2 i lt).symm.trans (hv.2.2.2 i lt)

theorem hits_due (hw : w.hit q t u) (hv : v.hit q t u) : due w.tr t = due v.tr t := by
  cases t with
  | zero => rfl
  | succ t =>
    have eq : atTime w.tr t = atTime v.tr t := by
      unfold atTime
      split
      · exact hits_agree hw hv _ (Nat.lt_succ_self _)
      · rfl
    rw [due,due,eq]

theorem Same.busy_eq (e : Same k t w v) (hw : w.hit q t u) (hv : v.hit q t u) :
    busy k w.x w.y w.tr t = busy k v.x v.y v.tr t := by
  have eq : waiting w.tr t = waiting v.tr t := by
    ext i; simp only [due_wait,hits_due hw hv]
  rw [busy,busy,eq,e.center]

#print axioms Same.busy_eq
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
