import HeavyLogBudget2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [Fintype X] [DecidableEq X]

namespace Log
variable {n : ℕ} {L : Type} [Fintype L] [DecidableEq L]

namespace Budget
variable {E : X → X → Prop} {b : X → ℚ} {e : X → X → ℚ} {R A : Finset X}
  {D : Finset (Fin n → L)}
variable (a : Budget E b e R A D)

def entry (i : Fin n) : PrefixRecord (State n L) L X where
  width := a.width
  date := a.date i
  prev := recent a.request i
  unique := fun s => recent_unique _ i s a.inj
  next := put i
  cost s l := if active D i s ∧ l ∉ a.excluded i s then a.full i s l else 0
  allowed := active D i
  excluded := a.excluded i
  deduction := a.deduction i
  exits := a.exits i
  exitCap := a.exitCap i
  base := b (a.request i)
  extra := a.edge i
  hc := fun s l => by split; exact a.full_nn i s l; exact le_rfl
  he := a.edge_nn i
  pos := a.hb _
  hx := a.hx i
  empty := fun s h l => if_neg fun e => h e.1
  forbidden := fun s _ l h => if_neg fun e => e.2 h
  size := by
    rintro _ ⟨f,hf,rfl⟩
    exact a.size i f hf
  total := by
    rintro _ ⟨f,hf,rfl⟩
    exact a.total i f hf
  budget := a.budget i
  bound := fun s hs l hl => by rw [if_pos ⟨hs,hl⟩] <;> exact le_rfl

def process : RecordProcess (State n L) L X E b e R A where
  n := n
  v i := (a.entry i).record
  p := a.p
  stamp := a.stamp
  s := fun _ => none
  t := 0
  order := Log.order a.request a.stamp (fun i => (a.entry i).record) a.time
    (fun _ => rfl) (fun _ => rfl) id _ 0 (by simp)
  cap := Log.prices (fun i => (a.entry i).record)
    (fun i => (a.entry i).record_bound) id _
  base _ := le_rfl
  edge i x := by
    change a.edge i x ≤ e x (a.request i)
    unfold edge
    split
    · exact le_rfl
    exact a.he _ _
  eligible i x h := by
    change a.edge i x ≠ 0 at h
    by_contra ne
    exact h (if_neg ne)

theorem on_path (f : Fin n → L) (hf : f ∈ D) (i : Fin n) :
    (a.process.v i).cost (pre i.val f) (f i) = a.full i (pre i.val f) (f i) :=
  if_pos ⟨⟨f,hf,rfl⟩,a.fits i f hf⟩
end Budget

end Log

#print axioms Log.Budget.on_path
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
