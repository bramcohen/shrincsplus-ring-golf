import Uniform2754HighSourceOrbitHalf
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 14000

variable {s : Shape} {k : Fin 3} {y : Ticket} {i n lag : ℕ} {hn : 3 ≤ n} {hi : i<44}

def contacts (o : Owners (tight s (firstFrame k y i) k (i+1)) lag) (x : Bucket 3) :=
  (∀ j : Fin 3,∀ d r,(o.plans j).stop=some (d,r) →
    (Event.path k (x j)).site (i+1+d)=r) ∧
  o.future (fun j => shown k (o.plans j) (x j))

theorem physicalStops (o : Owners (tight s (firstFrame k y i) k (i+1)) lag)
    (x : Bucket 3) (b : Bucket n) (h : 0 < due s k y i hn hi b x)
    (a : contacts o x) : o.holds x := by
  refine ⟨?_,a.2⟩
  intro j
  have p := fixedInitial s k y i hn hi b x h j
  cases l : (o.plans j).stop with
  | none => exact p
  | some z =>
    obtain ⟨d,r⟩ := z
    exact ⟨p,a.1 j d r l⟩

variable (s : Shape) (k : Fin 3) (y : Ticket) (i : ℕ) {n : ℕ} (hn : 3 ≤ n) (hi : i<44)

def marginal (x : Bucket 3) := avg (fun b => due s k y i hn hi b x)

theorem observed (x : Bucket 3) (active : 0 < marginal s k y i hn hi x) :
    ∃ b,0 < due s k y i hn hi b x := by
  by_contra! h
  have z := avgMono (f:=fun b => due s k y i hn hi b x) (g:=fun _ => 0) h
  rw [avgConst] at z
  exact (not_le_of_gt active) z
#print axioms physicalStops
#print axioms observed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
