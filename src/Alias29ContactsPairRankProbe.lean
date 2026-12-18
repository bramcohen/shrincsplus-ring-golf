import Alias29ContactsPairVacant
import Alias29ContactsPairProjectedCode
import Alias29Chunk
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 11400

variable (b : ℕ) (t : Quad)
def selected (i j : ℕ) (p : Fin 4) := if i≤p.val ∧ p.val<j then t p else cap b + 1
def spanCount (i j : ℕ) :=
  cnt b (selected b t i j 0) (selected b t i j 1) (selected b t i j 2) (selected b t i j 3)

def readily (j : ℕ) :=
  if j=0 then cap b+1≤t 0 else if j=1 then cap b+1≤t 1 else if j=2 then cap b+1≤t 2
  else if j=3 then cap b+1≤t 3 else True

instance (j : ℕ) : Decidable (readily b t j) := by
  unfold readily;split_ifs <;> infer_instance

theorem readilyEq (a : Atom) : visits b a t ↔ readily b t a.visit := by
  simp only [visits,Fin.forall_fin_succ,Fin.val_zero,Fin.val_succ,readily]
  split_ifs <;> simp_all

theorem oneFast (h : ∀ i,t i≤cap b+1) (r : Choice) : oneCount b r t =
    let a := r.run.atom 1
    if readily b t a.visit then spanCount b t a.lo a.hi else 0 := by
  let a := r.run.atom 1
  have p : ∀ i,restrictTo b a t i ≤ cap b+1 := by
    intro i;unfold restrictTo;split;exact h i;exact le_rfl
  simp only [oneCount,readilyEq]
  rw [←cnt_eq b (restrictTo b (r.run.atom 1) t) p]
  rfl

theorem noSpan : spanCount b t 0 0 = radix b := by
  have z := fullCount b (Choice.plain .dark)
  have y : restrictTo b ((Choice.plain .dark).run.atom 1) (fun _ => cap b+1) =
      (fun _ => cap b+1) := by funext i;simp [restrictTo]
  have v : visits b ((Choice.plain .dark).run.atom 1) (fun _ => cap b+1) := by
    intro i _;exact le_rfl
  rw [oneCount,if_pos v,y] at z
  simpa [spanCount,selected] using (cnt_eq b (fun _ => cap b+1) (fun _ => le_rfl)).trans z
#print axioms oneFast
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
