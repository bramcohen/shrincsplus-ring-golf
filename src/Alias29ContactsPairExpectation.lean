import Alias29ContactsPairSim
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Finset Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 9800

variable {H : Type} [Fintype H] [DecidableEq H]
variable (u : ℕ) (mark : Marks H) (T : Bool → Local H)
def expected (n : ℕ) : Local H := average (fun x => cascade u mark T x n)

theorem expectedZero : expected u mark T 0 = average T := by
  funext i j g
  simp only [expected,average,cascade,avgProd (A:=Changes) (B:=Bool),avgConst]

theorem swapMean (i : Fin 11) (f : Coin → ℚ) :
    avg f = avg (fun d => avg (fun x : Coin => f (Function.update x.1 i d,x.2))) := by
  have e := avgCongr (swap i) (fun x => f x.2)
  rw [avgProd (A:=Bits 4) (B:=Coin),avgProd (A:=Bits 4) (B:=Coin)] at e
  change avg (fun _ : Bits 4 => avg f) = _ at e
  rw [avgConst] at e
  exact e

theorem expectedSucc (n : ℕ) (hn : n<11) (i j : Bool) (g : H → Status) :
    expected u mark T (n+1) i j g = avg (fun f =>
      linear u (11-(n+1)) f mark (expected u mark T n) i j g) := by
  let a : Fin 11 := ⟨11-(n+1),by omega⟩
  rw [expected,average,swapMean a]
  apply congrArg avg
  funext d
  rw [expected,←linearMean]
  apply congrArg avg
  funext x
  rw [cascade,independent u mark T x a d n (by unfold a;simp;omega)]
  change linear u a.val (word (Function.update x.1 a d,x.2) a.val) mark _ i j g = _
  simp only [word,dif_pos a.isLt,Fin.eta,Function.update_self]
  rfl

theorem averaged (Q : Quotes H)
    (zero : ∀ i j g, average T i j g ≤ Q 11 i j g)
    (step : ∀ b, b<11 → ∀ i j g,
      avg (fun f => linear u b f mark (Q (b+1)) i j g) ≤ Q b i j g)
    (n : ℕ) (hn : n≤11) (i j : Bool) (g : H → Status) :
    expected u mark T n i j g ≤ Q (11-n) i j g := by
  induction n generalizing i j g with
  | zero => rw [expectedZero];exact zero _ _ _
  | succ n ih =>
    rw [expectedSucc u mark T n (by omega)]
    apply le_trans _ (step _ (by omega) i j g)
    apply avgMono
    intro f
    apply increase
    rw [show 11-(n+1)+1=11-n by omega]
    exact ih (by omega)

#print axioms averaged
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
