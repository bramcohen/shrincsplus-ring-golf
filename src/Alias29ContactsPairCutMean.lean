import Alias29ContactsPairCutSweep
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Cut
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 9000
variable {H : Type} [Fintype H] [DecidableEq H] (u b : ℕ) (U : Coin → Bill H)

def reserve (n : ℕ) : Local H :=
  average (fun x : Coin => unfoldTo u b x (U x) n)

def Fresh :=
  ∀ i : Fin 11, i.val<b → ∀ x : Coin, ∀ f : Bits 4,
    U (Function.update x.1 i f,x.2) = U x

theorem forget (h : Fresh b U) (x : Coin) (i : Fin 11) (f : Bits 4) (n : ℕ) (l : i.val+n<b)
    (hb : b≤11) :
    unfoldTo u b (Function.update x.1 i f,x.2) (U (Function.update x.1 i f,x.2)) n =
      unfoldTo u b x (U x) n := by
  induction n with
  | zero => rw [h i (by omega) x f];rfl
  | succ n ih =>
    have v : b-(n+1)<11 := by omega
    have e : (⟨b-(n+1),v⟩:Fin 11)≠i := by
      intro j;have := congrArg Fin.val j;simp at this;omega
    rw [unfoldTo,unfoldTo,ih (by omega)]
    simp only [word,dif_pos v,Function.update_of_ne e]

theorem stepMean (h : Fresh b U) (hb : b≤11)
    (n : ℕ) (hn : n<b) (i j : Bool) (g : H → Status) :
    reserve u b U (n+1) i j g = avg (fun f =>
      linear u (b-(n+1)) f defer (reserve u b U n) i j g) := by
  let a : Fin 11 := ⟨b-(n+1),by omega⟩
  rw [reserve,average,swapMean a]
  apply congrArg avg
  funext d
  rw [reserve,←linearMean]
  apply congrArg avg
  funext x
  rw [unfoldTo,forget u b U h x a d n (by unfold a;simp;omega) hb]
  change linear u a.val (word (Function.update x.1 a d,x.2) a.val) defer _ i j g = _
  simp only [word,dif_pos a.isLt,Fin.eta,Function.update_self]
  rfl

structure Table (Q : Quotes H) : Prop where
  fresh : Fresh b U
  exit : ∀ i j g, Restrict b g → avg (fun x => U x i g) ≤ Q b i j g
  step : ∀ c, c<b → ∀ i j g, Restrict c g →
      avg (fun f => linear u c f defer (Q (c+1)) i j g) ≤ Q c i j g

theorem replayTo (Q : Quotes H) (t : Table u b U Q) (hb : b≤11) (n : ℕ) (hn : n≤b)
    (i j : Bool) (g : H → Status) (h : Restrict (b-n) g) :
    reserve u b U n i j g ≤ Q (b-n) i j g := by
  induction n generalizing i j g with
  | zero => exact t.exit _ _ _ h
  | succ n ih =>
    rw [stepMean u b U t.fresh hb n (by omega)]
    apply le_trans _ (t.step _ (by omega) i j g h)
    apply avgMono
    intro f
    apply reachable _ _ _ _ _ _ h
    rw [show b-(n+1)+1=b-n by omega]
    exact ih (by omega)
#print axioms replayTo
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Cut
