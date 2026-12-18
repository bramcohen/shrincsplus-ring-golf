import Uniform2754ChainPrefixProofMark
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
open Cut
namespace Single.Prefix.Mixed.Phys
variable {q : ℕ} {u b : ℕ}
theorem reachableBest (u b : ℕ) (x : Bits 4) (i j : Bool) (g : (Fin q) → Status)
    (h : Unique b g) {F G : Local (Fin q)}
    (p : ∀ i j k, Unique (b+1) k → F i j k ≤ G i j k) :
    linear u b x best F i j g ≤ linear u b x best G i j g := by
  unfold linear advanceFee jointSum quoteWord
  apply sum_le_sum
  intro d _
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro l _
  apply sum_le_sum
  intro y _
  apply sum_le_sum
  intro z _
  have o := carryBest h (onlyFour y) (fun t => noIdle (y:=picked y t) (s:=g t)
    (u:=u) (f:=stencil b x) (l:=role l t) (List.get_mem ..))
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (p _ _ _ o) (nonnegAvg _)) (prod_nonneg fun _ _ => costPos ..)


def unfoldTo (u b : ℕ) (x : Coin) (Y : Bill (Fin q)) : ℕ → Local (Fin q)
  | 0 => fun i _ => Y i
  | n+1 => linear u (b-(n+1)) (word x (b-(n+1))) best (unfoldTo u b x Y n)


theorem unfoldPos {Y : Bill (Fin q)} (u b : ℕ) (x : Coin) (h : ∀ i g, 0 ≤ Y i g)
    (n : ℕ) : ∀ i j g, 0 ≤ unfoldTo u b x Y n i j g := by
  induction n with
  | zero => exact fun i _ => h i
  | succ n ih => exact fun i j g => positive _ _ _ _ i j g ih


section
variable {q : ℕ} (u b : ℕ) (U : Coin → Bill (Fin q))

def reserve (n : ℕ) : Local (Fin q) :=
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
    (n : ℕ) (hn : n<b) (i j : Bool) (g : (Fin q) → Status) :
    reserve u b U (n+1) i j g = avg (fun f =>
      linear u (b-(n+1)) f best (reserve u b U n) i j g) := by
  let a : Fin 11 := ⟨b-(n+1),by omega⟩
  rw [reserve,average,swapMean a]
  apply congrArg avg
  funext d
  rw [reserve,←linearMean]
  apply congrArg avg
  funext x
  rw [unfoldTo,forget u b U h x a d n (by unfold a;simp;omega) hb]
  change linear u a.val (word (Function.update x.1 a d,x.2) a.val) best _ i j g = _
  simp only [word,dif_pos a.isLt,Fin.eta,Function.update_self]
  rfl

structure Table (Q : Quotes (Fin q)) : Prop where
  fresh : Fresh b U
  exit : ∀ i j g, Unique b g → avg (fun x => U x i g) ≤ Q b i j g
  step : ∀ c, c<b → ∀ i j g, Unique c g →
      avg (fun f => linear u c f best (Q (c+1)) i j g) ≤ Q c i j g

theorem replayTo (Q : Quotes (Fin q)) (t : Table u b U Q) (hb : b≤11) (n : ℕ) (hn : n≤b)
    (i j : Bool) (g : (Fin q) → Status) (h : Unique (b-n) g) :
    reserve u b U n i j g ≤ Q (b-n) i j g := by
  induction n generalizing i j g with
  | zero => exact t.exit _ _ _ h
  | succ n ih =>
    rw [stepMean u b U t.fresh hb n (by omega)]
    apply le_trans _ (t.step _ (by omega) i j g h)
    apply avgMono
    intro f
    apply reachableBest _ _ _ _ _ _ h
    rw [show b-(n+1)+1=b-n by omega]
    exact ih (by omega)

end
section
variable {q : ℕ} {b : ℕ} {k : Fin 3}
  {z : Core k} {F : Fee (Fin q)} {Y : Bill (Fin q)}
def owner (u b : ℕ) (x : Coin) (Y : Bill (Fin q)) : Quotes (Fin q) :=
  fun c => unfoldTo u b x Y (b-c)


theorem initial (K : Finset (Fin q)) : Unique 0 (rootGroup K) := by
  refine ⟨Cut.initial K,?_⟩
  intro i j _ _ e _
  by_cases a : i ∈ K <;> simp [rootGroup,a,badge] at e
theorem move (u : ℕ) (x : Coin) (Z : Bill (Fin q))
    (h : ∀ i g, Unique b g → Y i g ≤ Z i g)
    (n : ℕ) (hn : n≤b) (i j : Bool) (g : (Fin q) → Status) (h0 : Unique (b-n) g) :
    unfoldTo u b x Y n i j g ≤ unfoldTo u b x Z n i j g := by
  induction n generalizing i j g with
  | zero => exact h _ _ h0
  | succ n ih =>
    rw [unfoldTo,unfoldTo]
    apply reachableBest _ _ _ _ _ _ h0
    rw [show b-(n+1)+1=b-n by omega]
    exact ih (by omega)


end
variable {q : ℕ} {u b : ℕ}
   {U : Coin → Bill (Fin q)} {Q : Quotes (Fin q)}

theorem combineRoot (t : Table u b U Q) (hb : b≤11) :
    avg (fun x => normalized u false (owner u b x (U x))) ≤ normalized u false Q := by
  simp only [normalized,numerator,avgDivide,avgSeries,avgTimes]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro K _
  have q := replayTo u b U Q t hb b le_rfl false false (rootGroup K)
  rw [Nat.sub_self] at q
  exact mul_le_mul_of_nonneg_left (q (initial K)) (by positivity)


variable {k : Fin 3} {z : Core k} {F : Fee (Fin q)} {Y : Bill (Fin q)}

#print axioms combineRoot
end Single.Prefix.Mixed.Phys
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
