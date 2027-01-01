import RetainCommon2752

/-! SourceLean2752.md, Removing common content in the exact Walk rows. -/
namespace RetainPacked2752.Content
open RetainBatch2752
set_option autoImplicit false

def content (V : Vec) : Nat → Nat
  | 0 => 0
  | n+1 => (content V n).gcd (V n)

theorem divides (V : Vec) (n j : Nat) (h : j < n) : content V n ∣ V j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [content]
    by_cases e : j = n
    · subst j
      exact Nat.gcd_dvd_right _ _
    · exact Nat.dvd_trans (Nat.gcd_dvd_left _ _) (ih (by omega))

theorem dot_scaled (P V : Vec) (n g : Nat) (h : ∀ j, j < n → g ∣ V j) :
    g * dot P (fun j => V j / g) n = dot P V n := by
  unfold dot
  induction n with
  | zero => exact Nat.mul_zero _
  | succ n ih =>
    rw [add,add,Nat.mul_add,ih (fun j hj => h j (by omega)),
      ← Nat.mul_assoc,Nat.mul_div_cancel' (h n (Nat.lt_succ_self _))]

def emitContent (u b q : Nat) (a : Row) (V : Vec) : Batch Output :=
  if fitsVec V (2^590) (a.n+1) then cachedVec u b q a V
  else
    let g := content V (a.n+1)
    scale g (cachedVec u b q a (fun e => V e / g))

def mergedContent (u b q : Nat) (xs : Batch Output) (ys : Batch Entry) :=
  bundle rowIndex 26 (emitContent u b q)
    (expand (regularGood u b q) xs ++ expand (freshColumns q) ys) ++
    expand (regularRest u b q) xs

def runContent (s : Config) : Nat → Batch Output
  | 0 => []
  | b+1 => if b = 0 then [] else
    radix stateIndex 27 (mergedContent s.u b s.q (runContent s b)
      (scale (Products.multiplier s.u s.q b) (youngList s.u b s.q (mass s (b-1)))))

def scoreContent (s : Config) (ledger : List (List Nat)) (T : Tables) :=
  let F := lastPrice s.u s.q (lanePrice s.q (Products.factored s.q ledger T))
  Products.multiplier s.u s.q 7 * initial s (F true) +
    value (priceAt (F false)) (runContent s 7)

#print axioms divides
#print axioms dot_scaled
end RetainPacked2752.Content
