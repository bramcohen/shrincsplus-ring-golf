import Mathlib.Tactic.IntervalCases
import Uniform2754ChainWarmProofTraceStreamSupport

namespace WarmCore.Intake.Light.Stream
open Token
set_option exponentiation.threshold 65536

def cache (f : Nat → Nat) (q : Nat) (v : List Nat) (k : Nat) :=
  if k≤q then v.getD k 0 else f k

theorem cacheEq {f : Nat → Nat} {q : Nat} {v : List Nat}
    (h : (List.range (q+1)).map f = v) : cache f q v = f := by
  subst v
  funext k
  unfold cache
  split
  · rename_i hk
    simp [List.getD,List.getElem?_map,List.getElem?_range (Nat.lt_succ_of_le hk)]
  rfl

def pin (s : Setup) (n : Nat) (w : Occupancy) (r : Bank)
    (debt : Nat → Nat) (fine closed : List Nat) (k : Nat) :=
  cache (gross (reject (clip s.late r) r) s.q) s.q closed k +
    (up (projection s.q 26 (s.stage n) debt k) (2^500) 1 +
    up (spill s.q (s.stage n) (cache (gross (eligible w) s.q) s.q fine) k) (2^500) 1)

theorem pinned {s : Setup} {n : Nat} {w : Occupancy} {r : Bank} {debt : Nat → Nat}
    {fine closed spent : List Nat}
    (h : Saved s (n+1) (clip s.late r) (nextLoss s n w r debt))
    (hf : (List.range (s.q+1)).map (gross (eligible w) s.q) = fine)
    (hc : (List.range (s.q+1)).map (gross (reject (clip s.late r) r) s.q) = closed)
    (ht : (List.range (s.q+1)).map (pin s n w r debt fine closed) = spent) :
    Saved s (n+1) (clip s.late r) (cache (pin s n w r debt fine closed) s.q spent) := by
  rw [cacheEq ht]
  have eq : pin s n w r debt fine closed = nextLoss s n w r debt := by
    funext k
    unfold pin
    rw [cacheEq hf,cacheEq hc]
    rfl
  rw [eq]
  exact h

theorem initial {s : Setup} {spent : List Nat}
    (h : (List.range (s.q+1)).map (s.old 0) = spent) :
    Saved s 0 (s.state 0) (cache (s.old 0) s.q spent) := by
  rw [cacheEq h]
  exact beginAt s

theorem mapEq {f : Nat → Nat} {v : List Nat} {q : Nat}
    (hn : v.length = q+1)
    (h : ∀ k ≤ q, f k = v.getD k 0) : (List.range (q+1)).map f = v := by
  apply List.ext_getElem
  · simp [hn]
  intro i hi hv
  have hi' : i < q+1 := by simpa using hi
  simpa [List.getD,List.getElem?_eq_getElem hv] using h i (by omega)

#print axioms pinned
#print axioms mapEq
