import Uniform2754ChainWarmProofTraceStreamSupport
import Mathlib.Tactic.Eval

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

def b90Step (acc : Nat × List Nat) (c : Char) : Nat × List Nat :=
  let n := c.toNat
  if n == 126 then (0, acc.1 :: acc.2)
  else
    let d := if n < 45 then n - 35 else if n < 92 then n - 36 else n - 37
    (acc.1 * 89 + d, acc.2)

def b90List (s : String) : List Nat :=
  let r := s.foldl b90Step (0, [])
  (r.1 :: r.2).reverse

theorem stepSaved {s : Setup} {n : Nat} {w : Occupancy} {debt : Nat → Nat}
    (cached : Bank) {fine : List Nat} (closed spent : List Nat)
    (h : Saved s n w debt)
    (hf : (List.range (s.q + 1)).map (gross (eligible w) s.q) = fine)
    (hq : 9 ≤ s.q)
    (hrows : (List.range (s.q + 1)).all (part s n w cached) = true)
    (hc : (List.range (s.q + 1)).map
      (gross (reject (clip s.late (patch s.q (s.rank n w) cached))
        (patch s.q (s.rank n w) cached)) s.q) = closed)
    (ht : (List.range (s.q + 1)).map
      (pin s n w (patch s.q (s.rank n w) cached) debt fine closed) = spent) :
    Saved s (n + 1) (clip s.late (patch s.q (s.rank n w) cached))
      (cache (pin s n w (patch s.q (s.rank n w) cached) debt fine closed) s.q spent) :=
  pinned (advance h hq hrows) hf hc ht

abbrev nextW (s : Setup) (n : Nat) (w : Occupancy) (c : Bank) : Occupancy :=
  clip s.late (patch s.q (s.rank n w) c)

abbrev nextD (s : Setup) (n : Nat) (w : Occupancy) (c : Bank)
    (debt : Nat → Nat) (fine closed spent : List Nat) : Nat → Nat :=
  cache (pin s n w (patch s.q (s.rank n w) c) debt fine closed) s.q spent

theorem mkH (s : Setup) (n : Nat) (w : Occupancy) (c : Bank)
    (debt : Nat → Nat) (fine closed spent : List Nat)
    (h : Saved s n w debt)
    (hf : (List.range (s.q + 1)).map (gross (eligible w) s.q) = fine := by decide +kernel)
    (hq : 9 ≤ s.q := by decide)
    (hrows : (List.range (s.q + 1)).all (part s n w c) = true := by decide +kernel)
    (hc : (List.range (s.q + 1)).map
      (gross (reject (clip s.late (patch s.q (s.rank n w) c))
        (patch s.q (s.rank n w) c)) s.q) = closed := by decide +kernel)
    (ht : (List.range (s.q + 1)).map
      (pin s n w (patch s.q (s.rank n w) c) debt fine closed) = spent := by decide +kernel) :
    Saved s (n + 1) (nextW s n w c) (nextD s n w c debt fine closed spent) :=
  stepSaved c closed spent h hf hq hrows hc ht

#print axioms stepSaved
