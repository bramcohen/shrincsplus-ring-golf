import Uniform2754HighSourceOrderedEventOrdEarlyMasks

/-! Check each unit guard by testing the unflagged case and one case
per possible selected occurrence. Nonterminal unflagged occurrences
are unconstrained. A direct occurrence takes priority if present. -/
namespace Uniform2754.EarlyReplay.Skeleton
open Table

abbrev Addr := Nat × List Bool

def group (fs : List Frame) (t x : Nat) : List Addr :=
  (fs.filter fun f => f.date == t && f.site == x).map fun f => (f.arm,f.path)

def permitted (ds : List Addr) (a : Addr) :=
  a.2.isEmpty || !(ds.any fun d => d.2.isEmpty)

def chosen (d : Option Addr) (a : Addr) := d == some a

def wild (t : Nat) (d : Option Addr) := t != 13 && d.isNone

def maskAt (ds : List Addr) (t x : Nat) (d : Option Addr) : Option Label → Mask
  | none => .binary
  | some (.state _ _) => .any
  | some (.flag i y) => if t == i && x == y then .fixed d.isSome else .binary
  | some (.node i p) =>
    if !wild t d && ds.contains (i,p) then .fixed (chosen d (i,p)) else .binary
  | some (.carry as) =>
    if !wild t d && as.all ds.contains then .fixed (as.any (chosen d)) else .binary

def guardCheck (s : Nat) (fs : List Frame) (xs : List Label) (t x : Nat) (g : Guard) :=
  let ds := group fs t x
  let test := fun d => Mask.safe s (fun i => maskAt ds t x d xs[i]?) (g.factor s)
  (11 ≤ t && t ≤ 13 && x < 2049) &&
    test none && ds.all (fun a => !permitted ds a || test (some a))

def checkAll (s : Nat) (fs : List Frame) (xs : List Label) :
    List (Nat × Nat) → List Guard → Bool
  | [], [] => true
  | (t,x)::ts, g::gs => guardCheck s fs xs t x g && checkAll s fs xs ts gs
  | _, _ => false

def guards (s : Nat) (b : Bits) (xs : List Label) (ts : List (Nat × Nat)) (r : Receipt) :=
  checkAll s (frames b) xs ts r.tests

theorem guard_read {s t x : Nat} {fs : List Frame} {xs : List Label} {g : Guard}
    {u : Env} (h : guardCheck s fs xs t x g)
    (hm : 11 ≤ t → t ≤ 13 → x < 2049 →
      ∃ d : Option Addr, (∀ a, d = some a → a ∈ group fs t x ∧ permitted (group fs t x) a) ∧
        ∀ i, (maskAt (group fs t x) t x d xs[i]?).allows (u i)) :
    read u (g.factor s) = s := by
  simp only [guardCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hl,hu⟩,hx⟩,h0⟩,hs⟩ := h
  obtain ⟨d,hd,hw⟩ := hm hl hu hx
  apply Mask.read_safe hw
  cases d with
  | none => exact h0
  | some a =>
    obtain ⟨ha,hp⟩ := hd a rfl
    have hg := List.all_eq_true.mp hs a ha
    simpa [hp] using hg

#print axioms guard_read
end Uniform2754.EarlyReplay.Skeleton
