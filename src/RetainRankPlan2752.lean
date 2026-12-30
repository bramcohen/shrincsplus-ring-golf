import WarmCoverage2752

namespace RetainRankPlan2752
open WarmDemand2752 WarmMemo2752 WarmSweep2752 WarmAction2752 WarmCoverage2752
set_option autoImplicit false

def push (todo r d : Nat) :=
  if r = 0 then todo else
    let shift := 6*(r-1)
    let old := (todo >>> shift) % 64
    todo + ((d+1-old) <<< shift)

def visit (h : Level) (ts : List Level) : Nat → Nat → Nat → Nat → Nat → (Nat × Nat) × Nat
  | 0, _, below, size, code => ((size,code),below)
  | fuel+1, todo, below, size, code =>
    if todo = 0 then ((size,code),below) else
      let i := todo.log2 / 6
      let r := i+1
      let shift := 6*i
      let d := (todo >>> shift)-1
      let rest := todo % (1 <<< shift)
      if terminal (h::ts) r || !possible (h::ts) d r then
        visit h ts fuel rest below size code
      else
        let next := (code <<< 14) + (i+512*d)
        if h.policy.testBit (index r) then
          let cur := (h::ts).foldl (fun a f => push a (r-f.v) (d-1)) rest
          visit h ts fuel cur below (size+1) next
        else
          let pending := (times r h.v d).foldl (fun a j => push a (r-j*h.v) (d-j)) below
          visit h ts fuel rest pending (size+1) next

def levels : List Level → Nat → Plan
  | [], _ => []
  | h::ts, todo =>
    let z := visit h ts 512 todo 0 0 0
    z.1 :: levels ts z.2

def hint (D r : Nat) (fs : List Level) :=
  if D ≤ 31 ∧ r ≤ 512 then levels fs (push 0 r D) else []

theorem length_levels (fs : List Level) (todo : Nat) :
    (levels fs todo).length = fs.length := by
  induction fs generalizing todo with
  | nil => rfl
  | cons h ts ih => simp only [levels, List.length_cons, ih]

def checked (D r : Nat) (fs : List Level) (fallback : Plan) :=
  let p := hint D r fs
  if sufficient D fs p r then p else fallback

theorem checked_ok (D r : Nat) (fs : List Level) (fallback : Plan)
    (h : sufficient D fs fallback r = true) :
    sufficient D fs (checked D r fs fallback) r = true := by
  simp only [checked]
  split
  · assumption
  · exact h

end RetainRankPlan2752
