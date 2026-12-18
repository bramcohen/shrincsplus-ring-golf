import RootOfferBuild
namespace Short2755.Primary.Grid.Join.CoverageSplit.RootInput.Offer
open ShrincsGolfCandidate.CodeW Placement.Decode
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 8500
set_option Elab.async false
attribute [local irreducible] tops opening unpack acceptSplit Scan.gate

structure Pos where
  lf0 : ℕ
  lf1 : ℕ
  lf2 : ℕ
  lf3 : ℕ

def weighted (n v : ℕ) := if v < 5*n then v/5 else n+(v-5*n)/6

def position (l : Location) : Pos :=
  let high := l.val / 5265
  let low := l.val % 5265
  ⟨high % 512, weighted 960 (high/2^18%128+128*(low%39)),
    high/512%512, weighted 312 (high/2^25+16*(low/39))⟩

def owners (p : Pos) := (if p.lf1 < 960 then 16 else 32) * (if p.lf3 < 312 then 1 else 2)

abbrev Word := List ℕ
-- Fixed seed, top tree, oracle and other public inputs. Search may inspect
-- all owner roots. Upper layers get the previous accepted word in order.
structure Frozen where
  table : Pos → Table
  carry : ℕ → Residue
  offer : Pos → List Pair → Option Word
  upper : Pos → Fin 3 → Word → Option Word

def atCode (k : ℕ) : Option Word → Except ℕ Word
  | some w => .ok w
  | none => .error k

def search (F : Frozen) (p : Pos) (roots : List Pair) : Except ℕ Word := do
  let w0 ← atCode 0 (F.offer p roots)
  let w1 ← atCode 1 (F.upper p 0 w0)
  let w2 ← atCode 2 (F.upper p 1 w1)
  atCode 3 (F.upper p 2 w2)

def attempt (F : Frozen) (p : Pos) (c : Choice) : Except ℕ (Word × N × List N) :=
  match search F p (tops (F.table p) (owners p) c) with
  | .error k => .error k
  | .ok w => .ok (w,opening (F.table p) (owners p) c)

def status {A : Type} : Except ℕ A → Option ℕ
  | .error k => some k
  | .ok _ => none

def failure (F : Frozen) (p : Pos) :=
  status (search F p (tops (F.table p) (owners p) default))

theorem eval_attempt (F : Frozen) (p : Pos) (c : Choice) :
    status (attempt F p c) = failure F p := by
  unfold attempt failure
  rw [tops_eq _ _ c default]
  cases search F p (tops (F.table p) (owners p) default) <;> rfl

structure State where
  history : List Pos := []
  rej : ℕ := 0
  bad3 : List ℕ := []
  bad2 : List (ℕ × ℕ) := []

def skip (s : State) (p : Pos) :=
  decide (25 < s.rej) || s.bad3.contains p.lf3 || s.bad2.contains (p.lf3,p.lf2)

def mark (s : State) (p : Pos) (k : ℕ) : State :=
  { s with rej := if k > 3 then 26 else s.rej+1
           bad3 := if k = 3 then p.lf3 :: s.bad3 else s.bad3
           bad2 := if k = 2 then (p.lf3,p.lf2) :: s.bad2 else s.bad2 }

def commit (s : State) (l : Location) : State := { history := position l :: s.history }

def decode (F : Frozen) (d : Digest) : Option Accepted :=
  if h : ∃ a, Scan.gate (fun l => F.carry (position l).lf3) a = d then some h.choose else none

-- Direct evaluator for the state and draw observation. Its attempt sees the
-- actual packet and may return payload-dependent openings.
def ok (F : Frozen) (s : State) (l : Location) (x : Draw) :=
  !(skip s (position l)) &&
    (status (attempt F (position l) (unpack (owners (position l)) x))).isNone

def failedAt (F : Frozen) (s : State) (x : Option Accepted) : State :=
  match x with
  | none => s
  | some a =>
    let t := acceptSplit a
    let p := position t.1
    if skip s p then s else
    match status (attempt F p (unpack (owners p) t.2)) with
    | some k => mark s p k
    | none => s

def failed (F : Frozen) (s : State) (d : Digest) : State :=
  failedAt F s (decode F d)

def plan (F : Frozen) : Scan.Plan State where
  carry _ l := F.carry (position l).lf3
  keep s l := !(skip s (position l)) && (failure F (position l)).isNone
  next := failed F

section
variable {S A L X D : Type}
def inspect (e : A ↪ D) (label : A ≃ L × X) (k : L → X → Bool) (d : D) :=
  if h : ∃ a, e a = d then
    if k (label h.choose).1 (label h.choose).2 then some h.choose else none
  else none

theorem inspect_eq (e : A ↪ D) (label : A ≃ L × X) (k : L → X → Bool) (b : L → Bool)
    (h : ∀ l x, k l x = b l) (d : D) :
    inspect e label k d = Scan.decideAt e label b d := by
  simp only [inspect, Scan.decideAt, h]

def loop (pick : S → D → Option A) (label : A ≃ L × X)
    (advance : S → D → S) (g : S → L → X → ℚ) :
    (n : ℕ) → S → (Fin n → D) → ℚ
  | 0, _, _ => 0
  | n+1, s, ts =>
    match pick s (ts 0) with
    | some a => g s (label a).1 (label a).2
    | none => loop pick label advance g n (advance s (ts 0)) (fun i => ts i.succ)

theorem loop_eq (e : S → A ↪ D) (label : A ≃ L × X)
    (advance : S → D → S) (g : S → L → X → ℚ)
    (test : S → L → Bool) (pick : S → D → Option A)
    (h : ∀ s d, pick s d = Scan.decideAt (e s) label (test s) d)
    (n : ℕ) (s : S) (ts : Fin n → D) :
    loop pick label advance g n s ts = Scan.Arbitrary.run e label test advance g n s ts := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [loop, Scan.Arbitrary.run, Scan.Arbitrary.pick, ← h]
    cases pick s (ts 0) with
    | none => exact ih _ _
    | some a => rfl
end

def pick (F : Frozen) (s : State) :=
  inspect (Scan.gate ((plan F).carry s)) acceptSplit (ok F s)

theorem reduce (F : Frozen) (s : State) (d : Digest) :
    pick F s d = Scan.decideAt (Scan.gate ((plan F).carry s)) acceptSplit ((plan F).keep s) d := by
  apply inspect_eq
  intro l x
  unfold ok
  rw [eval_attempt]
  rfl

def first (F : Frozen) (g : State → Draw → ℚ) :=
  loop (pick F) acceptSplit (plan F).next (fun s l => g (commit s l))

theorem scan_eq (F : Frozen) (g : State → Draw → ℚ) (n : ℕ) (s : State) (ts : Fin n → Digest) :
    first F g n s ts = Scan.run (plan F) (fun st l => g (commit st l)) n s ts :=
  loop_eq (fun t => Scan.gate ((plan F).carry t)) acceptSplit (plan F).next
    (fun st l => g (commit st l)) (plan F).keep (pick F) (reduce F) n s ts

#print axioms eval_attempt
#print axioms scan_eq
end
end Short2755.Primary.Grid.Join.CoverageSplit.RootInput.Offer
