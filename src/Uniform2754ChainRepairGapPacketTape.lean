import Init
/-! Straight-line arithmetic on batches of packed instructions. Inputs and
outputs are the live registers across a cut through the trail graph. -/
namespace Uniform2754.Packet.Tape
variable {α β : Type}

abbrev Rows (α : Type) := List (List (List α))

def push (v : α) : Rows α → Rows α
  | [] => [[[v]]]
  | []::t => [[v]]::t
  | (a::b)::t =>
    if a.length < 16 then ((v::a)::b)::t else
    if b.length < 15 then ([v]::a::b)::t else [[v]]::(a::b)::t

def takeAt (z : α) : List α → Nat → α
  | [], _ => z
  | a::_, 0 => a
  | _::b, n+1 => takeAt z b n

def read (z : α) (m : Rows α) (i : Nat) :=
  takeAt z (takeAt [] (takeAt [] m (i/256)) (i/16%16)) (i%16)

structure Ops (α : Type) where
  zero : α
  one : α
  step : α → α → Nat → α

def batch (o : Ops α) : Nat → Nat → Rows α → Rows α
  | 0, _, m => m
  | k+1, code, m =>
    let p := code % 65536
    let q := (code >>> 16) % 65536
    let j := (code >>> 32) % 16
    batch o k (code >>> 36)
      (push (o.step (if p=0 then o.zero else read o.zero m (p-1))
        (if q=0 then o.one else read o.zero m (q-1)) j) m)

structure Cut where
  blocks : List (Nat × Nat)
  outputs : List Nat

def run (o : Ops α) (c : Cut) (xs : List α) : List α :=
  let seed := xs.foldl (fun m v => push v m) []
  let data := c.blocks.foldl (fun m z => batch o z.1 z.2 m) seed
  c.outputs.map (read o.zero data)

end Uniform2754.Packet.Tape
