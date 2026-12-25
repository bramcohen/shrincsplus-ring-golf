import FoldRoundStep
import VerificationChainCounts

/-! Carry the selected packet templates and register state through a
decoded absorbing digit. The caller supplies the selector and loop
control instructions. Their costs are additional to the 21 ordinary
cycles of the round. -/

namespace Alias29.U2752.FoldRound
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open VerifyChains VerifyStages
open Uniform2752.CountScreen (layer unrank newNX)
set_option autoImplicit false

structure Plan where
  address : Address
  index : Nat → Nat
  pairs : Nat → Pair

/-- Initialize only the templates this suffix will use. At the
endpoint x16 is zero or the row base and no template is required. -/
structure Ready (g : Plan) (st stop : Nat) (s : MachineState)
    (row : Option Word := none) : Prop where
  state : ∃ x, ChainState s g.address st (stop-st) x row
  pool : ∀ j, st ≤ j → j < stop →
    Template s (g.index j) g.address.tree (g.pairs (g.index j))

def carried : List Reg :=
  [.x5, .x6, .x7, .x11, .x12, .x13, .x16, .x29, .x30, .x31]

/-- The selector must actually set the pointer, reach the round code
and leave the live state and needed template words intact. -/
structure Selected (im : Image) (g : Plan) (st stop : Nat) (s u : MachineState)
    (row : Option Word := none) : Prop where
  body : CodeAt im u.pc (FoldRound.body row)
  src : u.getReg .x10 = slot (g.index st) 8
  regs : ∀ r ∈ carried, u.getReg r = s.getReg r
  mem : ∀ j, st ≤ j → j < stop → ∀ w ∈ [0, 16, 40, 48, 56, 64],
    u.getMem (slot (g.index j) w) = s.getMem (slot (g.index j) w)

variable {im : Image} {g : Plan} {s u v : MachineState} {st stop : Nat} {y : Node}
  {row : Option Word}

theorem Selected.ready (sel : Selected im g st stop s u row) (hs : Ready g st stop s row) :
    Ready g st stop u row := by
  obtain ⟨x, hx⟩ := hs.state
  constructor
  · refine ⟨x, ?_⟩
    constructor
    · unfold live
      rw [sel.regs _ (by decide), sel.regs _ (by decide), sel.regs _ (by decide)]
      exact hx.node
    all_goals rw [sel.regs _ (by decide)]
    exacts [hx.mode, hx.len, hx.dst, hx.hdr, hx.count, hx.radix, hx.delta]
  · intro j lo hi
    have h := hs.pool j lo hi
    constructor
    all_goals rw [sel.mem j lo hi _ (by decide)]
    exacts [h.bits, h.indexWord, h.left0, h.left1, h.right0, h.right1]

theorem Ready.advance (hs : Ready g st stop u row)
    (fits : ∀ j, g.index j < 10)
    (out : Output u g.address st (stop-(st+1)) (g.index st) y v row) :
    Ready g (st+1) stop v row := by
  obtain ⟨x, hx⟩ := hs.state
  constructor
  · refine ⟨y, ⟨out.node, ?_, ?_, ?_, out.hdr, out.count, ?_, ?_⟩⟩
    all_goals rw [out.regs _ (by decide)]
    exacts [hx.mode, hx.len, hx.dst, hx.radix, hx.delta]
  · intro j lo hi
    exact out.preserve (fits st) (fits j) (hs.pool j (by omega) hi)

/-- Derive the continuing invariant for every possible HASH answer
from the selector alone. No round segment is requested from the caller. -/
theorem Selected.round (sel : Selected im g st stop s u row) (hs : Ready g st stop s row)
    (fits : ∀ j, g.index j < 10) (more : st < stop) (bound : stop < 128) :
    Segment im (fun v => Ready g (st+1) stop v row ∧
      ∃ y, Output u g.address st (stop-(st+1)) (g.index st) y v row) u 1 21 := by
  have hu := sel.ready hs
  obtain ⟨x, hx⟩ := hu.state
  rw [show stop-st = stop-(st+1)+1 by omega] at hx
  have args : Args u g.address st (stop-(st+1)) x (g.index st) (g.pairs (g.index st)) row :=
    ⟨hx, fits st, by omega, hu.pool st le_rfl more, sel.src⟩
  obtain ⟨first, op, mode, valid, query⟩ := prepare sel.body args
  have tail : Segment im (fun v => Ready g (st+1) stop v row ∧
      ∃ y, Output u g.address st (stop-(st+1)) (g.index st) y v row)
      (FoldRound.ready u) ((hashInput (FoldRound.ready u)).blocks + 0) 14 := by
    refine .hash op mode valid ?_
    intro a
    have out := advance args a
    exact .steps (after sel.body args.dst a) (.next ⟨hu.advance fits out, result a, out⟩)
  rw [query] at tail
  exact .steps first tail

/-- `phase` describes the caller's control state. Its proof can use
the PC, frame and counter guarantees at the end of a round. -/
structure Caller (im : Image) (g : Plan) (start len before fee after : Nat) (A B : Boundary)
    (row : Option Word := none) where
  phase : Nat → Boundary
  setup : ∀ s, A s → Segment im (fun u => Ready g start (start+len) u row ∧ phase start u) s 0 before
  select : ∀ j : Fin len, let st := start + j.val
    ∀ s, Ready g st (start+len) s row → phase st s →
      Segment im (fun u => Selected im g st (start+len) s u row ∧
        ∀ v y, Output u g.address st (start+len-(st+1)) (g.index st) y v row → phase (st+1) v)
        s 0 fee
  finish : ∀ s, Ready g (start+len) (start+len) s row → phase (start+len) s → Segment im B s 0 after

variable {start len before fee after : Nat} {A B : Boundary}

def chain (fits : ∀ j, g.index j < 10) (limit : start+len < 128)
    (site : Caller im g start len before fee after A B row) :
    Chain im ⟨before, fee+21, after⟩ start len A B where
  inv k t := Ready g k (start+len) t row ∧ site.phase k t
  enter := site.setup
  round j s hs := by
    refine (site.select j s hs.1 hs.2).bind (b' := 1) (o' := 21) ?_
    rintro u ⟨sel, next⟩
    refine (sel.round hs.1 fits (by omega) limit).bind (b' := 0) (o' := 0) ?_
    rintro v ⟨hv, y, out⟩
    exact .next ⟨hv, next v y out⟩
  leave s hs := site.finish s hs.1 hs.2

/-- Schedule depth counts from the top, while `st` counts upwards.
The nine absorbing positions follow the ordinary prefix. -/
def scheduled (l : Fin 4) (i : Fin 9) (tree leaf : Nat) (pairs : Nat → Pair) : Plan :=
  let w := layer l.val
  ⟨⟨l.val, tree, leaf, w.plain + i.val⟩, fun st => w.schedule i (w.width - 2 - st), pairs⟩

def decoded {l : Fin 4} {r : Nat} (hr : r < newNX l.val) (i : Fin 9)
    (tree leaf : Nat) (pairs : Nat → Pair) (fits : ∀ j, (layer l.val).schedule i j < 10)
    (site : let w := layer l.val
            let d := unrank w r
            let k := Fin.natAdd w.plain i
            Caller im (scheduled l i tree leaf pairs) (w.start d k) (d k) before fee after A B row) :
    let w := layer l.val
    let d := unrank w r
    let k := Fin.natAdd w.plain i
    Chain im ⟨before, fee+21, after⟩ (w.start d k) (d k) A B :=
  chain (fun _ => fits _) (endpoint hr (Fin.natAdd (layer l.val).plain i)).2 site

#print axioms Selected.ready
#print axioms Ready.advance
#print axioms Selected.round
#print axioms chain
#print axioms decoded
end Alias29.U2752.FoldRound
