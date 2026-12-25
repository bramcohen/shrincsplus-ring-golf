import PathLoopStep

/-! §3.4. Traverse a list of prepared path records. The merge
subroutine and the caller loop each occur once. The charge depends on
the length and direction bits and is independent of every HASH answer. -/

namespace Alias29.U2752.PathLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open PathMerge
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 600000

/-- The empty path begins at the exit. The caller enters the loop
itself only for a nonempty path. -/
structure Ready (pc ptr : Word) (j : Nat) (rs : List Row) (x : Node) (s : MachineState) : Prop
    extends Position pc ptr j rs.length x s where
  table : Rows s ptr rs
  indexFits : j < 2^64
  countFits : rs.length < 2^64

def path (j : Nat) (x : Node) : List Row → OracleComp HashSpec Node
  | [] => pure x
  | r :: rs => hQuery (r.pair j x).query >>= fun a => path (j/2) (result a) rs

/-- Nine instructions for each right turn in the low n direction bits. -/
def exchanges (j : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => extra j + exchanges (j/2) n

def cost (j n : Nat) : ExecCost :=
  ⟨44*n + exchanges j n, 176*n + exchanges j n, n, n⟩

def advance (ptr : Word) (n : Nat) := ptr + BitVec.ofNat 64 (40*n)

structure Done (pc ptr : Word) (j n : Nat) (s t : MachineState) (y : Node) : Prop
    extends Position pc (advance ptr n) (j / 2^n) 0 y t, Kept s t

variable {pc ptr : Word} {s t : MachineState} {j n : Nat} {r : Row} {rs : List Row}
  {x y : Node} {im : Image}

theorem Ready.head (h : Ready pc ptr j (r :: rs) x s) :
    Input pc ptr j rs.length r x s :=
  ⟨by simpa [target] using h.here, h.data, h.index, h.count, h.indexFits,
    (show Stored s ptr r ∧ _ from h.table).1, h.node⟩

theorem Ready.tail (h : Ready pc ptr j (r :: rs) x s) (frame : Kept s t)
    (pos : Position pc (ptr+40) (j/2) rs.length y t) :
    Ready pc (ptr+40) (j/2) rs y t := by
  have := h.indexFits
  have := h.countFits
  rw [List.length_cons] at this
  exact ⟨pos, ((show Stored s ptr r ∧ Rows s (ptr+40) rs from h.table).2.keep frame),
    by omega, by omega⟩

theorem Done.prepend {u : MachineState} (h : Done pc (ptr+40) (j/2) n u t y)
    (f : Kept s u) : Done pc ptr j (n+1) s t y := by
  have a : advance ptr (n+1) = advance (ptr+40) n := by
    rw [advance, advance, Nat.mul_succ, Nat.add_comm, BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  have b : j / 2^(n+1) = j/2/2^n := by
    rw [Nat.div_div_eq_div_mul, pow_succ']
  exact ⟨by rw [a, b]; exact h.toPosition, f.trans h.toKept⟩

theorem cost_cons (j n : Nat) :
    cost j (n+1) =
      ExecCost.add ⟨44 + extra j, 176 + extra j, 1, 1⟩ (cost (j/2) n) := by
  simp only [cost, exchanges, ExecCost.add, ExecCost.mk.injEq]
  omega

theorem run (hc : Layout im pc) (h : Ready pc ptr j rs x s) :
    SimRun im s (path j x rs) (cost j rs.length).steps
      (fun t y c => Done pc ptr j rs.length s t y ∧ c = cost j rs.length) := by
  induction rs generalizing s j ptr x with
  | nil =>
    refine (SimRun.of_steps_val x (.refl s)).conseq le_rfl ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    have a : advance ptr 0 = ptr := by rw [advance, Nat.mul_zero, BitVec.add_zero]
    exact ⟨⟨by rw [List.length_nil, a, pow_zero, Nat.div_one]; exact h.toPosition,
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩, rfl⟩
  | cons r rs ih =>
    have first := h.head.step hc h.countFits
    have tail (u a c) (ok : Kept s u ∧ Position pc (ptr+40) (j/2) rs.length (result a) u ∧
        c = ExecCost.mk (44 + extra j) (176 + extra j) 1 1) (_ : c.steps ≤ 44 + extra j) :=
      ih (h.tail ok.1 ok.2.1)
    rw [path, List.length_cons, cost_cons]
    refine (SimRun.bind first tail).conseq le_rfl ?_
    rintro _ _ _ ⟨_,_,_,_,⟨keep,_,rfl⟩,_,⟨out,rfl⟩,_,rfl⟩ _
    exact ⟨out.prepend keep,rfl⟩

theorem ordinary (j n : Nat) : exchanges j n ≤ 9*n := by
  induction n generalizing j with
  | zero => exact le_rfl
  | succ n ih =>
    rw [exchanges]
    have := ih (j/2)
    unfold extra
    split <;> omega

#print axioms run
#print axioms ordinary
end Alias29.U2752.PathLoop
