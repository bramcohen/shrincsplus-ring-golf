import PathLoopRun

/-! §3.4. Cost bounds without fixing the HASH answers. Each group
can use the same 53-word program. The top operations, setup and
record preparation are separate. -/

namespace Alias29.U2752.PathLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open PathMerge
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 600000

open VerifyStages PathSlots

variable {s : MachineState} {pc ptr : Word} {r : Row} {j n : Nat} {x : Node}
  {im : Image} {rs : List Row}

theorem Input.segment (h : Input pc ptr j n r x s) (hc : Layout im pc) (small : n+1 < 2^64) :
    Segment im (fun t => Kept s t ∧ ∃ y, Position pc (ptr+40) (j/2) n y t)
      s 1 (46 + PathLoop.extra j) := by
  obtain ⟨u, pre, hp, next, site⟩ := h.prepare hc
  rw [show 46 + PathLoop.extra j = 12 + PathLoop.extra j + (32 + (2 + 0)) by omega]
  refine .steps pre (site.segment.bind (b' := 0) (o' := 2+0) ?_)
  rintro v ⟨a,out⟩
  obtain ⟨t,run,f,pos⟩ := finish hc hp next out small
  exact .steps run (.next ⟨f,_,pos⟩)

/-- Retain the initial memory frame, resulting node, final row pointer
and unconsumed direction bits at the exit. -/
theorem segment (hc : Layout im pc) (h : Ready pc ptr j rs x s) :
    Segment im (fun t => ∃ y, Done pc ptr j rs.length s t y)
      s rs.length (46*rs.length + exchanges j rs.length) := by
  induction rs generalizing s j ptr x with
  | nil =>
    have a : advance ptr 0 = ptr := by rw [advance, Nat.mul_zero, BitVec.add_zero]
    exact .next ⟨x, ⟨by rw [List.length_nil, a, pow_zero, Nat.div_one]; exact h.toPosition,
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩⟩
  | cons r rs ih =>
    have pre := h.head.segment hc h.countFits
    have cost : 46*(r::rs).length + exchanges j (r::rs).length =
        46 + PathLoop.extra j + (46*rs.length + exchanges (j/2) rs.length) := by
      rw [List.length_cons, exchanges]
      omega
    rw [cost, List.length_cons]
    refine .weaken (pre.bind (b' := rs.length) (o' := 46*rs.length + exchanges (j/2) rs.length)
      ?_) (by omega) le_rfl
    rintro t ⟨f,y,hy⟩
    have tail := ih (h.tail f hy)
    refine .weaken (tail.bind (b' := 0) (o' := 0) ?_) le_rfl le_rfl
    rintro u ⟨z,out⟩
    exact .next ⟨z,out.prepend f⟩

/-- A uniform budget even if the direction bits or the initial node
depend on the message, signature or earlier HASH answers. -/
def stage {A B : Boundary} {a b : Fin 2} {g : Fin 5} {limit : Nat}
    (hc : Layout im pc) (allow : count a b g + PathSlots.extra g = limit)
    (start : ∀ s, A s → ∃ ptr j, ∃ (rs : List Row) (x : Node),
      rs.length = count a b g ∧ Ready pc ptr j rs x s)
    (after : Boundary)
    (next : ∀ s, A s → ∀ ptr j (rs : List Row) (x : Node), rs.length = count a b g →
      Ready pc ptr j rs x s → ∀ t y, Done pc ptr j rs.length s t y → after t)
    (tail : Stage im after B (PathSlots.extra g)) :
    Stage im A B limit where
  blocks := count a b g + tail.blocks
  ordinary := 55 * count a b g + tail.ordinary
  fits := (Nat.add_le_add_left tail.fits _).trans_eq allow
  run s hs := by
    obtain ⟨ptr,j,rs,x,len,h⟩ := start s hs
    have path := segment hc h
    refine .weaken (path.bind (b' := tail.blocks) (o' := tail.ordinary) ?_)
      (by rw [len]) (by have := ordinary j rs.length; omega)
    rintro t ⟨y,done⟩
    exact tail.run t (next s hs ptr j rs x len h t y done)

/-- The five groups together always use 36 calls. The direction-
independent envelope allows an exchange at every one. -/
theorem total : ∀ a b : Fin 2,
    (∑ g : Fin 5, count a b g) = 36 ∧
    (∑ g : Fin 5, 55 * count a b g) = 1980 ∧
    (∑ g : Fin 5, 185 * count a b g) = 6660 := by decide +kernel

#print axioms segment
#print axioms stage
#print axioms total
end Alias29.U2752.PathLoop
