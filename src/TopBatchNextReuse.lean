import TopBatchNextData

/-! The two writes at use extend the current prefix without changing
any earlier pointer or its TWIN field. The stop test is an exact
capacity test, including the final available entry. -/

namespace Alias29.U2752.TopBatch.Next
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1100000

variable {g : Layout} {s t u : MachineState} {i j k : Nat} {xs : Items}

theorem Control.frameSpan (c : Control g s) : TopCombine.span (s.getReg .x4) 64 := by
  have := g.frame.2.2
  have := g.children.2
  have := g.slots.2
  have := g.array.2
  rw [c.frame, TopCombine.span, small (by omega)]
  exact ⟨g.frame.2.1,by unfold MEMORY_BYTES; omega⟩

theorem Control.kidsSpan (c : Control g s) : TopCombine.span (s.getReg .x28) 128 := by
  have := g.children.2
  have := g.slots.2
  have := g.array.2
  rw [c.kids, TopCombine.span, small (by omega)]
  exact ⟨g.children.1,by unfold MEMORY_BYTES; omega⟩

theorem Ready.position (h : Ready g s xs) : TopCombine.used s = w (g.pos xs) := by
  rw [TopCombine.used,h.ctl.frame, show w g.f + 52 = w (g.f+52) from bv_ofNat_add _ _,
    word_read,h.used]

theorem Cursor.valid (h : Cursor g s xs i j) : Valid (g.pos xs) := by
  have := h.room
  obtain ⟨al,max⟩ := g.array
  unfold Layout.pos Valid
  constructor <;> omega

theorem Cursor.writable (h : Cursor g s xs i j) : TopCombine.Room s := by
  have := g.frame.2.2
  have := g.children.2
  have := g.slots.2
  obtain ⟨al,max⟩ := h.valid
  have lo : g.d ≤ g.pos xs := Nat.le_add_right _ _
  refine ⟨h.ready.ctl.frameSpan,?_,?_⟩
  · rw [h.ready.position,TopCombine.span,small (by omega),MEMORY_BYTES]; exact h.valid
  · rw [h.ready.position,h.ready.ctl.frame,small (by omega),small (by omega)]
    omega

theorem Cursor.remaining (h : Cursor g s xs i j) :
    TopCombine.moreSpace s = true ↔ xs.length+1 < g.cap := by
  have max := h.valid.2
  have := g.array.2
  rw [TopCombine.moreSpace,h.ready.position,TopCombine.stop,h.ready.ctl.frame,
    show w (g.pos xs) + 4 = w (g.pos xs+4) from bv_ofNat_add _ _,
    show w g.f + 56 = w (g.f+56) from bv_ofNat_add _ _,
    word_read,h.ready.data.stop,BitVec.ult,small (by omega),small (by omega),decide_eq_true_eq]
  unfold Layout.pos
  omega

theorem Cursor.advance (h : Cursor g s xs i j)
    (regs : RegsPreserved [.x8,.x9,.x13] s t) (mem : t.mem = s.mem) :
    Cursor g t xs i j :=
  ⟨h.ready.move (fun q ne => regs q (fun e => ne
    ((by decide : ∀ x ∈ [Reg.x8,.x9,.x13], x ∈ clob) _ e))) mem,
    h.room,h.row,h.col,(regs _ (by decide)).trans h.left,(regs _ (by decide)).trans h.right⟩

private theorem trunc (x : Nat) : (w x).truncate 32 = BitVec.ofNat 32 x := by
  apply BitVec.eq_of_toNat_eq
  simp [w]

def extend (g : Layout) (s : MachineState) (xs : Items) (k : Nat) :=
  xs ++ singleton s g.a k

@[simp] theorem extend_length (g : Layout) (s : MachineState) (xs : Items) (k : Nat) :
    (extend g s xs k).length = xs.length + 1 := by simp [extend,singleton]

theorem appended (h : Cursor g s xs i j) (start : s.getReg .x8 = w g.a)
    (hk : k < g.r) (regs : RegsPreserved [.x8,.x9,.x13] s t)
    (saved : TopCombine.Saved s t (TopCombine.slot s k)) :
    Ready g t (extend g s xs k) := by
  obtain ⟨_,al,sep⟩ := g.frame
  have kids := g.children.2
  obtain ⟨align,slots⟩ := g.slots
  have lo : g.d ≤ g.pos xs := Nat.le_add_right _ _
  have max := h.valid.2
  have room := h.room
  have mem : t.mem = (put (put s (g.pos xs) (g.a+32*k)) (g.f+52) (g.pos xs+4)).mem := by
    rw [saved.mem, TopCombine.inserted, TopCombine.slot, start,h.ready.ctl.frame,h.ready.position,
      show w g.f + 52 = w (g.f+52) from bv_ofNat_add _ _,
      show w (g.pos xs) + 4 = w (g.pos xs+4) from bv_ofNat_add _ _,
      show w g.a + BitVec.ofNat 64 (32*k) = w (g.a+32*k) from bv_ofNat_add _ _,
      trunc,trunc]
    rfl
  have ok : Valid (g.f+52) := ⟨by omega,by omega⟩
  have keep (z : Nat) (v : Valid z) (ne : z ≠ g.f+52) (away : z ≠ g.pos xs) :
      read t z = read s z :=
    (read_congr mem z).trans ((read_other _ _ ok v ne.symm).trans (read_other _ _ h.valid v away.symm))
  have write : read t (g.pos xs) = g.a+32*k :=
    (read_congr mem _).trans ((read_other _ _ ok h.valid (by omega)).trans
      (read_same _ _ (v := g.a+32*k) (by omega)))
  refine ⟨h.ready.ctl.move (fun q ne => regs q (fun e => ne
    ((by decide : ∀ x ∈ [Reg.x8,.x9,.x13], x ∈ clob) _ e))), ?_, ?_, ?_,
    by rw [extend_length]; omega⟩
  · apply h.ready.data.move
    intro z v ne other
    apply keep _ v ne
    unfold Layout.pos
    omega
  · have pos : g.pos (extend g s xs k) = g.pos xs + 4 := by
      rw [Layout.pos,extend_length,Layout.pos]; omega
    rw [pos]
    exact (read_congr mem _).trans (read_same _ _ (v := g.pos xs+4) (by omega))
  · exact h.ready.output.append _ ⟨by omega,by omega⟩ (by omega) (by omega)
      le_rfl g.array.1 max write (fun z v ge lt => keep _ v (by omega)
        (ne_of_lt (show z < g.pos xs from lt)))

end Alias29.U2752.TopBatch.Next
