import SignMenuRoute2752

/-! Common frame for the paid HT3 prefix and lower tree handoffs.
A caller may retain count rows, relocated heap words and read-only
data using the same support predicate as the retry projection. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Place)
open Stores.Owner (Height)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

variable {A : Word → Prop} {old decoded s t u : MachineState} {p : Place}
  {n b : Nat} {l : Layer} {r k : Nat} {pairs : Lower.Pairs}

private def Unchanged (x : Word) :=
  x.toNat ≤ 0x18e8 ∨ x = 0x1900 ∨ 0x1910 ≤ x.toNat ∧ x.toNat < 0x58000

private theorem classifyWord {x : Word} (support : ∀ a, A a → Retained a) (hx : Keep A x) :
    (RetryWord x ∨ Bitmap.Region x) ∨ Unchanged x := by
  rcases hx with retry|bitmap|extra|counter|header
  · exact .inl (.inl retry)
  · exact .inl (.inr bitmap)
  · rcases support x extra with low|high
    · exact .inr (.inr (.inr ⟨by omega,low.2⟩))
    · exact .inl (.inl (.inr high))
  · simp only [Counter,List.mem_cons,List.not_mem_nil,or_false] at counter
    rcases counter with rfl|rfl|rfl|rfl|rfl <;> exact .inr (by unfold Unchanged; decide)
  · right
    rcases header with small|small|rfl
    · exact .inl (by omega)
    · exact .inl (by omega)
    · exact .inr (.inl rfl)

private theorem Unchanged.bound {x : Word} (h : Unchanged x) : x.toNat < 0x58000 := by
  rcases h with h|rfl|h
  · omega
  · decide
  · exact h.2

theorem Frame.top (support : ∀ x, A x → Retained x) (out : HT3.Output r s t) : Frame A s t := by
  intro x hx
  rcases classifyWord support hx with old|low
  · exact out.keep x old
  apply out.frame
  refine ⟨.inl (by have := low.bound; omega),?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> exact absurd low (by unfold Unchanged; decide)

theorem Frame.handoff (support : ∀ x, A x → Retained x)
    (out : Handoff l r k pairs s t) : Frame A s t := by
  intro x hx
  rcases classifyWord support hx with old|low
  · exact out.keep x old
  have small := low.bound
  have mark : 0x58000 ≤ markBase l := by cases l <;> decide
  apply out.frame
  refine ⟨⟨.inl (by omega),?_⟩,?_,.inl (by omega)⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (rfl|rfl|rfl|rfl|rfl) <;> cases l <;> exact absurd low (by unfold Unchanged; decide)
  · rintro rfl; exact absurd low (by unfold Unchanged; decide)

theorem Frame.retry (f : Frame A s t) (x : Word) (hx : RetryWord x ∨ Bitmap.Region x) :
    t.getMem x = s.getMem x := by
  rcases hx with h|h
  · exact f _ (.inl h)
  · exact f _ (.inr (.inl h))

theorem Frame.counter (f : Frame A s t) (x : Word) (hx : Counter x) :
    t.getMem x = s.getMem x := f _ (.inr (.inr (.inr (.inl hx))))

theorem Frame.fields (f : Frame A s t) (x : Word) (hx : Fields x) :
    t.getMem x = s.getMem x := f _ (.inr (.inr (.inr (.inr hx))))

theorem Frame.high (f : Frame A s t) : Stores.Menu.High s t :=
  fun x hx => f x (.inl (.inr hx))

theorem Saved.move (a : Saved A old decoded p n b s) (f : Frame A s t)
    (base : t.getReg .x2 = 0x18d0) : Saved A old decoded p n b t := by
  have counter := f.counter
  refine ⟨⟨base,?_,fun hb => (counter 0x18d0 (by unfold Counter; decide)).trans (a.index hb),
    (counter 0x1910 (by unfold Counter; decide)).trans a.row,(counter 0x1918 (by unfold Counter; decide)).trans a.pair,
    (counter 0x1920 (by unfold Counter; decide)).trans a.bit,fun x hx => (f.retry x hx).trans (a.keep x hx)⟩,
    fun x hx => (f x (.inr (.inr (.inl hx)))).trans (a.extra x hx),
    fun x hx => (f.fields x hx).trans (a.fields x hx),a.coords,
    (f.fields 4376 (by unfold Fields; decide)).trans a.height,
    a.parameters.keep f.high (f.fields 5120 (by unfold Fields; decide)),
    a.table.transfer (fun x hx _ => f.high x (by omega))⟩
  rw [counter 0x18d8 (by unfold Counter; decide)]
  exact a.paid

theorem index_word (h : Frame A s t) : t.getMem 4320 = s.getMem 4320 :=
  h.fields _ (by unfold Fields; decide)

theorem row_bound (p : Place) (l : Layer) : row p l < Lower.limit (lower l) := by
  cases l
  · exact p.2.2.1.isLt
  · exact p.2.1.isLt
  · exact p.1.isLt

theorem room (p : Place) (l : Layer) : cursor p l + depth p l ≤ 32 := by
  have d : depth p .ht1 ≤ 9 := (Lower.depth_bound _ _).2
  have t : HT3.top p.2.2.2.val ≤ 8 := by unfold HT3.top; split <;> decide
  have two : depth p .ht2 = 8 := rfl
  have zero : depth p .ht0 = 8 := rfl
  cases l <;> simp only [cursor] <;> omega

theorem Saved.row_index (a : Saved A old decoded p n b s) (l : Layer) :
    s.getMem (Lower.rowSlot (lower l)) = HT3.word (row p l) := by
  rw [a.fields _ (by cases l <;> unfold Fields <;> decide)]
  cases l
  · exact a.coords.slot
  · exact a.coords.column
  · exact a.coords.first

theorem Saved.leaf (a : Saved A old decoded p n b s) : (s.getMem 0x1100).toNat < 412 := by
  rw [a.fields _ (by unfold Fields; decide),a.coords.row,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  exact p.2.2.2.isLt

theorem Picked.inputs (g : Picked p l pairs s) (a : Saved A old decoded p n b s)
    (path : s.getMem 0x1908 = HT3.dst (cursor p l)) :
    Inputs l (row p l) (cursor p l) pairs s :=
  ⟨a.base,row_bound p l,a.row_index l,path,room p l,g.left,g.right,g.trail,
    a.table.lower _,fun _ => a.leaf,g.digits⟩

/-- A caller ending immediately before the two epilogue instructions
can restore the link here. The result data do not depend on x1. -/
theorem Report.epilogue (back : Return l t)
    (tag : t.getReg .x10 = 1 ∨ t.getReg .x10 = 0 ∨ t.getReg .x10 = 4)
    (base : t.getReg .x2 = 0x18d0) (frame : Frame A s t)
    (sel : t.getReg .x10 = 1 →
      t.getMem 0x1908 = s.getMem 0x1908 ∧ ∃ pairs, Picked p l pairs t) :
    Steps image t 2 2 (returned t l) ∧ Report A p l s (returned t l) := by
  refine ⟨Attached.epilogue back.pc back.control back.link,rfl,tag,base,?_,?_⟩
  · exact fun x hx => frame x hx
  · intro hit
    obtain ⟨same,pairs,pick⟩ := sel hit
    exact ⟨same,pairs,pick.left,pick.right,
      ⟨pick.trail.child,pick.trail.other,pick.trail.next⟩,pick.digits⟩

end Alias29.U2752.Signer.Scan.Attached.Route
