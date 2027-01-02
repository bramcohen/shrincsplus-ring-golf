import SignRouteOfferFrame

/-! From the search's transfer to offer or miss until it either
returns to the caller or resumes search with one fewer offer. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (layer unrank_ok)
open Stores.UpperOffer (Tree Pair regs Snapshot)
open Stores.UpperOffer.Callback (Back Completed Resume Veto)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1500000

variable {A : Word → Prop} {old decoded s t u : MachineState} {p : Place}
  {v : BitVec 256} {n b : Nat} {l : Layer} {pairs : Lower.Pairs}
open Stores.UpperOffer (submit exhausted miss_return query)
open Stores.UpperOffer.Callback (after_hash finish_offer)
open RingRows (Run)

def slots (s : MachineState) := (Stores.UpperOffer.count s).toNat

structure Environment (l : Layer) (s : MachineState) : Prop where
  state : s.getReg .x2 = 0x18d0
  link : s.getMem 0xb2000 = resultPC l
  tab : allCounts (Bitmap.mem s)

/-- The search can end at the miss label or offer one pair.
The caller only needs the child trail if the pair can be selected. -/
structure Stop (p : Place) (l : Layer) (s : MachineState) : Prop where
  ctrl : s.getReg .x3 = 0xb2000
  pc : s.pc = (parent l).pc 55 ∨ s.pc = (parent l).base
  pair : s.pc = (parent l).base → Stores.UpperOffer.count s ≠ 0 → Pair (regs s)
  path : s.pc = (parent l).base → Stores.UpperOffer.count s ≠ 0 → ¬ Veto s →
    ∃ pairs, Trail p l pairs s

structure End (p : Place) (l : Layer) (s t : MachineState) : Prop where
  pc : t.pc = resultPC l
  tag : t.getReg .x10 = 1 ∨ t.getReg .x10 = 0 ∨ t.getReg .x10 = 4
  base : t.getReg .x2 = 0x18d0
  frame : Preserved s t
  pick : t.getReg .x10 = 1 → ∃ pairs, Picked p l pairs t

theorem End.report (e : End p l s t) (ok : ∀ x, A x → Safe x) : Report A p l s t :=
  ⟨e.pc,e.tag,e.base,e.frame.frame ok,fun hit => ⟨e.frame _ (by unfold Safe; decide),e.pick hit⟩⟩

theorem End.pre (e : End p l t u) (keep : Preserved s t) : End p l s u :=
  ⟨e.pc,e.tag,e.base,keep.trans e.frame,e.pick⟩

theorem End.miss (env : Environment l s) (pc : t.pc = (parent l).link)
    (code : t.getReg .x10 = 0) (base : t.getReg .x2 = s.getReg .x2)
    (mem : t.mem = s.mem) : End p l s t := by
  exact ⟨pc.trans (link l), .inr (.inl code), base.trans env.state,
    fun x _ => congrFun mem x, fun hit => absurd (code.symm.trans hit) (by decide)⟩

structure Again (h : Hash) (l : Layer) (s t : MachineState) : Prop where
  done : Completed (parent l) s t (h (query (parent l) s))
  next : Resume (parent l) s t
  more : Stores.UpperOffer.count t ≠ 0
  atOffer : s.pc = (parent l).base

theorem Again.env {h : Hash} (r : Again h l s t) (a : Environment l s) : Environment l t := by
  refine ⟨r.done.base,?_,(kept r.done).counts a.tab⟩
  exact (r.done.frame _ (by
    unfold Stores.UpperOffer.Callback.Away Stores.UpperOffer.Outside
      Stores.UpperOffer.Callback.Unchanged
    decide) (by decide)).trans a.link

/-- A run in the composable relation, including the ECALL. -/
theorem issued (h : Hash) (env : Environment l s) (ctrl : s.getReg .x3 = 0xb2000)
    (pc : s.pc = (parent l).base) (more : Stores.UpperOffer.count s ≠ 0)
    (pair : Pair (regs s)) :
    ∃ t, Run h s t 1 ∧ Completed (parent l) s t (h (query (parent l) s)) := by
  obtain ⟨a,pre,called⟩ := submit pc ctrl more pair
  obtain ⟨pkt,op⟩ := called.packet_run env.state
  let v := h (query (parent l) s)
  obtain ⟨u,_,_,steps,out,_⟩ := after_hash (called.answered v) env.state
    (allCounts.tables env.tab (parent l))
  obtain ⟨t,_,post,_,done⟩ := finish_offer out (env.link.trans (link l).symm) pair
  have ask : Run h (Stores.UpperOffer.packet (parent l) a)
      (Stores.UpperOffer.answer (parent l) a v) 1 := by
    unfold Stores.UpperOffer.answer v
    rw [← op.input]
    exact .hash op.op op.mode op.valid (by rw [op.input]; rfl)
  exact ⟨t, (.trans (.steps (pre.trans pkt)) (ask.trans (.steps (steps.trans post)))),done⟩

theorem act (h : Hash) (env : Environment l s) (stop : Stop p l s) :
    ∃ t k, Run h s t k ∧ k ≤ slots s ∧
      (End p l s t ∨ (Again h l s t ∧ k = 1 ∧ slots t + 1 = slots s)) := by
  have ra := env.link.trans (link l).symm
  rcases stop.pc with miss | pc
  · obtain ⟨t,r,x,y,z,_,mem⟩ := miss_return miss stop.ctrl ra
    exact ⟨_,0,.steps r,Nat.zero_le _,.inl (.miss env x y z mem)⟩
  by_cases none : Stores.UpperOffer.count s = 0
  · obtain ⟨t,r,x,y,z,_,mem⟩ := exhausted pc stop.ctrl ra none
    exact ⟨_,0,.steps r,Nat.zero_le _,.inl (.miss env x y z mem)⟩
  obtain ⟨t,r,out⟩ := issued h env stop.ctrl pc none (stop.pair pc none)
  have le : 1 ≤ slots s := by
    apply Nat.pos_of_ne_zero
    intro e
    exact none (BitVec.eq_of_toNat_eq e)
  refine ⟨t,1,r,le,?_⟩
  have closed {x : Word} (back : Back (parent l) t x) (tag : x = 0 ∨ x = 4) :
      End p l s t := by
    refine ⟨back.1.trans (link l),.inr (tag.imp (back.2.trans ·) (back.2.trans ·)),
      out.base,kept out,?_⟩
    intro yes
    have eq := back.2.symm.trans yes
    rcases tag with rfl|rfl <;> exact absurd eq (by decide)
  cases out.exit with
  | stop _ back => exact .inl (closed back (.inr rfl))
  | last _ _ back => exact .inl (closed back (.inl rfl))
  | veto _ _ back => exact .inl (closed back (.inl rfl))
  | resume _ more go =>
    refine .inr ⟨⟨out,go,out.debit.symm ▸ more,pc⟩,rfl,?_⟩
    unfold slots at le ⊢
    rw [out.debit,BitVec.toNat_sub_of_le (show (1 : BitVec 32) ≤ Stores.UpperOffer.count s from le),
      show (1 : BitVec 32).toNat = 1 from rfl]
    omega
  | select _ good back _ =>
    obtain ⟨pairs,path⟩ := stop.path pc none good
    exact .inl ⟨back.1.trans (link l),.inl back.2,out.base,kept out,
      fun _ => ⟨pairs,path.picked out back⟩⟩

end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
