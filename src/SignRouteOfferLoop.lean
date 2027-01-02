import SignRouteOfferStep

/-! Iterate lower-tree offers on the actual 32-bit remaining count.
Only the search to the next offer or miss is abstract here. -/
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
open RingRows (Run)

variable {h : Hash} {I : MachineState → Nat → Prop}

/-- The search does not touch the offer counter or the caller's link. -/
structure Transfer (s t : MachineState) : Prop where
  base : t.getReg .x2 = s.getReg .x2
  saved : t.getMem 0xb2000 = s.getMem 0xb2000
  count : t.getMem 0xb2010 = s.getMem 0xb2010
  frame : Preserved s t

theorem Transfer.env (tr : Transfer s t) (e : Environment l s) : Environment l t :=
  ⟨tr.base.trans e.state,tr.saved.trans e.link,tr.frame.counts e.tab⟩

theorem Transfer.slots_eq (tr : Transfer s t) : slots t = slots s := by
  change (extractWord32 (t.getMem 0xb2010) 0).toNat =
    (extractWord32 (s.getMem 0xb2010) 0).toNat
  rw [tr.count]

/-- The invariant I covers either the initial seek or a resume point.
Its numeric parameter pays only for search, including any tip and pair
queries. Calls to the parent are charged separately by `loop`. -/
def Search (h : Hash) (p : Place) (l : Layer) (I : MachineState → Nat → Prop) :=
  ∀ s budget, I s budget → Environment l s →
    ∃ u work left, Run h s u work ∧ work + left ≤ budget ∧ Transfer s u ∧
      Stop p l u ∧ (∀ t, Again h l u t → I t left)

/-- A resume costs one offer slot. A search that ends in miss costs
no offer slots. The proof needs no external bound on the number of resumes. -/
theorem loop {s : MachineState} {b : Nat} (search : Search h p l I) (start : I s b) (env : Environment l s) :
    ∃ t k, Run h s t k ∧ k ≤ b + slots s ∧ End p l s t := by
  obtain ⟨u,c,r,first,price,tr,stop,next⟩ := search s b start env
  have remaining := tr.slots_eq
  have state := tr.env env
  obtain ⟨v,k,used,limited,out⟩ := act h state stop
  rcases out with done | ⟨again,one,lt⟩
  · exact ⟨v,c+k,first.trans used,by omega,done.pre tr.frame⟩
  obtain ⟨t,j,rest,bound,done⟩ := loop search (next v again) (again.env state)
  exact ⟨t,c+(k+j),first.trans (used.trans rest),by omega,
    done.pre (tr.frame.trans (kept again.done))⟩
termination_by slots s
decreasing_by omega

end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
