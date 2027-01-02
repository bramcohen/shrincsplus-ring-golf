import SignOwnerEmitted

/-! Continue from the very state returned by an issued owner callback.
The value of x10 determines whether the screen and the twin veto
allow the selected path. -/
namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2752.Digest (Place)
open Stores.OwnerOffer (Tree Pair regs query)
open Stores.OwnerOffer.Callback (Done status Veto)
open OwnerCodec (tip)
open PathWire (profile owner ownerRow observed Linked Header MenuLinks ZeroPads)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

variable {s t d old v : MachineState} {p : Place} {a b : BitVec 256}
  {h : Tree} {hash : Hash}

/-- Resume restores the HASH input port in x10. The three other
unsuccessful endpoints return either 0 or 4. -/
theorem Stores.OwnerOffer.Callback.Done.selected_iff (done : Done h s t b) :
    t.getReg .x10 = 1 ↔ status s b = 1 ∧ ¬ Veto s := by
  cases done.exit with
  | stop four back =>
    rw [back.2,four]
    simp
  | last no _ back =>
    rw [back.2,no]
    simp
  | resume no _ go =>
    rw [go.src,no]
    simp
  | veto yes bad back =>
    rw [back.2,yes]
    simp [bad]
  | select yes good back _ =>
    rw [back.2,yes]
    simp [good]

namespace Stores.OwnerOffer.Callback
open Uniform2752.CountScreen

/-- Relate the return register to the decoded answer, including both
the carry and the full screen of its unranked word. -/
theorem Done.selected_draw (done : Done h s t b) :
    t.getReg .x10 = 1 ↔
      (∃ e, Draw.decode 0 (Draw.read b) = some e ∧
        e.carry = (s.getMem 0x18f0).toNat ∧ e.index = index b ∧
        e.word = decoded b ∧ (layer 0).Screened e.word) ∧ ¬ Veto s := by
  rw [done.selected_iff]
  refine and_congr ?_ Iff.rfl
  have yes : status s b = 1 ↔ drawn s b ∧ (layer 0).Screened (decoded b) := by
    by_cases draw : drawn s b
    · by_cases screen : (layer 0).Screened (decoded b)
      · simp [status,draw,screen]
      rw [status,if_pos draw,if_neg screen]
      split <;> simp [screen]
    · simp [status,draw]
  rw [yes,drawn_iff]
  constructor
  · rintro ⟨⟨e,parse,carry,ix,word⟩,screen⟩
    exact ⟨e,parse,carry,ix,word,word.symm ▸ screen⟩
  · rintro ⟨e,parse,carry,ix,word,screen⟩
    exact ⟨⟨e,parse,carry,ix,word⟩,word ▸ screen⟩

end Stores.OwnerOffer.Callback

namespace Attached.Route.Records

local notation "picked" => ownerRow a (profile p)
local notation "pairs" => observed (profile p) picked s

/-- The link saved during owner setup fixes the path height uniquely. -/
theorem caller_iff : h.link = (Route.height p).link ↔
    h = OwnerFinish.tree (owner (profile p)) := by
  have link : (OwnerFinish.tree (owner (profile p))).link = (Route.height p).link := by
    simp only [Route.height,profile,Stores.profileNumber]
    split_ifs <;> rfl
  rw [← link]
  generalize OwnerFinish.tree (owner (profile p)) = g
  cases h <;> cases g <;> simp [Tree.link]

def tailAllowance (p : Place) := 676*OwnerPath.height (owner (profile p))+80889

/-- From the owner return to HALT, independently of the oracle used
for the remaining execution. The path and field list refer to the
offer state s, before the selected answer was written. -/
structure Tail (f : Records p a old d s) (q : Hash) (t : MachineState)
    (sig : Wire.Sig2752 (profile p)) (v : MachineState) (cost : Nat) : Prop where
  fields : Wire.fields sig = f.emittedFields q
  sources : f.Sources picked pairs sig.path
  cycles : cost ≤ tailAllowance p
  data : readBuffer v 80 2752 = Wire.pack sig
  decoded : Wire.unpack (profile p) (readBuffer v 80 2752) = some sig
  run : ∀ (oracle : Hash) fuel, tailAllowance p ≤ fuel →
    evalWithAnswerFn oracle (Riscv.execute image fuel t) = ⟨.success,v,cost,0⟩

/-- Use a returned callback directly. No precomputed screen verdict,
veto decision, counter value or HT0 count table is needed. -/
theorem from_return (f : Records p a old d s)
    (caller : h.link = (Route.height p).link) (done : Done h s t (hash (query s)))
    (selected : t.getReg .x10 = 1) (pair : Pair (regs s)) (header : Header s)
    (links : Linked (profile p) picked s) (menu : MenuLinks (tip picked pairs s))
    (small : f.Bounded) (z : ZeroPads old)
    (ok : OwnerFinish.Ranges (OwnerFinish.input picked pairs s (hash (query s)))) :
    ∃ v cost, f.Tail hash t
      (ok.head.attach (f.pathFields small)) v cost := by
  rw [caller_iff.mp caller] at done
  obtain ⟨hit,good⟩ := done.selected_iff.mp selected
  have returned := OwnerFinish.returned done hit good (f.owner_route header pair links)
  have drawn := (OwnerFinish.selected done hit good).2
  obtain ⟨valid,sep⟩ := menu.opening header links pair
  have ready := OwnerFinish.ready done drawn valid
  have common := OwnerFinish.head_agrees done drawn valid sep ok.winning
  obtain ⟨path,v,c,src,cap,data,decode,run⟩ := f.callback_walk done returned
    (links.separated pair) (f.bounded_iff.mp small) z ready common
  have eq := path_eq small src
  rw [eq] at src data decode
  refine ⟨v,c,ok.fields (f.pathFields small),src,cap,data,decode,?_⟩
  intro q fuel enough
  rw [← Nat.sub_add_cancel enough]
  exact run q _

variable {f : Records p a old d s} {sig : Wire.Sig2752 (profile p)} {cost n c : Nat}

/-- Add back exactly the cost of the callback that produced t. -/
theorem Tail.prepend (out : f.Tail hash t sig v cost) (steps : n ≤ c) (cap : c ≤ 12394)
    (run : ∀ fuel, evalWithAnswerFn hash (Riscv.execute image (fuel+n) s) =
      (evalWithAnswerFn hash (Riscv.execute image fuel t)).charge c 1) :
    f.Emitted hash sig v (c+cost) := by
  have sum : allowance p = tailAllowance p + 12394 := by
    unfold allowance tailAllowance
    omega
  have bound := out.cycles
  refine ⟨out.fields,out.sources,by omega,out.data,out.decoded,?_⟩
  intro fuel enough
  rw [← Nat.sub_add_cancel (by omega : n ≤ fuel),run,out.run _ _ (by omega)]
  rfl

/-- Issue the callback once. Successful selection depends on the actual
return register. The very same state and charge continue to the output. -/
theorem issue (f : Records p a old d s) (offer : OwnerFinish.Offer (owner (profile p)) s)
    (hash : Hash) :
    ∃ t n c, RingRows.Run hash s t 1 ∧
      Done (OwnerFinish.tree (owner (profile p))) s t (hash (query s)) ∧
      n ≤ c ∧ c ≤ 12394 ∧
      (∀ fuel, evalWithAnswerFn hash (Riscv.execute image (fuel+n) s) =
        (evalWithAnswerFn hash (Riscv.execute image fuel t)).charge c 1) ∧
      (t.getReg .x10 = 1 ↔ status s (hash (query s)) = 1 ∧ ¬ Veto s) ∧
      (t.getReg .x10 = 1 → Header s → Linked (profile p) picked s →
        MenuLinks (tip picked pairs s) → ∀ small : f.Bounded, ZeroPads old →
        ∀ ok : OwnerFinish.Ranges (OwnerFinish.input picked pairs s (hash (query s))),
        let sig := ok.head.attach (f.pathFields small)
        ∃ v cost, f.Tail hash t sig v cost ∧ f.Emitted hash sig v (c+cost)) := by
  obtain ⟨u,j,fee,path,done,steps,cap,_,_,run⟩ :=
    Stores.OwnerOffer.Callback.issued_bounded offer.pc offer.ctrl offer.link offer.base
      offer.more offer.pair offer.counts hash
  refine ⟨u,j,fee,path,done,steps,cap,run,done.selected_iff,?_⟩
  intro selected header links menu small z ok
  obtain ⟨v,cost,out⟩ := f.from_return (caller_iff.mpr rfl) done selected offer.pair
    header links menu small z ok
  exact ⟨v,cost,out,out.prepend steps cap run⟩

end Attached.Route.Records
end Alias29.U2752.Signer.Scan
