import SignHT0Owner
import SignOwnerCodec

/-! Transport the selected owner and its opening data through a real
HT0 offer, including the save area and the decoded winning digits. -/
namespace Alias29.U2752.Signer.Scan.OwnerFinish
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Stores.OwnerOffer (Tree Pair regs)
open Stores.OwnerOffer.Callback (Done drawn status Veto Back)
open Lower (Pairs)
open OwnerPath (Height height top chosen)
open OwnerCodec (tip)
open Reveal.Opening (Row Node half quarter)
open Uniform2752.CountScreen (layer newNX unrank_ok)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

def tree : Height → Tree
  | .h4 => .four | .h5 => .five | .h6 => .six

/-- The state just before the offer-count test. -/
structure Offer (l : Height) (s : MachineState) : Prop where
  pc : s.pc = (tree l).base
  ctrl : s.getReg .x3 = 0x100000
  link : s.getMem 0x100000 = (tree l).link
  base : s.getReg .x2 = 0x18d0
  more : Stores.OwnerOffer.count s ≠ 0
  pair : Pair (regs s)
  counts : OfferZero.Table s

/-- The selected path before the offer. Links from interior records
are above the register save area, and the cursor may still miss. -/
structure Route (l : Height) (r n : Nat) (p : Pairs) (s : MachineState) : Prop where
  row : s.getMem 4368 = HT3.word r
  path : s.getMem 0x1908 = HT3.dst n
  size : n ≤ 32
  left : s.getReg .x17 = (p (top l)).1
  right : s.getReg .x18 = (p (top l)).2
  trail : OwnerPath.Trail l r p s
  high : ∀ j, j < top l → 0x100070 ≤ (chosen r (j+1) p).toNat
  table : OwnerPath.Table l s

/-- At the selected tip, the first links are above the save area.
The next links are in the owner's menu below the save area. -/
structure Records (s : MachineState) : Prop where
  head : Node (s.getReg .x17)
  high : 0x100070 ≤ (s.getReg .x17).toNat
  selector : ∀ a : Row, a.bit s
  selectedHalf : Node (half s)
  menu : (half s).toNat + 56 ≤ 0x100000
  adjacentHalf : Node (Row.half.sibling s (s.getReg .x17))
  selectedQuarter : Node (quarter s)
  adjacentQuarter : Node (Row.quarter.sibling s (half s))

variable {s t : MachineState} {l : Height} {r n : Nat} {p : Pairs} {a : BitVec 256}

theorem selected (done : Done (tree l) s t a) (hit : status s a = 1) (good : ¬ Veto s) :
    Back (tree l) t 1 ∧ drawn s a := by
  have yes : drawn s a := by
    by_contra no
    rw [status,if_neg no] at hit
    exact absurd hit (by decide)
  cases done.exit with
  | stop wrong _ => rw [hit] at wrong; exact absurd wrong (by decide)
  | last wrong _ _ | resume wrong _ _ => rw [hit] at wrong; exact absurd wrong (by decide)
  | veto _ bad _ => exact (good bad).elim
  | select _ _ back _ => exact ⟨back,yes⟩

theorem kept (done : Done (tree l) s t a) (x : Word)
    (lo : 0x420a8 ≤ x.toNat) (sep : Stores.OwnerOffer.Outside x) : t.getMem x = s.getMem x :=
  done.frame x ⟨sep,.inr (by omega),.inr lo,by rintro rfl; exact absurd lo (by decide)⟩
    (by rintro rfl; exact absurd lo (by decide))

theorem returned (done : Done (tree l) s t a) (hit : status s a = 1) (good : ¬ Veto s)
    (route : Route l r n p s) : OwnerCodec.Returned l r n p t := by
  have back := (selected done hit good).1
  have small (x : Word) (hx : x = 4368 ∨ x = 0x1908) : t.getMem x = s.getMem x := by
    rcases hx with rfl|rfl <;> apply done.frame <;>
      first | decide | unfold Stores.OwnerOffer.Callback.Away Stores.OwnerOffer.Outside; decide
  refine ⟨back.1.trans (by cases l <;> rfl),back.2,done.base,
    (small _ (.inl rfl)).trans route.row,(small _ (.inr rfl)).trans route.path,route.size,
    (congrArg Stores.OwnerOffer.Snapshot.left done.snapshot).trans route.left,
    (congrArg Stores.OwnerOffer.Snapshot.right done.snapshot).trans route.right,
    ⟨route.trail.child,route.trail.other,?_⟩,?_⟩
  · intro j hj
    have high := route.high j hj
    have room := (route.trail.child (j+1) hj).2.1
    have big : 0x100070 ≤ (chosen r (j+1) p + 16).toNat := by
      rw [BitVec.toNat_add,show (16:Word).toNat = 16 from rfl,Nat.mod_eq_of_lt (by omega)]
      omega
    rw [Lower.children,kept done (chosen r (j+1) p + 16) (by omega) (.inr big)]
    exact route.trail.next j hj
  · intro j hj
    have big : 0x100070 ≤ (alignToDword (OwnerPath.tab l j)).toNat := by
      rw [alignToDword_toNat,OwnerPath.tab_nat l hj]
      unfold OwnerPath.modBase
      omega
    unfold MachineState.getHalfword
    rw [kept done (alignToDword (OwnerPath.tab l j)) (by omega) (.inr big)]
    exact route.table j hj

private theorem digits (done : Done (tree l) s t a) (yes : drawn s a) (i : Nat) (hi : i < 21) :
    (Reveal.digit t i).toNat < 54 := by
  let j : Fin 21 := ⟨i,hi⟩
  have d := done.output yes j
  have sm : Stores.OwnerOffer.Callback.index a < newNX 0 := Nat.mod_lt _ (by decide)
  have ok := (unrank_ok (l:=0) (by decide) sm).1 j
  rw [Uniform2752.CountScreen.geometry.2.2 0 (by decide) j] at ok
  rw [Reveal.digit,Nat.mul_comm 8]
  exact d.trans_lt ok

structure Links (u v : MachineState) : Prop where
  siblingH : Row.half.sibling v (v.getReg .x17) = Row.half.sibling u (u.getReg .x17)
  siblingQ : Row.quarter.sibling v (half v) = Row.quarter.sibling u (half u)
  selected : quarter v = quarter u

/-- Every digit bound comes from the accepted reply's actual rank. -/
theorem linked (done : Done (tree l) s t a) (yes : drawn s a) (valid : Records (tip r p s)) :
    Reveal.Opening.Ready (tip r p t) ∧ Links (tip r p s) (tip r p t) := by
  let u := tip r p s
  let v := tip r p t
  have ptr : v.getReg .x17 = u.getReg .x17 := rfl
  have byte (b : Row) : v.getByte b.slot = u.getByte b.slot := by
    change t.getByte b.slot = s.getByte b.slot
    unfold MachineState.getByte
    rw [done.frame _ (by cases b <;> unfold Stores.OwnerOffer.Callback.Away Stores.OwnerOffer.Outside <;> decide)
      (by cases b <;> decide)]
  have links (b : Row) (z : Word) (node : Node z)
      (sep : z.toNat + 56 ≤ 0x100000 ∨ 0x100070 ≤ z.toNat) (bit : Bool) :
      b.child v z bit = b.child u z bit := by
    have lo := (node.link b bit).2
    have keep : Stores.OwnerOffer.Outside (alignToDword (b.addr z bit)) := by
      have max := node.max
      have add : (b.addr z bit).toNat = z.toNat + (if bit then 4 else 0) +
          (signExtend12 b.offset).toNat := by
        rw [Row.addr,BitVec.toNat_add,BitVec.toNat_add]
        cases bit <;> cases b <;> simp [Row.offset,signExtend12] <;> omega
      have offset : (signExtend12 b.offset).toNat = 16 ∨
          (signExtend12 b.offset).toNat = 48 := by cases b <;> decide
      unfold Stores.OwnerOffer.Outside
      rw [alignToDword_toNat,add]
      split <;> omega
    unfold Row.child MachineState.getWord32
    have eq : v.getMem (alignToDword (b.addr z bit)) = u.getMem (alignToDword (b.addr z bit)) :=
      kept done _ (by omega) keep
    rw [eq]
  have row (b : Row) (z : Word) (node : Node z)
      (sep : z.toNat + 56 ≤ 0x100000 ∨ 0x100070 ≤ z.toNat) :
      b.chosen v z = b.chosen u z ∧ b.sibling v z = b.sibling u z := by
    unfold Row.chosen Row.sibling Row.side
    rw [byte,links b z node sep,links b z node sep]
    exact ⟨rfl,rfl⟩
  have hs := row .half _ valid.head (.inr valid.high)
  have qs := row .quarter _ valid.selectedHalf (.inl valid.menu)
  have h : half v = half u := by rw [half,ptr]; exact hs.1
  have q : quarter v = quarter u := by rw [quarter,h]; exact qs.1
  change Reveal.Opening.Ready v ∧ Links u v
  refine ⟨?_,⟨by rw [ptr]; exact hs.2,by rw [h]; exact qs.2,q⟩⟩
  refine ⟨done.base,ptr.symm ▸ valid.head,?_,h.symm ▸ valid.selectedHalf,?_,
    q.symm ▸ valid.selectedQuarter,?_,fun i hi => digits done yes i hi⟩
  · intro b; rw [Row.bit,byte]; exact valid.selector b
  · rw [ptr,hs.2]; exact valid.adjacentHalf
  · rw [h,qs.2]; exact valid.adjacentQuarter

theorem ready (done : Done (tree l) s t a) (yes : drawn s a) (valid : Records (tip r p s)) :
    Reveal.Opening.Ready (tip r p t) :=
  (linked done yes valid).1

end Alias29.U2752.Signer.Scan.OwnerFinish
