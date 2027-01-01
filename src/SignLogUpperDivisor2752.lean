import SignLogUpperPair2752

/-! See SignLogUpperCarry2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Carry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open Attached (Layer lower resultPC)
open Attached.Route (Request cursor depth row Fields shift)
open Attached.Route.LowerCall (parent Preserved Safe)
open Alias29.U2752.LogHeap.Logical (Inputs Heap H₀ links_zero shape_zero)
open Alias29.U2752.LogHeap.Logical.Traverse (treeNumber judgeIndex OffersAt together FinishAt Won)
open Alias29.U2752.LogHeap.Logical.Upper (layerNumber)
open Uniform2752.Digest (Place Mark)
open Uniform2752.GiveUp.LogRows (upperDigits digit upper_bound digit_bound)
open Uniform2752.CountScreen (newCT)
open Issue (Prefix)
open Retry.A5 (CallSide chosenAt)
open LowerLeaf (seedWords)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000
variable {l : Layer} {p : Place} {v s t d r b c : MachineState} {h g : Hash} {y : ℕ}

theorem paired_out (a : Lead h v (basePlace p l) l y s)
    (b : Lead h v (chosenAt p l) l y t) (same : s.getMem 0x18f0 = t.getMem 0x18f0) :
    ∃ I tag u w, Back h v (basePlace p l) l y s u ∧ Back h v (chosenAt p l) l y t w ∧
      FinishAt l I tag u ∧ FinishAt l I tag w := by
  have x := a.2.1
  have z := b.2.1
  have eq : s.getReg .x11 = t.getReg .x11 := by
    rw [index_eq x,index_eq z]
    cases l <;> rfl
  obtain ⟨r,r',qs,I,left,right,_,L,R⟩ := Retry.A5.builders (.leaf p) h x.pc z.pc x.base
    z.base x.link z.link eq ((seed_eq x).trans (seed_eq z).symm)
  obtain ⟨u,j,path,_,cap,seek⟩ := left.setupSeek L a.2.2
  obtain ⟨w,j',path',_,cap',seek'⟩ := right.setupSeek R b.2.2
  have tree : I.tree.toNat = treeNumber (basePlace p l) l :=
    (congrArg BitVec.toNat (L.1.symm.trans left.tree)).trans (index_nat x)
  have allow : OffersAt (basePlace p l) l u :=
    fun q fr => offers (OfferWire.fields x.coords x.fields) l q (seek.frame.trans fr)
  obtain ⟨tag,rs,endL,_,first,_,other⟩ := together h tree seek.seek (seek.caller L x.pad).1
    allow (shape_zero l) rfl (links_zero l) .empty
  obtain ⟨endR,last⟩ := other w seek'.seek (seek'.caller R z.pad).1
    ((same_side x z same).atSeek seek seek')
  exact ⟨I,tag,endL,endR,back_of_run a left L path cap seek first,
    back_of_run b right R path' cap' seek' last,first.result,last.result⟩

theorem won_bound {I : Inputs} {G : Heap} (req : Req v p l s)
    (back : Back h v p l y s t) (won : Won l I G t) :
    readTarget (evalWithAnswerFn h (run v l y p)).1 < Lower.divisor (lower l) := by
  obtain ⟨⟨i,pre,room⟩,fr⟩ := back
  obtain ⟨pairs,pick,_,_⟩ := won.shared won p
  have saved := req.toSaved.move (fr.frame Offers.extra_safe) won.base
  have input := pick.inputs saved ((fr 0x1908 (by unfold Safe; decide)).trans req.cursor)
  obtain ⟨z,j,path,cost,out⟩ := PathWindow.cut h input won.pc won.one
  have bound := (Lower.depth_bound (lower l) (Attached.Route.row p l)).2
  have eq : (evalWithAnswerFn h (run v l y p)).1 = z :=
    congrArg Prod.fst ((pre.trans path.path).finish (.inl (.inl path.pc))
      (by omega : i+j ≤ CYCLE_LIMIT))
  rw [eq,path_target out]
  exact Nat.mod_lt _ (by cases l <;> decide)

-- SignLogOwnerReferenceCarry2752.md
theorem pairedBoundEvery {tree : MachineState} {mark : Mark} {input : ShrincsGolf.Input sub.sizes .sign}
    (ready : LogCap.Ready (initialState sub .sign input) tree g mark 0 0 v)
    (p : Place) (l : Layer) (h : Hash) (y : ℕ)
    (ok : (evalWithAnswerFn h (run v l y (basePlace p l))).1.pc = successPC l) :
    readTarget (evalWithAnswerFn h (run v l y (chosenAt p l))).1 <
      Lower.divisor (lower l) := by
  obtain ⟨s,t,a,b,same⟩ := pairedEvery ready p l h y
  obtain ⟨I,tag,u,w,left,right,x,z⟩ := paired_out a b same
  cases tag with
  | none =>
    obtain ⟨i,path,room⟩ := left.1
    change u.pc = resultPC l ∧ u.getReg .x10 = 0 ∧ _ at x
    exact absurd ok (Retry.base_zero path x.1 x.2.1 (by omega))
  | some G => exact won_bound (I := I) (G := G) b.2.1 right z

theorem paired_bound {tree : MachineState} {mark : Mark} {input : ShrincsGolf.Input sub.sizes .sign}
    (ready : LogCap.Ready (initialState sub .sign input) tree g mark 0 0 v)
    (p : Place) (l : Layer) (low : l ≠ .ht0) (h : Hash) (y : ℕ)
    (ok : (evalWithAnswerFn h (run v l y (basePlace p l))).1.pc = successPC l) :
    readTarget (evalWithAnswerFn h (run v l y (chosenAt p l))).1 <
      Lower.divisor (lower l) :=
  pairedBoundEvery ready p l h y ok

#print axioms paired_out
#print axioms won_bound
#print axioms pairedBoundEvery
#print axioms paired_bound
end Alias29.U2752.SignerLog.Scan.TargetStages.Carry
