import SignLogUpperReplay2752
import SignLogCapRowBoot2752
import SignLogA5TreeEntry2752
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Carry
section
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

open Stores.UpperOffer (query words)
open ShrincsGolfCandidate.S2795.Wire (query_word)

theorem tree_word (f : OfferWire.FieldsAt s p) (l : Layer) :
    s.getMem 4320 >>> shift l = BitVec.ofNat 64 (treeNumber p l) := by
  have eq := OfferWire.shifted f (layerNumber l).castSucc
  cases l <;> exact eq

theorem digit_word (f : OfferWire.FieldsAt s p) (l : Layer) :
    s.getMem (parent l).offset = BitVec.ofNat 64 (digit p (rowIndex l)) := by
  have eq := f.digitAt (rowIndex l)
  cases l <;> exact eq

theorem upper_word (f : OfferWire.FieldsAt s p) (l : Layer) :
    s.getMem 4320 >>> (parent l).shift = BitVec.ofNat 64 (upperDigits p (rowIndex l)) := by
  have eq := OfferWire.shifted f (rowIndex l)
  cases l <;> exact eq

theorem offers (f : OfferWire.FieldsAt s p) (l : Layer) : OffersAt p l s := by
  intro z fr
  have atZ : OfferWire.FieldsAt z p := by
    refine ⟨?_,fun i => ?_⟩
    · rw [fr 4320 (by unfold Safe; decide),f.pos]
    · rw [fr _ (by fin_cases i <;> unfold Safe <;> decide),f.digitAt]
  rw [show judgeIndex l = (rowIndex l).val by cases l <;> rfl]
  apply Packets.offer_permitted p (rowIndex l) rfl
  · rw [Packets.w0,query,query_word 1 le_rfl _ (by decide),words,digit_word atZ,
      show (parent l).tag = BitVec.ofNat 64 (4+256*(rowIndex l).val) by cases l <;> rfl,
      OfferWire.tag,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
    have := digit_bound p (rowIndex l)
    have := (rowIndex l).isLt
    omega
  · rw [Packets.w1,query,query_word 1 le_rfl _ (by decide),words,upper_word atZ,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (upper_bound _ _)]

abbrev Req (v : MachineState) (p : Place) (l : Layer) (s : MachineState) :=
  Request LogCap.extra (canonical v p) (canonical v p) p (2^25-1) 25 l s

theorem seed_eq (req : Req v p l s) : seedWords s = seedWords v := by
  let a := BitVec.ofNat 256 p.1.val
  have eq (q : Word) (hq : q = 16 ∨ q = 24) : s.getMem q = v.getMem q := by
    rw [req.extra q (.inl (.inr (.inl hq)))]
    refine Eq.trans (Stores.attached_frame' (t := pay v 0 a p) rfl rfl
      (paid_decode v 0 a p).1 q ?_) ?_
    · rcases hq with rfl|rfl <;> unfold Stores.Unwritten Alias29.Images.Fields.Outside <;> decide
    · rcases hq with rfl|rfl <;> rfl
  rw [seedWords,eq 24 (.inr rfl),eq 16 (.inl rfl)]
  rfl

theorem index_eq (req : Req v p l s) :
    s.getReg .x11 = BitVec.ofNat 64 (treeNumber p l) :=
  req.treeIndex.trans (tree_word (OfferWire.fields req.coords req.fields) l)

theorem same_side (a : Req v (basePlace p l) l s) (b : Req v (chosenAt p l) l t)
    (same : s.getMem 0x18f0 = t.getMem 0x18f0) : CallSide l s t := by
  have x := OfferWire.fields a.coords a.fields
  have z := OfferWire.fields b.coords b.fields
  refine ⟨?_,?_,same,a.pad.trans b.pad.symm,?_⟩
  · rw [digit_word x,digit_word z]
    cases l <;> rfl
  · rw [upper_word x,upper_word z]
    cases l <;> rfl
  · rw [a.cursor,b.cursor]
    cases l <;> rfl
end
section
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

open Offers.Reentry (top_request restart)
open Retry.A5 (savedLabel)
variable {tree : MachineState} {mark : Mark} {input : ShrincsGolf.Input sub.sizes .sign}

def Lead (h : Hash) (v : MachineState) (p : Place) (l : Layer) (y : ℕ)
    (s : MachineState) : Prop :=
  (∃ n, Prefix image h (stop l) (start v p y l) s n ∧ n ≤ 5523) ∧
    Req v p l s ∧ LogCap.HasCounts s

-- SignLogOwnerReferenceCarry2752.md
theorem pairedEvery (ready : LogCap.Ready (initialState sub .sign input) tree g mark 0 0 v)
    (p : Place) (l : Layer) (h : Hash) (y : ℕ) :
    ∃ s t, Lead h v (basePlace p l) l y s ∧ Lead h v (chosenAt p l) l y t ∧
      s.getMem 0x18f0 = t.getMem 0x18f0 := by
  have zero : (basePlace p l).1.val = 0 := by cases l <;> rfl
  by_cases top : l = .ht2
  · subst l
    obtain ⟨s,i,left,lim,a,ct,out⟩ := top_request input ready h zero
    obtain ⟨t,j,right,cap,b,cu,last⟩ := top_request (p := chosenAt p .ht2) input ready h rfl
    refine ⟨s,t,⟨⟨i,left,lim⟩,a,ct⟩,⟨⟨j,right,cap⟩,b,cu⟩,?_⟩
    obtain ⟨_,scan⟩ := ready
    have data := scan.carry.path
    have eq := savedLabel (Offers.Reentry.heap data (basePlace p .ht2))
      (Offers.Reentry.heap data (chosenAt p .ht2)) p.2.2.2.isLt
    rw [out.target,last.target]
    exact congrArg (fun n => HT3.word (n % 55304)) eq
  · obtain ⟨s,left,a,ct,out⟩ := Offers.Reentry.restartDecoded input ready h top
      (Stores.A5.synthetic v (basePlace p l)) y
    obtain ⟨t,right,b,cu,last⟩ := Offers.Reentry.restartDecoded input ready h top
      (Stores.A5.synthetic v (chosenAt p l)) y
    exact ⟨s,t,⟨⟨4,left,by decide⟩,a,ct⟩,⟨⟨4,right,by decide⟩,b,cu⟩,out.trans last.symm⟩

theorem paired (ready : LogCap.Ready (initialState sub .sign input) tree g mark 0 0 v)
    (p : Place) (l : Layer) (low : l ≠ .ht0) (h : Hash) (y : ℕ) :
    ∃ s t, Lead h v (basePlace p l) l y s ∧ Lead h v (chosenAt p l) l y t ∧
      s.getMem 0x18f0 = t.getMem 0x18f0 :=
  pairedEvery ready p l h y

theorem index_nat (req : Req v p l s) :
    (s.getReg .x11).toNat = treeNumber p l := by
  rw [index_eq req,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  have eq : treeNumber p l = upperDigits p (layerNumber l).castSucc := by cases l <;> rfl
  rw [eq]
  exact upper_bound _ _

def Back (h : Hash) (v : MachineState) (p : Place) (l : Layer) (y : ℕ)
    (s t : MachineState) : Prop :=
  (∃ n, Prefix image h (stop l) (start v p y l) t n ∧ n + 7000 ≤ CYCLE_LIMIT) ∧
    Preserved s t

theorem back_of_run {I : Inputs} {qs rs : List Query} {tag : Option Heap}
    (a : Lead h v p l y s) (build : Retry.A5.Builder h l s r qs)
    (shared : Retry.A5.Shared l I r) {j : ℕ}
    (path : Prefix image h (stop l) r b j) (cap : j ≤ 10 + (403 + 74 * LowerFrames.length l))
    (seek : Retry.A5.SeekEntry l I s r b)
    (run : LogHeap.Logical.Traverse.FinishRun l I h H₀ b tag rs t) :
    Back h v p l y s t := by
  obtain ⟨n,pre,lim⟩ := a.1
  obtain ⟨i,leaf,_,size⟩ := build.path
  obtain ⟨k,tail,_,cost⟩ := run.path
  have room := (seek.caller shared a.2.1.pad).2
  have price := Retry.request_room p l
  have bound : Retry.reportSteps l ≤ 721000000 := by cases l <;> decide
  have enough : 5523 + 721000000 + 7000 ≤ CYCLE_LIMIT := by decide +kernel
  exact ⟨⟨_,pre.trans (leaf.trans (path.trans tail)),by omega⟩,seek.frame.trans run.frame⟩
end
section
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
end
section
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

open Alias29.U2752.KeygenPath (queryTrace)
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.SignRows (AddressStages Within within_mono)
open Uniform2752.SignRows.Record (replay)
open Uniform2752.Reuse.Mask (Addr)
open Uniform2752.Asked (projected restrict_eval)
open Uniform2752.GiveUp.LogRows (Reached)
variable {sk : SecretKey} {m : Message} {sa : Salt} {a : BitVec 256}
    {tree : MachineState} {mark : Mark}

theorem self_cover {α : Type} (h : Hash) (f : OracleComp HashSpec α) :
    Within {q | q ∈ queryTrace h f} h f := by
  induction f using OracleComp.inductionOn with
  | pure => trivial
  | query_bind q k ih =>
    change q ∈ q :: queryTrace h (k (h q)) ∧
      Within {x | x ∈ q :: queryTrace h (k (h q))} h (k (h q))
    exact ⟨(List.mem_cons_self ..),within_mono (fun _ hx => List.mem_cons_of_mem _ hx) _ (ih (h q))⟩

-- SignLogOwnerReferenceCarry2752.md
theorem recordBoundEvery {L : Type} (p : Place) (l : Layer)
    (u : Addr) (f : L → Place) (i j : L)
    (base : f i = basePlace p l) (chosen : f j = chosenAt p l) (y : ℕ)
    (ready : LogCap.Ready (initialState sub .sign (sk,m)) tree h mark 0 0
      (evalWithAnswerFn h (launch sk m))) :
    let stage := evalWithAnswerFn h (AddressStages.selectLeaf (segment sk m u
      (fun v => fromLeaf (fun x => run v l y (f x)) i l)) j)
    stage.2.1 = true → stage.2.2 < Lower.divisor (lower l) := by
  intro stage ok
  let H := projected (permitted u) h
  let F := run (evalWithAnswerFn h (launch sk m)) l y (basePlace p l)
  let G := (evalWithAnswerFn H (Uniform2752.SignRows.Record.run F (fun _ => 0))).2
  have success : (evalWithAnswerFn H F).1.pc = successPC l := by
    unfold F
    rw [← base]
    exact of_decide_eq_true ((flag u f i j l y sk m h).symm.trans ok)
  have again : evalWithAnswerFn G F = evalWithAnswerFn H F :=
    Uniform2752.SignRows.Record.replay H F (fun _ => 0) F (self_cover H F)
  have yes : (evalWithAnswerFn G F).1.pc = successPC l := by rw [again,success]
  have b := pairedBoundEvery ready p l G y yes
  simp only [stage,AddressStages.select_eval,segment,evalWithAnswerFn_bind,restrict_eval,
    fromLeaf,evalWithAnswerFn_pure,base,chosen]
  exact b

theorem record_bound {L : Type} (p : Place) (l : Layer) (low : l ≠ .ht0)
    (u : Addr) (f : L → Place) (i j : L)
    (base : f i = basePlace p l) (chosen : f j = chosenAt p l) (y : ℕ)
    (ready : LogCap.Ready (initialState sub .sign (sk,m)) tree h mark 0 0
      (evalWithAnswerFn h (launch sk m))) :
    let stage := evalWithAnswerFn h (AddressStages.selectLeaf (segment sk m u
      (fun v => fromLeaf (fun x => run v l y (f x)) i l)) j)
    stage.2.1 = true → stage.2.2 < Lower.divisor (lower l) :=
  recordBoundEvery p l u f i j base chosen y ready

theorem previous_bound (ready : LogCap.Ready (initialState sub .sign (sk,m)) tree h mark 0 0
      (evalWithAnswerFn h (launch sk m)))
    (reach : Uniform2752.GiveUp.LogRows.Reached (rowIndex l) p (S sk m sa a) h) :
    rowTarget sk m sa a h p l < newCT (rowIndex l).val := by
  cases l with
  | ht2 => decide
  | ht1 =>
    exact record_bound p .ht2 (by intro e; cases e) (.top p.2.2.2) (fun x => (0,0,x,p.2.2.2))
      0 p.2.2.1 rfl rfl 0 ready (reach.third (by decide))
  | ht0 =>
    exact record_bound p .ht1 (by intro e; cases e) (.suffix p.2.2) (fun x => (0,x,p.2.2))
      0 p.2.1 rfl rfl ((S sk m sa a).r3 h p).2.2 ready (reach.second (by decide))
end
end Alias29.U2752.SignerLog.Scan.TargetStages.Carry
