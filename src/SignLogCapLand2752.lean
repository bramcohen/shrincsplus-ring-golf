import SignLogCapGate2752
import SignLogOfferLoop2752
import SignLogOfferBuilder2752
import SignLogPathCut2752

namespace Alias29.U2752.SignerLog.Scan.Offers
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Attached (Layer)
open Attached.Route.LowerCall (parent link Environment Stop End Again slots kept)
open Stores.UpperOffer (count query)
open Stores.UpperOffer.Callback (Veto)
open TargetStages (stop)
open TargetStages.Issue (Prefix TracePrefix)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Uniform2752.GiveUp.DirectRows (strictHit matchOffer)
open Alias29.Shortage (Ans)
open Alias29.SearchCost (lost)
variable {ι : Type} {l : Layer} {s t : MachineState} {h : Hash} {p : Place}
    {c : Fin (newCT (parent l).idx)} {f : ι → Ans} {x : ι} {xs : List ι}

def Wins {i : ℕ} (c : Fin (newCT i)) (f : ι → Ans) (xs : List ι) (s : MachineState) :=
  lost (strictHit c) (matchOffer c) f xs (14-pad s) = false

private theorem debit_slots (more : count s ≠ 0) (debit : count t = count s - 1) :
    slots t + 1 = slots s := by
  have le : 1 ≤ slots s := by
    apply Nat.pos_of_ne_zero
    intro e
    exact more (BitVec.eq_of_toNat_eq e)
  unfold Attached.Route.LowerCall.slots at le ⊢
  rw [debit,BitVec.toNat_sub_of_le (show (1 : BitVec 32) ≤ count s from le),
    show (1 : BitVec 32).toNat = 1 from rfl]
  omega

theorem winning (env : Environment l s) (start : Stop p l s)
    (pc : s.pc = (parent l).base) (good : ¬ Veto s)
    (carry : (s.getMem 0x18f0).toNat = c.val) (small : pad s < 14)
    (size : (x::xs).length ≤ slots s) (answer : h (query (parent l) s) = f x)
    (win : Wins c f (x::xs) s) :
    ∃ t k, Prefix image h (stop l) s t k ∧
      TracePrefix h (stop l) s t k [query (parent l) s] ∧ k ≤ 12244 ∧
      ((End p l s t ∧ t.getReg .x10 = 1) ∨
        (Again h l s t ∧ xs.length ≤ slots t ∧ pad t < 14 ∧ Wins c f xs t)) := by
  rw [List.length_cons] at size
  have more : count s ≠ 0 := by
    intro zero
    unfold Attached.Route.LowerCall.slots at size
    rw [zero,show (0 : BitVec 32).toNat = 0 from rfl] at size
    omega
  have pair := start.pair pc more
  obtain ⟨u,p0,q0,_,out⟩ := priced_enter h pc start.ctrl env.state more pair
  obtain ⟨v,j,b,body,d,cap,_,_⟩ := OfferPath.afterAnswer l out env.state
    (allCounts.tables env.tab (parent l))
  obtain ⟨p1,q1⟩ := body.run.sound h
  obtain ⟨t,k,p2,q2,last,result⟩ := decision_return h d env.link pair
  have steps := body.bound
  refine ⟨t,_,p0.trans (p1.trans p2),q0.trans (q1.trans q2),by omega,?_⟩
  have test := LogCap.Gate.upper (f := f) (x := x) (xs := xs) (parent l) c carry small win
  rw [← answer] at test
  rcases result with ⟨four,_⟩ | done
  · rcases test with yes | ⟨no,_⟩
    · exact absurd (four.symm.trans yes) (by decide)
    · exact absurd (four.symm.trans no) (by decide)
  have debit := debit_slots more done.debit
  cases done.exit with
  | stop four _ =>
    rcases test with yes | ⟨no,_⟩
    · exact absurd (four.symm.trans yes) (by decide)
    · exact absurd (four.symm.trans no) (by decide)
  | last no empty _ =>
    rcases test with yes | ⟨_,nonempty,_⟩
    · exact absurd (no.symm.trans yes) (by decide)
    have zero : slots t = 0 := by unfold Attached.Route.LowerCall.slots; rw [done.debit,empty] <;> rfl
    cases xs with
    | nil => exact absurd rfl nonempty
    | cons => rw [List.length_cons] at size; omega
  | veto _ bad _ => exact absurd bad good
  | select _ ok back _ =>
    obtain ⟨pairs,path⟩ := start.path pc more ok
    exact .inl ⟨⟨back.1.trans (link l),.inl back.2,done.base,kept done,
      fun _ => ⟨pairs,path.picked done back⟩⟩,back.2⟩
  | resume no avail go =>
    rcases test with yes | ⟨_,_,room,rest⟩
    · exact absurd (no.symm.trans yes) (by decide)
    refine .inr ⟨⟨done,go,done.debit.symm ▸ avail,pc⟩,by omega,?_,?_⟩
    · unfold pad
      rw [done.pad]
      exact room
    · unfold Wins pad
      rw [done.pad]
      exact rest
end

section
open Attached (Layer resultPC)
open Attached.Route (Report Request)
open Attached.Route.LowerCall (parent Environment Stop End Again slots kept Transfer Preserved)
open Stores.UpperOffer (query)
open Stores.UpperOffer.Callback (Veto)
open TargetStages (stop)
open TargetStages.Issue (Prefix)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Alias29.Shortage (Ans)
open Alias29.SearchCost (lost)
open Uniform2752.GiveUp.DirectRows (strictHit matchOffer)
variable {ι : Type} {l : Layer} {s t : MachineState} {h : Hash} {p : Place}
    {c : Fin (newCT (parent l).idx)} {f : ι → Ans} {xs : List ι}
    {I : MachineState → ℕ → List ι → Prop} {b : ℕ}

def Ordered (h : Hash) (p : Place) (l : Layer) (c : Fin (newCT (parent l).idx))
    (f : ι → Ans) (I : MachineState → ℕ → List ι → Prop) : Prop :=
  ∀ s b x xs, I s b (x::xs) → Environment l s →
    ∃ u n left, Prefix image h (stop l) s u n ∧ n + left ≤ b ∧
      Transfer s u ∧ pad u = pad s ∧ Stop p l u ∧ u.pc = (parent l).base ∧
      ¬ Veto u ∧ (u.getMem 0x18f0).toNat = c.val ∧ h (query (parent l) u) = f x ∧
      ∀ v, Again h l u v → I v left xs

theorem ordered_win (order : Ordered h p l c f I) (init : I s b xs)
    (env : Environment l s) (small : pad s < 14) (size : xs.length ≤ slots s)
    (win : Wins c f xs s) :
    ∃ t k, Prefix image h (stop l) s t k ∧ k ≤ b + 12244 * xs.length ∧
      End p l s t ∧ t.getReg .x10 = 1 := by
  induction xs generalizing s b with
  | nil => simp [Wins,lost] at win
  | cons x xs ih =>
    obtain ⟨u,n,left,front,budget,tr,eq,atOffer,pc,good,carry,answer,next⟩ :=
      order s b x xs init env
    have here := tr.env env
    have ok : Wins c f (x::xs) u := by unfold Wins; rw [eq]; exact win
    obtain ⟨v,j,step,_,bound,res⟩ := winning here atOffer pc good carry
      (eq.trans_lt small) (by rw [tr.slots_eq]; exact size) answer ok
    rw [List.length_cons]
    rcases res with ⟨done,hit⟩ | ⟨again,cap,room,rest⟩
    · exact ⟨v,_,front.trans step,by omega,done.pre tr.frame,hit⟩
    obtain ⟨t,k,tail,lim,done,hit⟩ := ih (next v again) (again.env here) room cap rest
    exact ⟨t,_,(front.trans step).trans tail,by omega,
      done.pre (tr.frame.trans (kept again.done)),hit⟩

def OrderedAfter (h : Hash) (p : Place) (l : Layer) (c : Fin (newCT (parent l).idx))
    (f : ι → Ans) (xs : List ι) (s : MachineState) : Prop :=
  ∀ u v, LowerFrames.Leaf l (resultPC l) s u → Leaf.Built l h u v →
    ∀ w, LogHeap.First l v w → ∃ I b, Ordered h p l c f I ∧ I w b xs ∧
      40 + PathWindow.setupCost l + b ≤ 2 * totalRecords l + work l

theorem request_win {old decoded : MachineState} {n k : ℕ}
    (req : Request LogCap.extra old decoded p n k l s) (tab : allCounts (Bitmap.mem s))
    (order : OrderedAfter h p l c f xs s) (size : xs.length ≤ credit l)
    (win : lost (strictHit c) (matchOffer c) f xs 14 = false) :
    ∃ t j, Prefix image h (stop l) s t j ∧ j ≤ 4 + leafSteps l + fuel l ∧
      Report LogCap.extra p l s t ∧ t.getReg .x10 = 1 ∧ Preserved s t := by
  obtain ⟨u,v,lead,built,first⟩ := builder_span req h
  obtain ⟨pc,env,zero,keep⟩ := after_builder req tab lead built
  obtain ⟨w,setup,ready,here,small⟩ := begin_search h pc env zero
  obtain ⟨I,b,scan,init,limit⟩ := order u v lead built w ready
  have cap : xs.length ≤ slots w := by rw [initial_slots ready]; exact size
  have ok : Wins c f xs w := by unfold Wins; rw [small]; exact win
  obtain ⟨t,j,path,bound,done,hit⟩ := ordered_win scan init here (by omega) cap ok
  have out := done.pre (keep.trans (installed ready))
  obtain ⟨m,_,pre,_,a⟩ := first.path
  obtain ⟨r,_,start,_,d⟩ := setup.path
  refine ⟨t,_,(pre.trans start).trans path,?_,out.report extra_safe,hit,out.frame⟩
  unfold fuel
  omega
end

section
open Attached (Layer lower)
open Attached.Route (Request row)
open Attached.Route.LowerCall (parent)
open TargetStages (stop successPC)
open TargetStages.Issue (Prefix TreePath treeRun)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Alias29.Shortage (Ans)
open Alias29.SearchCost (lost)
open Uniform2752.GiveUp.DirectRows (strictHit matchOffer)
variable {ι : Type} {l : Layer} {s : MachineState} {h : Hash} {p : Place}
    {c : Fin (newCT (parent l).idx)} {f : ι → Ans} {xs : List ι}

def Prepared (h : Hash) (p : Place) (l : Layer) (c : Fin (newCT (parent l).idx))
    (f : ι → Ans) (xs : List ι) (s : MachineState) : Prop :=
  ∃ t old decoded n k j, Prefix image h (stop l) s t j ∧ j ≤ 10000000 ∧
    Request LogCap.extra old decoded p n k l t ∧ allCounts (Bitmap.mem t) ∧
    OrderedAfter h p l c f xs t

theorem win_room (l : Layer) :
    10000000 + (4 + leafSteps l + fuel l) + (684*9+682) ≤ CYCLE_LIMIT := by
  have price := LowerLeaf.All.prices l
  unfold leafSteps
  cases l <;> simp only [Prod.mk.injEq] at price <;> rw [price.1,price.2] <;> decide +kernel

theorem Prepared.success (ready : Prepared h p l c f xs s) (size : xs.length ≤ credit l)
    (win : lost (strictHit c) (matchOffer c) f xs 14 = false) :
    (treeRun h s l).1.pc = successPC l := by
  obtain ⟨t,old,decoded,n,k,j,pre,limit,req,tab,order⟩ := ready
  obtain ⟨u,b,front,cost,back,hit,_⟩ := request_win req tab order size win
  have prev := req.toSaved.move back.frame back.base
  obtain ⟨cur,pairs,pick⟩ := back.selected hit
  have args := pick.inputs prev (cur.trans req.cursor)
  obtain ⟨v,d,path,tail,_⟩ := PathWindow.cut h args back.back hit
  have full : TreePath h l s v (j+b+d) :=
    ⟨(pre.trans front).trans path.path,path.pc⟩
  have depth := (Lower.depth_bound (lower l) (row p l)).2
  have total := win_room l
  have small : j+b+d ≤ CYCLE_LIMIT := by omega
  rw [(full.result small).1]
  exact path.pc

theorem Prepared.failure (ready : Prepared h p l c f xs s) (size : xs.length ≤ credit l)
    (miss : (treeRun h s l).1.pc ≠ successPC l) :
    lost (strictHit c) (matchOffer c) f xs 14 = true := by
  cases e : lost (strictHit c) (matchOffer c) f xs 14 with
  | true => rfl
  | false => exact absurd (ready.success size e) miss
end

end Alias29.U2752.SignerLog.Scan.Offers
