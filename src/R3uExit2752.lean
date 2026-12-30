import R3uRows2752
import SignLogUpperFirst2752
import SignLogCapLand2752

/-! See R3uIssue2752.md. -/
noncomputable section
namespace Alias29.U2752.LogHeap.Logical.Upper
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer resultPC)
open Signer.Scan.Attached.Route (Request)
open Signer.Scan.Attached.Route.LowerCall (parent Environment slots)
open SignerLog.Scan
open SignerLog.Scan.TargetStages (stop successPC missPC)
open SignerLog.Scan.TargetStages.Issue (Prefix)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Uniform2752.GiveUp.LogRows.Orders (Index Label pack Root)
open Uniform2752.GiveUp.DirectRows (strictHit matchOffer)
open Alias29.SearchCost (lost)
open Alias29.Shortage (Ans)
open Traverse
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {l : Layer} {I : Inputs} {h : Hash} {p : Place}
  {o s v w u old decoded : MachineState} {n k m : ℕ}
  {c : Fin (newCT (parent l).idx)} {f : Index → Ans} {xs : List Index}

theorem distinct_exit {t : MachineState}
    (good : Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) w t n) (hit : t.pc = successPC l)
    (bad : Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) w u m) (miss : u.pc = missPC l) : False := by
  have a := good.finish (.inl (.inl hit)) (Nat.le_add_right n m)
  have b := bad.finish (.inl (.inr (.inl miss))) (Nat.le_add_left m n)
  have same : t = u := congrArg Prod.fst (a.symm.trans b)
  have impossible : successPC l = missPC l :=
    hit.symm.trans ((congrArg (fun z : MachineState => z.pc) same).trans miss)
  cases l <;> exact absurd impossible (by decide)

theorem installed_no_miss
    (req : Request LogCap.extra old decoded p n k l o)
    (tab : Signer.Scan.allCounts (Signer.Scan.Bitmap.mem o))
    (lead : LowerFrames.Leaf l (resultPC l) o s) (built : SignerLog.Leaf.Built l h s v)
    (ready : LogHeap.First l v w) (src : Source l I v)
    (carry : (o.getMem 0x18f0).toNat = c.val) (size : xs.length ≤ Offers.credit l)
    {A : Config → List Index → Prop} (pred : Predicts l I h o f A)
    (front : A (initial l) xs)
    (win : lost (strictHit c) (matchOffer c) f xs 14 = false)
    (bad : Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) w u m) (miss : u.pc = missPC l) : False := by
  obtain ⟨_,env,zero,pre⟩ := Offers.after_builder req tab lead built
  have frame := Offers.installed ready
  have saved := ready.mem 0xb2000 (by decide) (by decide) (.inr (by cases l <;> decide))
  have here : Environment l w :=
    ⟨ready.state.trans env.state,saved.trans env.link,frame.counts env.tab⟩
  have tree : w.getMem 0xb2008 = I.tree :=
    (ready.mem 0xb2008 (by decide) (by decide) (.inr (by cases l <;> decide))).trans src.1
  have start : Waiting l I o A w (potential l H₀ + 59 * xs.length) xs :=
    ⟨initial l,tip_entry ready env.state src,front,pre.trans frame,tree,le_rfl⟩
  have pad := (Offers.installed_pad ready).trans zero
  have cap : xs.length ≤ slots w := by rw [Offers.initial_slots ready]; exact size
  have ok : Offers.Wins c f xs w := by unfold Offers.Wins; rw [pad]; exact win
  obtain ⟨t,j,path,_,done,hit⟩ :=
    Offers.ordered_win (pred.ordered carry p) start here (by omega) cap ok
  have back := (done.pre (pre.trans frame)).report Offers.extra_safe
  have prev := req.toSaved.move back.frame back.base
  obtain ⟨cur,pairs,pick⟩ := back.selected hit
  have args := pick.inputs prev (cur.trans req.cursor)
  obtain ⟨z,d,tail,_,_⟩ := PathWindow.cut h args back.back hit
  exact distinct_exit (path.trans tail.path) tail.pc bad miss

#print axioms distinct_exit
#print axioms installed_no_miss
end Alias29.U2752.LogHeap.Logical.Upper
end
