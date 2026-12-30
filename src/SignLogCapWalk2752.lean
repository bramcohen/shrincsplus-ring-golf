import SignLogCapWin2752
import SignLogOfferBuilder2752

/-! See docs/reduction/SignLogCapWalk2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.Offers
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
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
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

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

#print axioms ordered_win
#print axioms request_win

end Alias29.U2752.SignerLog.Scan.Offers
