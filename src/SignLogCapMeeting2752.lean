import SignLogCapWalk2752

/-! See docs/reduction/SignLogCapMeeting2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.Offers
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached (Layer resultPC)
open Attached.Route.LowerCall (parent Environment Stop Again Transfer)
open Stores.UpperOffer (query)
open Stores.UpperOffer.Callback (Veto)
open TargetStages (stop)
open TargetStages.Issue (Prefix Endpoint)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Alias29.Shortage (Ans)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {ι : Type} {l : Layer} {s t u : MachineState} {h : Hash} {p : Place}
    {c : Fin (newCT (parent l).idx)} {f : ι → Ans} {xs : List ι}
    {I : MachineState → ℕ → ℕ → Prop} {J : MachineState → List ι → Prop}

def boundary (l : Layer) (s : MachineState) :=
  s.pc = (parent l).pc 55 ∨ s.pc = (parent l).base

def Arrives (h : Hash) (l : Layer) (s t : MachineState) : Prop :=
  ∃ n, Prefix image h (boundary l) s t n

theorem Arrives.unique (x : Arrives h l s t) (y : Arrives h l s u)
    (a : boundary l t) (b : boundary l u) : t = u := by
  obtain ⟨n,left⟩ := x
  obtain ⟨m,right⟩ := y
  have lrun := left.finish (Or.inl a) (Nat.le_max_left n m)
  have rrun := right.finish (Or.inl b) (Nat.le_max_right n m)
  exact congrArg Prod.fst (lrun.symm.trans rrun)

def FirstSearch (h : Hash) (p : Place) (l : Layer)
    (I : MachineState → ℕ → ℕ → Prop) : Prop :=
  ∀ s b o, I s b o → Environment l s →
    ∃ u c d left rest, Span h l s u c d (c+d) ∧ c + left ≤ b ∧ d + rest ≤ o ∧
      Transfer s u ∧ pad u = pad s ∧ Stop p l u ∧ Arrives h l s u ∧
      ∀ t, Again h l u t → I t left rest

theorem FirstSearch.search (a : FirstSearch h p l I) : Search h p l I := by
  intro s b o init env
  obtain ⟨u,c,d,x,y,path,cb,do',tr,eq,hit,_,next⟩ := a s b o init env
  exact ⟨u,c,d,x,y,path,cb,do',tr,eq,hit,next⟩

def Visits (h : Hash) (l : Layer) (c : Fin (newCT (parent l).idx)) (f : ι → Ans)
    (J : MachineState → List ι → Prop) : Prop :=
  ∀ s x xs, J s (x::xs) → Environment l s →
    ∃ u, Arrives h l s u ∧ u.pc = (parent l).base ∧ ¬ Veto u ∧
      (u.getMem 0x18f0).toNat = c.val ∧ h (query (parent l) u) = f x ∧
      ∀ v, Again h l u v → J v xs

def joint (I : MachineState → ℕ → ℕ → Prop) (J : MachineState → List ι → Prop)
    (s : MachineState) (k : ℕ) (xs : List ι) : Prop :=
  ∃ b o, k = b + o ∧ I s b o ∧ J s xs

theorem FirstSearch.ordered (a : FirstSearch h p l I) (v : Visits h l c f J) :
    Ordered h p l c f (joint I J) := by
  rintro s _ x xs ⟨b,o,rfl,init,seen⟩ env
  obtain ⟨u,d,e,left,rest,path,dc,ec,tr,eq,atStop,first,next⟩ := a s b o init env
  obtain ⟨t,actual,pc,ok,carry,answer,succ⟩ := v s x xs seen env
  have same : u = t := first.unique actual atStop.pc (.inr pc)
  subst t
  obtain ⟨j,_,pre,_,lim⟩ := path.path
  exact ⟨u,j,left+rest,pre,by omega,tr,eq,atStop,pc,ok,carry,answer,
    fun w again => ⟨left,rest,rfl,next w again,succ w again⟩⟩

def FirstAfter (h : Hash) (p : Place) (l : Layer) (s : MachineState) : Prop :=
  ∀ u v, LowerFrames.Leaf l (resultPC l) s u → Leaf.Built l h u v →
    ∃ I, FirstSearch h p l I ∧ ∀ w, LogHeap.First l v w →
      ∃ b o, I w b o ∧ b ≤ 2*totalRecords l ∧ 40 + PathWindow.setupCost l + o ≤ work l

def VisitsAfter (h : Hash) (l : Layer) (c : Fin (newCT (parent l).idx))
    (f : ι → Ans) (xs : List ι) (s : MachineState) : Prop :=
  ∀ u v, LowerFrames.Leaf l (resultPC l) s u → Leaf.Built l h u v →
    ∀ w, LogHeap.First l v w → ∃ J, Visits h l c f J ∧ J w xs

theorem FirstAfter.ordered (a : FirstAfter h p l s) (trace : VisitsAfter h l c f xs s) :
    OrderedAfter h p l c f xs s := by
  intro u v lead built w installed
  obtain ⟨I,search,init⟩ := a u v lead built
  obtain ⟨b,o,start,blocks,cycles⟩ := init w installed
  obtain ⟨J,visit,seen⟩ := trace u v lead built w installed
  exact ⟨joint I J,b+o,search.ordered visit,⟨b,o,rfl,start,seen⟩,by omega⟩

end Alias29.U2752.SignerLog.Scan.Offers
