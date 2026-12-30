import ReaderRoundCallback2752

/-! One logical search and its physical callback segment. See ReaderRounds2752.md. -/
namespace Alias29.U2752.LogHeap.Logical.Traverse
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer resultPC)
open Signer.Scan.Attached.Route.LowerCall (parent slots Safe)
open Signer.Scan.Stores.UpperOffer (query regs)
open Signer.Scan.Stores.UpperOffer.Callback (Veto)
open SignerLog.Scan.Offers (RootAction rootAction sameCallback)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {l : Layer} {I : Inputs} {h g : Hash} {H G K : Heap}
    {s t u v a b c z : MachineState} {j k n m : ℕ}
    {qs rs xs ys : List Query}


def RoundSearch (l : Layer) (I : Inputs) (h : Hash) (H G : Heap)
    (s t : MachineState) (qs : List Query) : Prop :=
  let start : Config := ⟨H,.seek,L₀⟩
  ∃ n, ((succ l I h)^[n] start).phase = .stopped ∧
    (∀ m < n, ((succ l I h)^[m] start).phase ≠ .stopped) ∧
    ((succ l I h)^[n] start).H = G ∧ trail l I h start n = qs ∧
    ∃ d, StepFrame h s t qs d

theorem RoundSearch.sync (left : RoundSearch l I h H G s t xs)
    (right : RoundSearch l I g H K a b ys)
    (sd : Side l s a) (common : SharedAnswers h g xs ys) :
    G = K ∧ xs = ys ∧ Side l t b := by
  obtain ⟨n,done,early,heap,trace,d,frame⟩ := left
  obtain ⟨m,last,first,heap',trace',d',frame'⟩ := right
  have shared := common
  rw [← trace,← trace'] at shared
  obtain ⟨_,calls,config⟩ := two_hash (l := l) (I := I) (h₁ := h) (h₂ := g)
    ⟨H,.seek,L₀⟩ done early last first shared
  exact ⟨heap.symm.trans ((congrArg Config.H config).trans heap'),
    trace.symm.trans (calls.trans trace'),frame.sideAcross frame' sd⟩

inductive AfterSearch (l : Layer) (I : Inputs) (h : Hash) (G : Heap)
    (t : MachineState) : List Query → MachineState → Turn → Prop
  | miss {v} (inactive : G.active ≠ 1) :
      AfterSearch l I h G t [] v (.done none)
  | hit {u v j} (root : RootHit l I G t) (action : RootAction h l t u v j) :
      AfterSearch l I h G t [query (parent l) t] v (turn G v)

variable {x y : Turn}

theorem AfterSearch.sync (left : AfterSearch l I h G t qs v x)
    (right : AfterSearch l I g G b rs z y)
    (sd : Side l t b) (common : SharedAnswers h g qs rs) :
    qs = rs ∧ x = y ∧ (x = .more → Side l v z) := by
  cases left with
  | miss inactive =>
    cases right with
    | miss => exact ⟨rfl,rfl,fun e => by cases e⟩
    | hit root => exact (inactive root.act).elim
  | hit root action =>
    cases right with
    | miss inactive => exact (inactive root.act).elim
    | hit root' action' =>
      obtain ⟨eq,mode,side⟩ := callbackAcross root root' action action' sd common
      exact ⟨by rw [eq],mode,side⟩

def OneRound (l : Layer) (I : Inputs) (h : Hash) (H : Heap) (s : MachineState)
    (G : Heap) (qs : List Query) (v : MachineState) (mode : Turn) : Prop :=
  ∃ t xs ys, RoundSearch l I h H G s t xs ∧ AfterSearch l I h G t ys v mode ∧
    qs = xs ++ ys

theorem OneRound.sync (left : OneRound l I h H s G qs v x)
    (right : OneRound l I g H a K rs z y)
    (sd : Side l s a) (common : SharedAnswers h g qs rs) :
    G = K ∧ qs = rs ∧ x = y ∧ (x = .more → Side l v z) := by
  obtain ⟨t,xs,ys,search,finish,rfl⟩ := left
  obtain ⟨b,ps,ds,search',finish',rfl⟩ := right
  obtain ⟨rfl,rfl,side⟩ := search.sync search' sd common.first
  obtain ⟨rfl,mode,nextSide⟩ := finish.sync finish' side common.last
  exact ⟨rfl,rfl,mode,nextSide⟩

#print axioms RoundSearch.sync
#print axioms AfterSearch.sync
#print axioms OneRound.sync
end Alias29.U2752.LogHeap.Logical.Traverse
