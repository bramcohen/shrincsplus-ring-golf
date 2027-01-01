import SignLogCapMachine2752
import SignLogA5RecordBounds2752
import SignLogHeapInitialPrice2752

/-! Predicting the next root offer. See SignLogUpperPredict2752.md. -/
namespace Alias29.U2752.LogHeap.Logical.Upper
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (parent Transfer Preserved Stop Again kept Safe)
open Signer.Scan.Stores.UpperOffer (query regs Outside)
open Signer.Scan.Stores.UpperOffer.Callback (Veto Away Unchanged)
open SignerLog.Scan
open SignerLog.Scan.TargetStages (stop)
open SignerLog.Scan.TargetStages.Issue (Prefix)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Alias29.Shortage (Ans)
open LowerFrames (w count cut choose)
open Traverse
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

structure Predicts {ι : Type} (l : Layer) (I : Inputs) (h : Hash) (o : MachineState)
    (f : ι → Ans) (A : Config → List ι → Prop) : Prop where
  step : ∀ c s x xs, Live l I c s → c.phase ≠ .stopped → A c (x::xs) →
    A (succ l I h c) (x::xs)
  root : ∀ c x xs, A c (x::xs) → c.phase = .stopped → c.H.active = 1
  emit : ∀ c x xs t, A c (x::xs) → c.phase = .stopped →
    RootHit l I c.H t → Preserved o t →
    c.H.veto = false ∧ h (query (parent l) t) = f x ∧ A ⟨c.H,.seek,L₀⟩ xs

def energy (l : Layer) (c : Config) : ℤ :=
  c.L.steps + kappa l c + 26 * (freeSlots l c.H : ℤ)

structure Entry (l : Layer) (I : Inputs) (c : Config) (s : MachineState) : Prop where
  live : Live l I c s
  real : Realizes l I c.H s
  links : Links l c.H
  cost : chi c ≤ 76

variable {ι : Type} {l : Layer} {I : Inputs} {h : Hash} {o s t : MachineState} {p : Place}
    {f : ι → Ans} {A : Config → List ι → Prop} {x : ι} {xs : List ι} {c : Config}

theorem energy_start (a : Entry l I c s) :
    energy l c ≤ (c.L.steps : ℤ) + potential l c.H + 76 := by
  have bound := a.cost
  unfold energy kappa potential loopPot
  push_cast
  omega

theorem energy_end (l : Layer) (done : c.phase = .stopped) (root : c.H.active = 1) :
    energy l c = (c.L.steps : ℤ) + potential l c.H + 18 := by
  have e : chi c = 18 := by simp [chi,done,root]
  unfold energy kappa potential loopPot
  rw [e,root,Nat.log_one_right]
  push_cast
  omega

theorem energy_step (a : Live l I c s) (go : c.phase ≠ .stopped)
    (ok : (succ l I h c).phase = .stopped → (succ l I h c).H.active = 1) :
    energy l (succ l I h c) ≤ energy l c := by
  have bound := cost_step (h := h) a.1 go
  have free := free_mono (h := h) a.1.1 go
  have good : ¬ ((succ l I h c).phase = .stopped ∧ (succ l I h c).H.active ≠ 1) :=
    fun bad => bad.2 (ok bad.1)
  rw [if_neg good] at bound
  unfold energy
  omega

theorem Predicts.reach (P : Predicts l I h o f A) (a : Entry l I c s) (front : A c (x::xs))
    {n : ℕ} (early : ∀ m < n, ((succ l I h)^[m] c).phase ≠ .stopped) :
    let u := (succ l I h)^[n] c
    A u (x::xs) ∧ Links l u.H ∧ energy l u ≤ energy l c := by
  let D := detPhases (I := I) (h := h) (Offer := RootHit l I) (books_true l) (fun _ _ z => z)
  let prop := fun u : Config => A u (x::xs) ∧ Links l u.H ∧ energy l u ≤ energy l c
  have step : ∀ b v, Live l I b v → b.phase ≠ .stopped → prop b → prop (succ l I h b) := by
    rintro b v live go ⟨head,links,le⟩
    have head' := P.step b v x xs live go head
    exact ⟨head',links_step (h := h) live.1.1 go links,
      le_trans (energy_step live go (P.root _ _ _ head')) le⟩
  exact (D.reach prop step (c := c) (s := s) a.live ⟨front,a.links,le_rfl⟩ early n le_rfl).1

theorem Predicts.search (P : Predicts l I h o f A) (a : Entry l I c s) (front : A c (x::xs)) :
    ∃ z t k, A z (x::xs) ∧ z.phase = .stopped ∧ RootHit l I z.H t ∧ Links l z.H ∧
      Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t k ∧ Transfer s t ∧
      t.getMem 0x18f8 = s.getMem 0x18f8 ∧ t.getMem 0xb2008 = s.getMem 0xb2008 ∧
      k + potential l z.H ≤ potential l c.H + 58 := by
  let D := detPhases (I := I) (h := h) (Offer := RootHit l I) (books_true l) (fun _ _ z => z)
  obtain ⟨n,_,_,done,early,_⟩ := D.run c s a.live
  let z := (succ l I h)^[n] c
  change z.phase = .stopped at done
  have rules : FrameRules l I h (RootHit l I) (fun _ _ => True) :=
    step_frame (books_true l) (fun _ _ r => r)
  obtain ⟨t,k,live,path,_,fr,cap⟩ := frame_prefix rules n c a.live early
  obtain ⟨head,links,le⟩ := P.reach a front (n := n) early
  have root := P.root z x xs head done
  have hit : RootHit l I z.H t := live.2 done root
  obtain ⟨link,tree,num⟩ := fr.1.saved
  refine ⟨z,t,k,head,done,hit,links,path,
    ⟨hit.real.regs.state.trans a.real.regs.state.symm,link,num,fr.2.1⟩,fr.2.2.1,tree,?_⟩
  have bound : energy l z ≤ (c.L.steps : ℤ) + potential l c.H + 76 :=
    le_trans le (energy_start a)
  rw [energy_end l done root] at bound
  change k + c.L.steps ≤ z.L.steps at cap
  omega

#print axioms energy_start
#print axioms energy_end
#print axioms energy_step
#print axioms Predicts.reach
#print axioms Predicts.search
end Alias29.U2752.LogHeap.Logical.Upper
