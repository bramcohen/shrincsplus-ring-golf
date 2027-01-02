import SignLogCapMachine2752
import SignLogA5RecordBounds2752
import SignLogHeapInitialPrice2752
namespace Alias29.U2752.LogHeap.Logical.Upper
section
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
end
section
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

variable {ι : Type} {l : Layer} {I : Inputs} {h : Hash} {o s t : MachineState} {p : Place}
    {f : ι → Ans} {A : Config → List ι → Prop} {x : ι} {xs : List ι} {c : Config}

def Waiting (l : Layer) (I : Inputs) (o : MachineState) (A : Config → List ι → Prop)
    (s : MachineState) (b : ℕ) (xs : List ι) : Prop :=
  ∃ c, Entry l I c s ∧ A c xs ∧ Preserved o s ∧ s.getMem 0xb2008 = I.tree ∧
    potential l c.H + 59 * xs.length ≤ b

theorem Predicts.ordered (P : Predicts l I h o f A) {target : Fin (newCT (parent l).idx)}
    (carry : (o.getMem 0x18f0).toNat = target.val) (p : Place) :
    Offers.Ordered h p l target f (Waiting l I o A) := by
  rintro s b x xs ⟨c,a,front,frame,tree,budget⟩ _
  obtain ⟨z,t,k,head,done,hit,links,path,tr,pad,saved,cost⟩ := P.search a front
  obtain ⟨clear,read,next⟩ := P.emit z x xs t head done hit (frame.trans tr.frame)
  obtain ⟨u,jump,pc,rg,mem⟩ := hit.jump
  have same : Same u t := ⟨rg,mem⟩
  have hold : Preserved t u := fun q _ => same.mem q
  have tr' : Transfer s u :=
    ⟨(rg _).trans tr.base,(same.mem _).trans tr.saved,(same.mem _).trans tr.count,
      tr.frame.trans hold⟩
  have snap : regs u = regs t := by unfold regs; simp only [rg]
  let rest := potential l z.H + 59 * xs.length
  refine ⟨u,k+1,rest,path.trans (jump.sound h).1,?_,tr',?_,?_,pc,?_,?_,?_,?_⟩
  · rw [List.length_cons] at budget
    unfold rest
    omega
  · unfold Offers.pad
    rw [same.mem,pad]
  · obtain ⟨pairs,trail⟩ := trail_of_links p hit links
    exact ⟨(rg _).trans hit.real.regs.control,.inr pc,fun _ _ => snap ▸ hit.pair,
      fun _ _ _ => ⟨pairs,trail_congr trail rg mem⟩⟩
  · unfold Veto
    rw [snap]
    intro bad
    exact Bool.noConfusion (clear.symm.trans (hit.veto_iff.mp bad))
  · rw [(frame.trans tr'.frame) 0x18f0 (by unfold Safe; decide),carry]
  · rw [query_congr (parent l) same]
    exact read
  · intro v ag
    have sv := (same.mem 0xb2008).trans (saved.trans tree)
    have at0 := again_seek hit same ag sv
    refine ⟨⟨z.H,.seek,L₀⟩,⟨⟨⟨at0,trivial,hit.shape⟩,fun e => by cases e⟩,
      at0.real,links,?_⟩,next,(frame.trans tr'.frame).trans (Signer.Scan.Attached.Route.LowerCall.kept ag.done),
      (ag.done.frame _ (by unfold Away Signer.Scan.Stores.UpperOffer.Outside Unchanged; decide) (by decide)).trans sv,le_rfl⟩
    change (if z.H.top.cur ≠ 0 then (76 : ℤ) else 18) ≤ 76
    split <;> omega
end
section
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

variable {ι : Type} {l : Layer} {I : Inputs} {h : Hash} {o s t : MachineState} {p : Place}
    {f : ι → Ans} {A : Config → List ι → Prop} {x : ι} {xs : List ι} {c : Config}

open Signer.Scan.Attached (resultPC)

def blank (n : ℕ) : Heap := { H₀ with active := n }
def initial (l : Layer) : Config := ⟨blank (cut l),.tip,L₀⟩

theorem spine (l : Layer) (d : ℕ) (lt : 2^d < count l) :
    Shape l (blank (2^d)) none := by
  induction d with
  | zero => exact shape_zero l
  | succ d ih =>
    rw [Nat.pow_succ,Nat.mul_comm] at lt ⊢
    have hi : 2^d < count l := by omega
    change Shape l (blank (2^d)).descend none
    apply (ih hi).descend rfl
    intro ne
    change 2^d ≠ 1 at ne
    have pos : 0 < 2^d := Nat.two_pow_pos d
    exact cap_pos (by omega) hi

theorem initial_shape (l : Layer) : Shape l (initial l).H none := by
  obtain ⟨d,eq⟩ : ∃ d : ℕ, cut l = 2^d := by
    cases l <;> first | exact ⟨9,rfl⟩ | exact ⟨10,rfl⟩
  change Shape l (blank (cut l)) none
  rw [eq]
  exact spine l d (by rw [← eq]; cases l <;> decide)

theorem tip_entry (ready : LogHeap.First l s t) (stack : s.getReg .x2 = 0x18d0)
    (src : Source l I s) : Entry l I (initial l) t := by
  have r := start_real ready.toReady stack src
  have real : Realizes l I (initial l).H t :=
    ⟨r.static,r.finish,r.step,r.cur,r.room,r.root,r.recs,r.chains,r.triples,r.tree,
      ⟨r.regs.state,r.regs.control,r.regs.mode,r.regs.root,r.regs.batch,r.regs.packet,
        r.regs.size,r.regs.output,r.regs.veto,r.regs.radix⟩⟩
  have here : Here l I (initial l).H t := ⟨real,by cases l <;> decide,ready.frame⟩
  have tip : seekCase l (initial l).H = .tip := by cases l <;> decide
  exact ⟨⟨⟨⟨here,ready.pc,tip⟩,trivial,initial_shape l⟩,fun e => by cases e⟩,real,
    links_recs (fun _ => rfl) (links_zero l),by change (0 : ℤ) ≤ 76; decide⟩

theorem orderedAfter_of_predicts {target : Fin (newCT (parent l).idx)}
    (stack : s.getReg .x2 = 0x18d0) (carry : (s.getMem 0x18f0).toNat = target.val)
    (size : xs.length ≤ Offers.credit l)
    (predict : ∀ u v, LowerFrames.Leaf l (resultPC l) s u → SignerLog.Leaf.Built l h u v →
      ∃ I A, Source l I v ∧ Predicts l I h s f A ∧ A (initial l) xs) (p : Place) :
    Offers.OrderedAfter h p l target f xs s := by
  intro u v lead built w ready
  obtain ⟨I,A,src,P,front⟩ := predict u v lead built
  have stack' := built.stack.trans ((lead.kept .x2 (by decide)).trans stack)
  have pre : Preserved s v := by
    intro x safe
    refine (built.fixed x ?_).trans (lead.mem x ?_ ?_)
    · unfold LowerLeaf.All.Protected
      unfold Safe at safe
      omega
    · rintro rfl; exact absurd safe (by unfold Safe; decide)
    · rintro rfl; exact absurd safe (by unfold Safe; decide)
  have tree : w.getMem 0xb2008 = I.tree :=
    (ready.mem 0xb2008 (by decide) (by decide) (.inr (by cases l <;> decide))).trans src.1
  refine ⟨_,potential l H₀ + 59 * xs.length,P.ordered carry p,
    ⟨initial l,tip_entry ready stack' src,front,pre.trans (Offers.installed ready),tree,le_rfl⟩,?_⟩
  have room := initial_search_room l
  omega
end
end Alias29.U2752.LogHeap.Logical.Upper
