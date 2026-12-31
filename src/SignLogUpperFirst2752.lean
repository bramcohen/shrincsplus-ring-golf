import SignLogUpperOrdered2752

/-! See SignLogUpperPredict2752.md. -/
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

#print axioms spine
#print axioms initial_shape
#print axioms tip_entry
#print axioms orderedAfter_of_predicts
end Alias29.U2752.LogHeap.Logical.Upper
