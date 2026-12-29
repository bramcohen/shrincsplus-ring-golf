import SignLogCapOwnerRest2752
import SignLogCapSweep2752

/-! See docs/reduction/SignLogCapLowerSweep2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.UpperOffer (Entry Snapshot Outside)
open Signer.Scan.Stores.UpperOffer.Callback (Away Unchanged Veto)
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (Again parent)
open SignerLog (image)
open SignerLog.Scan.Offers (Arrives boundary)
open SignerLog.Scan.OfferWire (lowerModel FieldsAt)
open SignerLog.Scan.TargetStages (basePlace)
open Uniform2752.GiveUp.LogRows.Orders (pack)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {h : Hash} {l : Layer} {p : Place} {c : Fin (newCT (parent l).idx)}
    {s u t : MachineState} {ps : List Word} {d : Word} {xs : List RowLabel}
    {x y : RowLabel} {b : Bool} {P : MachineState → Prop} {B : MachineState → List RowLabel → Prop}

structure LowerFrame (l : Layer) (p : Place) (c : Fin (newCT (parent l).idx))
    (s : MachineState) (ps : List Word) : Prop where
  node : s.getReg .x4 = 0x92040
  fields : FieldsAt s (basePlace p l)
  carry : (s.getMem 0x18f0).toNat = c.val
  others : ∀ q ∈ ps, Entry q
  twins : s.getReg .x26 = 0

theorem Routed.lower_fields (go : Routed (.lower l) s u b y x ps d xs)
    (f : LowerFrame l p c s ps) :
    ¬ Veto u ∧ (u.getMem 0x18f0).toNat = c.val ∧ FieldsAt u (basePlace p l) := by
  obtain ⟨_,_,_,mem,_⟩ := go.rest
  have fixed (w : Word) (hw : w ≠ 0x92058) : u.getMem w = s.getMem w := by
    have addr : alignToDword (Scan.cur s) = 0x92058 := by
      unfold Scan.cur
      rw [f.node]
      rfl
    exact (congrFun mem w).trans (MachineState.getMem_setMem_ne (fun e => hw (e.trans addr)))
  refine ⟨fun veto => veto.2 ((go.regs .x26 (by decide)).trans f.twins),?_,?_,?_⟩
  · rw [fixed _ (by decide)]
    exact f.carry
  · rw [fixed _ (by decide)]
    exact f.fields.pos
  · intro i
    rw [fixed _ (by fin_cases i <;> decide)]
    exact f.fields.digitAt i

theorem Routed.after_lower (go : Routed (.lower l) s u b y x ps d xs)
    (f : LowerFrame l p c s ps) (resume : Again h l u t) :
    ∃ q qs, ps = q::qs ∧ Scan.saved t = q+28 ∧ Scan.selected t = q+28 ∧
      Contents t (Scan.selected t) qs d xs := by
  refine go.after_call (n := 0xb2070) ?_ ?_
    (congrArg Snapshot.node resume.done.snapshot) ?_
  · intro w hw
    have e := f.others w hw
    unfold Entry at e
    unfold Room
    constructor <;> omega
  · intro w hw
    apply resume.done.frame
    · unfold Away Outside Unchanged
      refine ⟨by omega,by omega,by omega,?_⟩
      rintro rfl
      exact absurd hw (by decide)
    · rintro rfl
      exact absurd hw (by decide)
  · unfold Scan.cur
    rw [f.node]
    apply resume.done.frame
    · unfold Away Outside Unchanged
      decide
    · decide

def LowerSeek (h : Hash) (l : Layer) (p : Place) (c : Fin (newCT (parent l).idx))
    (b : Bool) (y : RowLabel) (B : MachineState → List RowLabel → Prop) : Prop :=
  ∀ s x xs, B s (x::xs) →
    ∃ w ps d, Arrives h l s w ∧ LowerFrame l p c w ps ∧
      Loaded (.lower l) w b y ps d (x::xs) ∧
      ∀ u, Routed (.lower l) w u b y x ps d xs →
        ∀ v, Again h l u v →
          ∀ q qs, ps = q::qs → Scan.saved v = q+28 → Scan.selected v = q+28 →
            Contents v (Scan.selected v) qs d xs → B v xs

theorem LowerSeek.sweep (walk : LowerSeek h l p c b y B) (endAt : ∀ s, B s [] → P s) :
    Sweep (lowerModel h p l c) h (boundary l) (fun x => pack (ordered b x y)) P B := by
  refine ⟨endAt,?_⟩
  intro s x xs start
  obtain ⟨w,ps,d,⟨i,pre⟩,frame,loaded,next⟩ := walk s x xs start
  refine ⟨enter (.lower l) w,ps,d,loaded.layout,loaded.bucket,?_⟩
  intro t k run limit out
  obtain ⟨u,n,path,_,route⟩ := loaded.route (h := h) run limit out
  obtain ⟨safe,carry,fields⟩ := route.lower_fields frame
  refine ⟨u,⟨⟨i+n,pre.trans path⟩,route.pc,safe,carry,fields,
    ordered b x y,rfl,route.limbs⟩,?_⟩
  intro v resume
  obtain ⟨q,qs,head,saved,sel,tail⟩ := route.after_lower frame resume
  exact next u route v resume q qs head saved sel tail

end Alias29.U2752.LogHeads.Bucket.Site
