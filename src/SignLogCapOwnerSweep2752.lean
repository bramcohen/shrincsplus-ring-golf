import SignLogCapOwnerRest2752
import SignLogCapSweep2752

/-! See docs/reduction/SignLogCapOwnerSweep2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.OwnerOffer (Tree query)
open Signer.Scan.Stores.OwnerOffer.Callback (Done Resume)
open LogCap.OwnerPass (pad slots)
open SignerLog (image)
open SignerLog.Scan.OfferWire (ownerModel)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Uniform2752.GiveUp.LogRows.Orders (pack)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {h : Hash} {l : Tree} {p : Place} {c : Fin (newCT 0)}
    {y : RowLabel} {b : Bool} {J : MachineState → Prop}
    {P : MachineState × ℕ → Prop} {B : MachineState × ℕ → List RowLabel → Prop}

def OwnerSeek (h : Hash) (l : Tree) (p : Place) (c : Fin (newCT 0))
    (J : MachineState → Prop) (b : Bool) (y : RowLabel)
    (B : MachineState × ℕ → List RowLabel → Prop) : Prop :=
  ∀ s x xs, B s (x::xs) →
    ∃ w ps d i left, Prefix image h ownerStop s.1 w i ∧ i+19+left ≤ s.2 ∧
      pad w = pad s.1 ∧ slots w = slots s.1 ∧ OwnerFrame l p c w ps ∧
      Loaded (.owner l) w b y ps d (x::xs) ∧
      ∀ u, Routed (.owner l) w u b y x ps d xs → OwnerKept l p c w u →
        J u ∧ ∀ v, Done l u v (h (query u)) → Resume l u v →
          ∀ q qs, ps = q::qs → Scan.saved v = q+28 → Scan.selected v = q+28 →
            Contents v (Scan.selected v) qs d xs → B (v,left) xs

theorem OwnerSeek.sweep (walk : OwnerSeek h l p c J b y B) (endAt : ∀ s, B s [] → P s) :
    Sweep (ownerModel h p l c J) h ownerStop (fun x => pack (ordered b x y)) P B := by
  refine ⟨endAt,?_⟩
  intro s x xs start
  obtain ⟨w,ps,d,i,left,pre,budget,same,credit,frame,loaded,step⟩ := walk s x xs start
  refine ⟨enter (.owner l) w,ps,d,loaded.layout,loaded.bucket,?_⟩
  intro t k run limit out
  obtain ⟨u,n,path,bound,route⟩ := loaded.route (h := h) run limit out
  have kept := route.owner frame
  obtain ⟨extra,next⟩ := step u route kept
  refine ⟨(u,left),⟨⟨i+n,pre.trans path,?_⟩,kept.refusals.trans same,
    kept.credit.trans credit,kept.carry,kept.ready,extra,kept.fields,
    ordered b x y,rfl,route.limbs⟩,?_⟩
  · change i+n+left ≤ s.2
    omega
  · rintro ⟨v,r⟩ ⟨done,resume,eq⟩
    change r = left at eq
    subst r
    obtain ⟨q,qs,head,saved,sel,tail⟩ := route.after_owner frame done
    exact next v done resume q qs head saved sel tail

end Alias29.U2752.LogHeads.Bucket.Site
