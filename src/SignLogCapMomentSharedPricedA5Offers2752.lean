import SignLogCapMomentPaidA5LowerTrace2752
import SignLogCapMomentScreenedOfferClock2752
import SignLogCapMomentNativeOfferPrediction2752
import SignLogUpperExecution2752

/-! The priced root clock on the actual paid A5 handoff.
See docs/reduction/SharedPricedA5OfferClock2752.md. -/

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Shortage (Ans)
open Alias29.U2752.LogCap (HasCounts)
open Alias29.U2752.LogCap.Price (TimedCalls)
open Alias29.U2752.Signer.Scan (retryExtra)
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.Signer.Scan.Attached.Route (Following)
open Alias29.U2752.LogHeap.Logical (Inputs Source H₀)
open Alias29.U2752.LogHeap.Logical.Traverse (NativeOffer NativeOfferTape heapAllowed)
open Alias29.U2752.LogHeap.Logical.Upper (Loaded ReadsRoot layerNumber load line fixed_inputs
  model_lists fields_safe root_limbs)
open Alias29.U2752.InstalledRows (replies)
open Uniform2752.GiveUp.LogRows (upperDigits)
open Uniform2752.GiveUp.LogRows.Orders (pack)
open Uniform2752.GiveUp.LogRows.Orders.UpperModel (Atom index model number)
open Uniform2752.CountScreen (data layer)
open Uniform2752.CountScreen.Draw (accept)
open ShrincsGolfCandidate.Match (tries)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 5000000

variable {x : Paid} {d w u s : MachineState} {l : Layer} {y : ℕ}

/-- A single loaded input record applies to every physical builder witness. -/
theorem Entry.catalogue_inputs (entry : Entry x d w l y u s) (f : Hash) :
    ∃ I, Loaded l I x.p ∧ ∀ t qs, Builder f l s t qs → Source l I t := by
  have word : (s.getReg .x11).toNat = upperDigits x.p (layerNumber l).castSucc := by
    rw [entry.physicalTree]
    cases l <;> rfl
  obtain ⟨I,loaded,src⟩ := fixed_inputs l x.p f s (s.getReg .x11) word
  refine ⟨I,loaded,?_⟩
  intro t qs build
  obtain ⟨a,lead,built⟩ := build.cut
  exact src f (fun _ _ => rfl) s a t rfl rfl lead built

/-- The paid request reads root offers for its actual place. -/
theorem Entry.catalogue_reads_root (entry : Entry x d w l y u s) (I : Inputs) (f : Hash) :
    ReadsRoot l I f s (replies (rowIndex l) x.p f) := by
  intro H t j hit frame lt link
  have fields : OfferWire.FieldsAt t x.p :=
    OfferWire.fields entry.req.coords
      (fun q hq => (frame q (fields_safe hq)).trans (entry.req.fields q hq))
  exact congrArg f (OfferWire.lower_at (l := l) fields (root_limbs hit lt link))

/-- A catalogue pricing certificate for the physical search on the successful handoff. -/
theorem a5_priced_offer_clock {Q : Type} [DecidableEq Q] {I : Inputs}
    (launch : Launch x d w) (entry : Entry x d w l y u s)
    (source : ∀ t qs, Builder x.h l s t qs → Source l I t) (loaded : Loaded l I x.p)
    (embed : Atom ↪ Q) (values : Q → Ans)
    (read : ∀ a, values (embed a) = x.h (a.query (load I) (layerNumber l) x.p)) :
    let k := layerNumber l
    let i := index k
    let T := model k ((number k).trans embed)
    let limit := (data i.val).offers
    let keys := ((T.rootOf values).order i).take limit
    let priced := keys.map (replies (rowIndex l) x.p x.h)
    let check := accept (rowIndex l).val (readTarget s) (fun a => decide ((layer (rowIndex l).val).Screened a))
    (T.rootOf values).Good i → ¬ T.ovfOf values →
    (evalWithAnswerFn x.h (run x.v l y (baseAt x.p l))).1.pc = successPC l →
    ∃ (b z : MachineState) (pre search : List Query) (offers : List (NativeOffer l I)),
      Builder x.h l s b pre ∧ NativeOfferTape l I x.h H₀ search offers ∧
      heapAllowed x.p l (pre ++ search) ∧ TimedCalls x.h image s z (pre ++ search) ∧
      Following retryExtra x.old d x.p x.n x.k l z ∧ HasCounts z ∧
      (limit < offers.length → ∀ a ∈ priced, check a = false) ∧
      ((∃ a ∈ priced, check a = true) → offers.length ≤ limit ∧ tries check id priced = offers.length) := by
  intro k i T limit keys priced check good clear yes
  obtain ⟨M,cat,order⟩ := model_lists (h := x.h) loaded embed read good clear
  have choose : ∀ t qs, Builder x.h l s t qs → ∃ J, Source l J t ∧ J = I :=
    fun t qs b => ⟨I,source t qs b,rfl⟩
  obtain ⟨t,_,z,qs,_,split,one,allowed,timed,_,_,_,following,counts⟩ :=
    a5_matched_handoff_with_offer_inputs launch entry choose yes
  obtain ⟨b,pre,search,J,tag,offers,eq,build,_,_,tape,status,frames,_,_,flag,fixed⟩ := split
  subst J
  have prefix : keys <+: (line l M 1).allPairs.map pack := (List.take_prefix _ _).trans order
  have agreed := tape.catalog_common_prefix cat (entry.catalogue_reads_root I x.h) prefix frames
  have len : priced.length = limit := by
    simpa only [priced,List.length_map,keys] using (T.rootOf values).size i good
  have passed := flag.mpr one
  subst qs
  refine ⟨b,z,pre,search,offers,build,tape,allowed,timed,following,counts,?_,?_⟩
  · intro overflow
    have longer : priced.length < offers.length := by rw [len]; exact overflow
    exact status.priced_overflow_misses passed agreed longer
  · intro hit
    have clock := status.tries_eq_of_priced_hit passed agreed hit
    rw [len] at clock
    exact clock

#print axioms Entry.catalogue_inputs
#print axioms Entry.catalogue_reads_root
#print axioms a5_priced_offer_clock

end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
