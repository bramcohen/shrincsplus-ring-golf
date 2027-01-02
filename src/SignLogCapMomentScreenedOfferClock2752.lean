import SignLogLowerReturnLoop2752
import Alias29PortGeo

/-! Exact screened offer length on an installed accepted tape.
See docs/reduction/SharedScreenedOfferClock2752.md. -/

namespace Alias29.U2752.LogHeap.Logical.Traverse
open ShrincsGolf OracleComp
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (parent)
open Uniform2752.CountScreen (layer)
open Uniform2752.CountScreen.Draw (accept)
open ShrincsGolfCandidate.Match (tries)
open SignerLog.Scan.Offers (screenedRootOffer)
open Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3500000

/-- After the declined offers, a successful tape has one screened acceptance. -/
theorem NativeOfferStatuses.accepted_prefix {l : Layer} {I : Inputs} {h : Hash} {carry : ℕ}
    {tag : Option Heap} {offers : List (NativeOffer l I)}
    (actual : NativeOfferStatuses l I h carry tag offers) (success : tag.isSome = true) :
    ∃ declined : List (NativeOffer l I), ∃ final : NativeOffer l I,
      offers = declined ++ [final] ∧
        (∀ o ∈ declined, screenedRootOffer l h carry o.state = false) ∧
        screenedRootOffer l h carry final.state = true := by
  revert success
  induction actual with
  | miss => intro success; cases success
  | terminalMiss _ => intro success; cases success
  | terminalPass o _ yes => exact fun _ => ⟨[],o,rfl,by intro v mem; cases mem,yes⟩
  | resume o no _ ih =>
    intro success
    obtain ⟨declined,final,eq,all,yes⟩ := ih success
    refine ⟨o::declined,final,by simp only [eq,List.cons_append],?_,yes⟩
    intro v mem
    rcases List.mem_cons.mp mem with rfl | earlier
    · exact no
    · exact all v earlier

private theorem tries_declined_then_accept {ι V : Type} (A : V → Bool) (f : ι → V)
    (prefix : List ι) (last : ι) (suffix : List ι)
    (prior : ∀ i ∈ prefix, A (f i) = false) (yes : A (f last) = true) :
    tries A f (prefix ++ last::suffix) = prefix.length + 1 := by
  induction prefix with
  | nil => simp [tries,yes]
  | cons i prefix ih =>
    simp only [List.cons_append,tries,prior i List.mem_cons_self,Bool.false_eq_true,if_false,List.length_cons]
    rw [ih (fun j mem => prior j (List.mem_cons_of_mem _ mem))]

/-- Once coupled answers agree along the actual prefix, ideal `tries` charges exactly its offers. -/
theorem NativeOfferStatuses.tries_eq {l : Layer} {I : Inputs} {h : Hash} {carry : ℕ}
    {tag : Option Heap} {offers : List (NativeOffer l I)} {answers : List (BitVec 256)}
    (actual : NativeOfferStatuses l I h carry tag offers) (success : tag.isSome = true)
    (recorded : offers.map (fun o => h o.packet) <+: answers) :
    tries (accept (parent l).idx carry (fun d => decide ((layer (parent l).idx).Screened d))) id answers =
      offers.length := by
  obtain ⟨declined,final,reads,no,yes⟩ := actual.accepted_prefix success
  obtain ⟨rest,all⟩ := recorded
  let A := accept (parent l).idx carry (fun d => decide ((layer (parent l).idx).Screened d))
  have first : ∀ a ∈ declined.map (fun o => h o.packet), A (id a) = false := by
    intro a found
    obtain ⟨o,earlier,rfl⟩ := List.mem_map.mp found
    exact no o earlier
  have accepted : A (id (h final.packet)) = true := yes
  rw [← all,reads]
  simpa only [List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,
    List.nil_append,List.length_append,List.length_cons,List.length_nil,List.length_map] using
    tries_declined_then_accept A id _ _ rest first accepted

/-- A successful run past the priced prefix has declined every priced answer. -/
theorem NativeOfferStatuses.priced_overflow_misses {l : Layer} {I : Inputs} {h : Hash} {carry : ℕ}
    {tag : Option Heap} {offers : List (NativeOffer l I)} {priced : List (BitVec 256)}
    (actual : NativeOfferStatuses l I h carry tag offers) (success : tag.isSome = true)
    (agreed : (offers.map (fun o => h o.packet)).take priced.length = priced.take offers.length)
    (overflow : priced.length < offers.length) :
    ∀ a ∈ priced, accept (parent l).idx carry (fun d => decide ((layer (parent l).idx).Screened d)) a = false := by
  obtain ⟨declined,final,reads,no,_⟩ := actual.accepted_prefix success
  rw [List.take_of_length_le overflow.le] at agreed
  have enough : priced.length ≤ (declined.map (fun o => h o.packet)).length := by
    rw [reads,List.length_append,List.length_singleton] at overflow
    rw [List.length_map]
    omega
  rw [reads,List.map_append,List.take_append_of_le_length enough] at agreed
  intro a found
  rw [← agreed] at found
  obtain ⟨o,earlier,rfl⟩ := List.mem_map.mp (List.mem_of_mem_take found)
  exact no o earlier

/-- Agreement limited to the common prefix suffices when the priced list has a hit. -/
theorem NativeOfferStatuses.tries_eq_of_priced_hit {l : Layer} {I : Inputs} {h : Hash} {carry : ℕ}
    {tag : Option Heap} {offers : List (NativeOffer l I)} {priced : List (BitVec 256)}
    (actual : NativeOfferStatuses l I h carry tag offers) (success : tag.isSome = true)
    (agreed : (offers.map (fun o => h o.packet)).take priced.length = priced.take offers.length)
    (hit : ∃ a ∈ priced, accept (parent l).idx carry (fun d => decide ((layer (parent l).idx).Screened d)) a = true) :
    offers.length ≤ priced.length ∧
      tries (accept (parent l).idx carry (fun d => decide ((layer (parent l).idx).Screened d))) id priced =
        offers.length := by
  have bound : offers.length ≤ priced.length := by
    by_contra! overflow
    obtain ⟨a,found,yes⟩ := hit
    exact (Bool.eq_false_iff.mp (actual.priced_overflow_misses success agreed overflow a found)) yes
  refine ⟨bound,actual.tries_eq success ?_⟩
  have len : (offers.map (fun o => h o.packet)).length ≤ priced.length := by
    simpa only [List.length_map] using bound
  rw [List.take_of_length_le len] at agreed
  exact ⟨priced.drop offers.length,by rw [agreed,List.take_append_drop]⟩

#print axioms NativeOfferStatuses.accepted_prefix
#print axioms NativeOfferStatuses.tries_eq
#print axioms NativeOfferStatuses.priced_overflow_misses
#print axioms NativeOfferStatuses.tries_eq_of_priced_hit

end
end Alias29.U2752.LogHeap.Logical.Traverse
