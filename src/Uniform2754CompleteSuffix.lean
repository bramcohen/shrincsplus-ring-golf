import Uniform2754HighLoadCarrierFitsKey
import Uniform2754HighSourceTriple
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000

namespace Coins.Account.CarrierEncode
open Paired PhysicalRanks Paths CarrierPaid Coins.Account.CarrierFits
open Coins.Account.CarrierAlign Coins.Account.CarrierValid Coins.Account.CarrierFirst
open Coins.Account.CarrierEvent

variable {n s j B q f : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n} {vs : Fin n → Role}

/-- A suffix starting by date 36 still supplies the terminal team. -/
theorem suffixAnchor (hj : j < 36) (h : HighSource.suffix k n x j b) :
    ∃ T : Finset (Fin n),T.Nonempty ∧ Plan.pinned36 k x b T := by
  have get (d : Fin 4) : ∃ i,Masks.supplies (Event.terminal k (b i)) (Event.terminal k x) d :=
    (Masks.splitGuard _ _).mp h.2 d
  choose f good using get
  have yes (i : Fin 8) : Joined (paths (Event.path k ∘ b)) (45-(36+i.val)) (36+i.val+1)
      (Sibling (Event.path k x) (36+i.val)) ∨
      covered (Event.path k x) (Event.path k ∘ b) (Wide.Repair.ranks b x) (36+i.val) := by
    rcases h.1 (36+i.val) (by omega) (by omega) with j|m
    · exact Or.inl j
    exact Or.inr (Or.inr m)
  obtain ⟨l,e⟩ := visitRows yes
  exact ⟨_,⟨f 0,mem_filter.mpr ⟨mem_univ _,Or.inr (Or.inr ⟨0,rfl⟩)⟩⟩,l,f,e,good,rfl⟩

/-- No date before the rolling window needs to be valid. The first-contact
anchor B may precede the last dropped date j. -/
theorem allEvent_of_suffix (h4 : s%4=0) (hs : s ≤ 36) (hB : B ≤ s) (h26 : B ≤ 26)
    (cf : ∀ i, firstContact k B x (b i) (vs i)) (hj : j < s) (h : HighSource.suffix k n x j b) :
    allEvent univ s B q f (datesFrom s) (fun i => live (play (seedsOf B b vs i))
      (goal B (turnTape x)) s) (roundOf B b x vs) := by
  obtain ⟨T,_,p⟩ := suffixAnchor (by omega) h
  let K := central (play ∘ seedsOf B b vs) (goal B (turnTape x)) 36 T
  have sub : K ⊆ T := filter_subset _ _
  refine ⟨⟨(T,K),sub⟩,mem_univ _,?_,fun _ => rfl,?_,ends_of_pinned h26 cf p⟩
  · exact offered_of_first (r:=(turnTape x,fun i => turnTape (b i))) h4 hs hB (by omega) cf
      (fun i => exposes_turn (cf i).1.2.2 (cf i).1.1.2.1)
      (exposes_turn (readBitsOk x B (46-B)).2 (by rw [(readBitsOk x B (46-B)).1];omega))
      (fun t _ _ => h.1 t (by omega) (by omega))
  exact CarrierKey.key_of (play ∘ seedsOf B b vs) (goal B (turnTape x)) (by omega)
    (fun i => lane_copies (cf i).1 (exposes_turn (cf i).1.2.2 (cf i).1.1.2.1)
      (fc_land (cf i) h26) (by omega))
    (goal_copies (r := (turnTape x,fun i => turnTape (b i))) k
      (exposes_turn (readBitsOk x B (46-B)).2 (by rw [(readBitsOk x B (46-B)).1];omega))
      (by omega) (by omega)) T p

#print axioms allEvent_of_suffix
end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
