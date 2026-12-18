import Uniform2754ChainRepairGapRaised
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
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Grouped
variable {j : ℕ} {I J : Type} [DecidableEq J]
    {S : Finset I} {L : I → Instance n j} {H : Finset J}
    {v : J → Fin n → ℚ} {m : J → ℚ} {link : I → J}
def groups (S : Finset I) (L : I → Instance n j) := (S.image (fun t => (L t).listed)).image code

def raised (S : Finset I) (L : I → Instance n j) (K b : ℕ) :=
  ∑ t∈S,(L t).mult*(L t).d.prior*
    SheetMass.shifted K (code (L t).listed).degree (unused (L t).listed).card b

def portion (P : Finset Pattern) (K : ℕ) (M : ℕ → ℚ) (b : ℕ) :=
  ∑ u∈P,if K ≤ u.degree+b then (1/2:ℚ)^u.bits * M (u.degree+b) else 0

theorem Prefix.raisedBound (e : Prefix S L H v m link) (K b : ℕ) :
    raised S L K b ≤ portion (groups S L) K (RawGroups.rollup H v m) b := by
  let D := S.image fun t => (L t).listed
  rw [raised,←sum_fiberwise_of_maps_to (fun t ht => mem_image_of_mem _ ht :
    ∀ t∈S,(L t).listed∈D)]
  refine le_trans (b:=∑ xs∈D,rawWeight S L xs *
    SheetMass.shifted K (code xs).degree (unused xs).card b) (le_of_eq ?_) ?_
  · refine sum_congr rfl fun xs _ => ?_
    rw [rawWeight,sum_mul]
    refine sum_congr rfl fun t ht => ?_
    exact congrArg (fun ys => (L t).mult*(L t).d.prior *
      SheetMass.shifted K (code ys).degree (unused ys).card b) (mem_filter.mp ht).2
  rw [←sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem code hx :
    ∀ x∈D,code x∈D.image code)]
  refine sum_le_sum fun u _ => ?_
  split
  · rename_i h
    refine le_trans (le_of_eq ?_) (RawGroups.aggregate (D.filter fun xs => code xs=u) u
      (fun _ h => (mem_filter.mp h).2) (rawWeight S L) H v m e.nn e.lo (fun x _ => e.pay x) b)
    refine sum_congr rfl fun xs m => ?_
    rw [SheetMass.shifted,(mem_filter.mp m).2,if_pos h]
  rename_i h
  refine le_of_eq (sum_eq_zero fun xs m => ?_)
  rw [SheetMass.shifted,(mem_filter.mp m).2,if_neg h,mul_zero]

theorem raisedInputs {a : Shape} (same : agrees S L a) (s : Finset Spot)
    (sub : s ⊆ slotsHere a.g a.h) :
    (∑ i∈S,(L i).mult*(L i).d.mass s) ≤
      SheetMass.expand (raised S L s.card) (SheetMass.slotRate a.y) a.marks s := by
  unfold raised
  rw [←SheetMass.gather S
    (fun i => SheetMass.shifted s.card (code (L i).listed).degree (unused (L i).listed).card)
    (fun i => (L i).mult*(L i).d.prior)]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨g,h,y,l⟩ := same i hi
  rw [mul_assoc,←y,←l]
  exact mul_le_mul_of_nonneg_left ((L i).d.raisedMass (by rw [g,h];exact sub)) (L i).nn
#print axioms Prefix.raisedBound
end Grouped
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

