import Uniform2754HighSourceOrderedEventOrdBillLinked

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Bill.Fields
open Marker

theorem self_match (B : Marker.Block) : B.Match B := by
  refine ⟨⟨B.rates,List.Perm.refl _,?_⟩,le_rfl⟩
  generalize B.rates = rs
  induction rs with
  | nil => exact .nil
  | cons r rs ih => exact .cons (fun _ => ⟨le_rfl,le_rfl,le_rfl⟩) ih

variable (a : Fields)

def upper (h : a.Valid) (hd : 0 < a.D) :=
  block (D := a.D) ⟨fun d => a.miss d.val,fun d => h.miss d.val d.isLt⟩
    (List.ofFn (a.rates h)) hd

theorem concrete (p : Phase) (k : Fin 3) (b : Fin 11) (t T : ℕ) (limit : ℕ → ℕ)
    (hp : a.p = phaseCode p)
    (hq : 29 ≤ a.q) (hm : a.m ≤ 8)
    (hd : 0 < a.D) (hf : 0 < a.F) (ht : 0 < t) (hu : 0 < T)
    (ha : Profile (Raw.representative b.val) (Raw.skip k b) a.p a.q a.m t a.R a.words)
    (he : a.defects t limit = 0) (hv : monotone a.tail = 0) :
    ∃ h : a.Valid,
      ((a.upper h hd).row p (ratio (fun d => a.fees d.val) a.F)).Checked k b a.q a.m
        (fun i => (limit i : ℚ)/T) (fun i => (a.tail i : ℚ)/T) ∧
      (∀ i < 16, limit i ≤ limit (i+1)) := by
  have h := a.valid ((Nat.add_eq_zero_iff.mp (Nat.add_eq_zero_iff.mp he).1).1)
  refine ⟨h,a.linked p k b t T limit _ hp hq hm hd hf ht hu ha
    (fun _ => self_match (a.upper h hd)) ?_ he ?_ ?_ (fun _ _ => le_rfl)⟩
  · simpa only [upper,block,List.length_map,List.length_ofFn] using hm
  · intro i _
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  intro i hi
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (monotone_ok hv i hi)) (Nat.cast_nonneg _)

#print axioms concrete
end Packed.Markers.Bill.Fields
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
