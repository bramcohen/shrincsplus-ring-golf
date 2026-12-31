import Alias29ContactsOccurrence
import Alias29ExternalTicket
import Alias29ContactsMixCounts
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Batch _root_.Short2755.Primary.RootGame.Alias29.Event
open _root_.Alias29.Digest (Ticket)
open _root_.Alias29.Header.Price (guardTop guardBot charged)
open ShrincsGolfCandidate.CodeW
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 10500
variable (k : Fin 3) (q : ℕ)
def guardOnly (j : ℕ) : ℚ := guardTop j / (guardBot:ℚ)
def tailView (z : Site) (v : Fin q → Packed k) (c : Column) :=
  Masks.ind (Guard (fun i => out (v i).1.val (v i).2.1) (realize z c))
def tailMajor (v : Fin q → Packed k) (r : Packed k) :=
  tailView k q (_root_.Alias29.Header.Price.endpoint r.1.val r.2.1.1) v r.2.1.2
theorem tailPoint (xs : Bucket q) (r : Ticket) :
    Masks.ind (Event.regular k xs r) ≤ tailMajor k q (fun i => pack k (xs i)) (pack k r) := by
  unfold tailMajor tailView Masks.ind
  by_cases h : Event.regular k xs r
  · have e := h.2
    rw [show Event.terminal k ∘ xs = fun i => out (pack k (xs i)).1.val (pack k (xs i)).2.1 from
      funext fun i => pack_end k (xs i),pack_end] at e
    rw [if_pos h,if_pos e]
  rw [if_neg h]
  split <;> norm_num
theorem tailProjection (z : Site) :
    umean (Fin q → Packed k) (fun v => umean Column (tailView k q z v)) ≤ guardOnly q := by
  let : Nonempty (Other k) := ⟨⟨0,by positivity⟩⟩
  let : Nonempty Paths.Vector11 := ⟨fun i => ⟨0,(Paths.limits i).1⟩⟩
  let : Nonempty (Event.Prefix k) := ⟨(pack k (Classical.arbitrary Ticket)).1⟩
  rw [←umean_equiv (splitPack k q).symm,umean_prod]
  apply Event.capMean
  intro w
  rw [umean_prod]
  simp only [splitPack,Equiv.coe_fn_symm_mk]
  unfold tailView
  simp only [umean_const]
  exact (guard_law z (fun i => (w i).val)).le.trans (_root_.Alias29.Header.Price.charged z (fun i => (w i).val)
    mixZero mixOne mixTwo mixThree)

theorem tailBound :
    umean (Fin q → Packed k) (fun v => umean (Packed k) (tailMajor k q v)) ≤ guardOnly q := by
  let : Nonempty (Other k) := ⟨⟨0,by positivity⟩⟩
  let : Nonempty Paths.Vector11 := ⟨fun i => ⟨0,(Paths.limits i).1⟩⟩
  let : Nonempty (Event.Prefix k) := ⟨(pack k (Classical.arbitrary Ticket)).1⟩
  rw [Event.switchMean,umean_prod]
  apply Event.capMean
  intro p
  rw [←Event.switchMean (fun v t => tailMajor k q v (p,t))]
  have h (v : Fin q → Packed k) :
      umean (Pairing × Paths.Vector11 × Other k) (fun t => tailMajor k q v (p,t)) =
        umean Fresh (fun w => umean Column (tailView k q (_root_.Alias29.Header.Price.endpoint p.val w) v)) := by
    rw [←umean_prod (fun z : Pairing => tailView k q (_root_.Alias29.Header.Price.endpoint p.val z.1) v z.2)]
    exact umean_prod_fst (fun z : Pairing => tailView k q (_root_.Alias29.Header.Price.endpoint p.val z.1) v z.2)
  simp_rw [h]
  rw [Event.switchMean]
  exact Event.capMean (fun w => tailProjection k q (_root_.Alias29.Header.Price.endpoint p.val w))
theorem upperGuard : avg (External.regular k q) ≤ Load.unitCap k * guardOnly q := by
  have a := (Event.monoMean (fun xs => Event.monoMean (tailPoint k q xs))).trans
    ((Event.transfer (q:=q) (pack k) (tailMajor k q)).le.trans (tailBound k q))
  exact (avgTimes (Load.unitCap k) (fun xs : Bucket q =>
    avg (fun r : Ticket => Masks.ind (Event.regular k xs r)))).le.trans
     (mul_le_mul_of_nonneg_left a (Load.capPos k))
#print axioms upperGuard
end
end Short2755.Primary.RootGame.Alias29.Reentry

-- rss41003
