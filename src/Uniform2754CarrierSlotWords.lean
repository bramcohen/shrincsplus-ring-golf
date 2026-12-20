import Uniform2754CarrierFactor

/-! Read marker costs directly from the occupied grades and their return counts. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000

namespace Coins.Account.CarrierFinite
open Colors Rolling CarrierSupply CarrierAccept PhysicalRanks Wide.Repair.Hybrid
variable {n g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census} {σ : CarrierAccept.Shape}

def unitFees (b : Bool) (xs : List Visit) := (xs.map fun v => v.fee 1 b).prod

theorem single_fee (r : Run) (xs : List Visit) (b : Bool)
    (h : (if r ≠ .dark then 1 else 0) + xs.length ≤ 1) :
    usedPart r xs (if b then .b else .none) = unitFees b xs := by
  cases xs with
  | nil => simp [usedPart,markPart,unitFees]
  | cons v xs =>
    have dark : r=.dark := by by_contra ne; simp [ne] at h
    simp only [List.length_cons] at h
    have emp : xs=[] := List.length_eq_zero_iff.mp (by omega)
    cases b <;> simp [usedPart,markPart,dark,emp,unitFees]

def stampFees (R : Finset (Fin n)) : Stamps (Fin n) → ℚ
  | [] => 1
  | (v,U)::xs => (v.fee 1 true)^(U∩R).card * (v.fee 1 false)^(U\R).card * stampFees R xs

theorem fees_prod (R : Finset (Fin n)) (xs : Stamps (Fin n)) :
    (∏ i, unitFees (decide (i∈R)) (Hybrid.stamped i xs)) = stampFees R xs := by
  induction xs with
  | nil => simp [unitFees,Hybrid.stamped,stampFees]
  | cons x xs ih =>
    obtain ⟨v,U⟩ := x
    have e (i : Fin n) :
        unitFees (decide (i∈R)) (Hybrid.stamped i ((v,U)::xs)) =
          (if i∈U∩R then v.fee 1 true else 1) * (if i∈U\R then v.fee 1 false else 1) *
            unitFees (decide (i∈R)) (Hybrid.stamped i xs) := by
      by_cases a : i∈U <;> by_cases b : i∈R <;> simp [Hybrid.stamped,unitFees,a,b]
    have all (V : Finset (Fin n)) : univ.filter (fun i => i∈V) = V := by ext; simp
    simp only [e,prod_mul_distrib,ih,← prod_filter,all,prod_const,stampFees]

theorem marks_eq {b : Bin n} (av : b.available g q f d M z) :
    b.Y.marks g d b.M = chargeList d b.Y.mask b.Y.row * stampFees b.M (b.Y.sheet g d) := by
  rw [Colors.Body.marks,← fees_prod]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  have h := oneVisit av i
  simp only [Bin.sheet,splitRead,Hybrid.cell,participants,mem_filter,mem_univ,true_and] at h
  simpa only [Colors.Body.sheet,Leg.visits,Colors.Body.demo,Colors.Body.build,stamped_eq,decide_eq_true_eq] using
    single_fee (b.Y.run i) (Hybrid.stamped i (b.Y.sheet g d)) (decide (i∈b.M)) h

variable {R S : Finset (Fin n)} {X Y : Stamps (Fin n)}

def sameFee (R S : Finset (Fin n)) (X Y : Stamps (Fin n)) :=
  stType (splitMarks R X) = stType (splitMarks S Y) → stampFees R X = stampFees S Y

theorem same_cons (v : Visit) (U V : Finset (Fin n))
    (tail : U.card = V.card → sameFee R S X Y) :
    sameFee R S ((v,U)::X) ((v,V)::Y) := by
  intro e
  simp only [splitMarks,stType,List.map_cons,List.cons.injEq,Prod.mk.injEq] at e
  have eq : U.card = V.card := by
    rw [← card_sdiff_add_card_inter U R,← card_sdiff_add_card_inter V S,e.1.2,e.2.1.2]
  rw [stampFees,stampFees,e.1.2,e.2.1.2,tail eq e.2.2]

theorem same_sorted {s j r : ℕ} {a : Fin 4} {us vs : List (Finset (Fin n))}
    (len : us.length = vs.length) (tail : sameFee R S X Y) :
    sameFee R S (sortedStamps s a j r us ++ X) (sortedStamps s a j r vs ++ Y) := by
  induction us generalizing vs j r with
  | nil => cases vs <;> simp_all [sortedStamps]
  | cons U us ih =>
    cases vs with
    | nil => simp at len
    | cons V vs =>
      simp only [sortedStamps,List.cons_append]
      apply same_cons
      intro eq
      rw [eq]
      exact ih (by simpa using len)

theorem same_packet {s : ℕ} {a : Fin 4} {us vs : Hybrid.Packet (Fin n)}
    (eq : us.map Prod.snd = vs.map Prod.snd) (tail : sameFee R S X Y) :
    sameFee R S (packetStamps s a us ++ X) (packetStamps s a vs ++ Y) := by
  induction us generalizing vs with
  | nil => cases vs <;> simp_all [packetStamps]
  | cons U us ih =>
    obtain ⟨i,k⟩ := U
    cases vs with
    | nil => simp at eq
    | cons V vs =>
      obtain ⟨i',k'⟩ := V
      simp only [List.map_cons,List.cons.injEq] at eq
      simp only [packetStamps,List.cons_append,eq.1]
      exact same_cons _ _ _ (fun _ => ih eq.2)

theorem ticket_eq {s h : ℕ} {a : Fin 4} {us vs : Hybrid.Packet (Fin n)}
    (eq : us.map Prod.snd = vs.map Prod.snd) :
    ticketCost s a h us = ticketCost s a h vs := by
  induction us generalizing vs h with
  | nil => cases vs <;> simp_all [ticketCost]
  | cons U us ih =>
    obtain ⟨i,k⟩ := U
    cases vs with
    | nil => simp at eq
    | cons V vs =>
      obtain ⟨i',k'⟩ := V
      simp only [List.map_cons,List.cons.injEq] at eq
      simp only [ticketCost,eq.1,ih eq.2]

theorem same_record {s r : ℕ} {a : Fin 4} {u v : Hybrid.Record (Fin n)}
    (eq : sketch u = sketch v) (tail : sameFee R S X Y) :
    u.cost s a = v.cost s a ∧ sameFee R S (u.stamps s r a ++ X) (v.stamps s r a ++ Y) := by
  cases u <;> cases v <;> simp only [sketch,Option.some.injEq,Prod.mk.injEq] at eq
  · exact ⟨rfl,same_cons _ _ _ (fun _ => tail)⟩
  · contradiction
  · contradiction
  obtain ⟨len,_,rfl,_,grades⟩ := eq
  simp only [Hybrid.Record.stamps,List.append_assoc,Hybrid.Record.cost]
  exact ⟨ticket_eq grades,same_sorted len (same_packet grades tail)⟩

theorem same_row {s r : ℕ} {ds : List (Fin 4)} {us vs : List (Hybrid.Record (Fin n))}
    (eq : us.map sketch = vs.map sketch) :
    chargeList s ds us = chargeList s ds vs ∧
      sameFee R S (stamps s r ds us) (stamps s r ds vs) := by
  induction ds generalizing us vs with
  | nil =>
    cases us <;> cases vs <;> simp_all [chargeList,stamps,sameFee,stampFees]
  | cons a ds ih =>
    cases us <;> cases vs <;> simp only [List.map_cons,List.map_nil,List.cons.injEq] at eq
    · exact ⟨rfl,fun _ => rfl⟩
    · contradiction
    · contradiction
    obtain ⟨e,t⟩ := ih eq.2
    obtain ⟨c,b⟩ := same_record (s:=s) (a:=a) (r:=r) eq.1 t
    rw [chargeList,chargeList,e,c]
    exact ⟨rfl,b⟩

theorem marker_eq {w : Lanes n} {t u : Colors.Strip}
    (ht : t ∈ strips g q f d M z p σ) (hu : u ∈ strips g q f d M w p σ)
    (hm : t.mask = u.mask) (hl : t.layout = u.layout) (hs : t.sizes = u.sizes) :
    t.w.marker = u.w.marker := by
  obtain ⟨b,hb,rfl⟩ := mem_strips.mp ht
  obtain ⟨c,hc,rfl⟩ := mem_strips.mp hu
  change b.Y.mask = c.Y.mask at hm
  change b.Y.row.map sketch = c.Y.row.map sketch at hl
  change stType (splitMarks b.M (stamps d g b.Y.mask b.Y.row)) =
    stType (splitMarks c.M (stamps d g c.Y.mask c.Y.row)) at hs
  change b.Y.marks g d b.M = c.Y.marks g d c.M
  rw [marks_eq hb.1,marks_eq hc.1,Colors.Body.sheet,Colors.Body.sheet,hm]
  rw [hm] at hs
  obtain ⟨a,b'⟩ := same_row (s:=d) (r:=g) (ds:=c.Y.mask) (R:=b.M) (S:=c.M) hl
  rw [a,b' hs]

#print axioms marker_eq
end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
