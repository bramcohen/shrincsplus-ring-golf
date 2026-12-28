import Uniform2754CarrierWordBound

/-!
Statement and proofs; built by the lead before landing.

New module (no old counterpart). Three-grid brief **WordSupply**, slot part, first step
(`docs/reduction/ThreeGridLeanPlan.md`: "Bound the mass in each shape by the rank, marker and
routing sum"). `CarrierWordBound.polynomial_bound` needs a slot polynomial `L p σ m` over slot
words `(layout, sizes)` whose coefficient bounds `slotFee` of each live strip. On main,
`CarrierSlotWords.marker_eq` shows that the marker depends only on the mask and the slot word, but
gives no formula. This module gives the formula.

* `ticketS`, `costS`, `chargeS`: the record charge `chargeList`, read from sketches
  (`chargeS_eq`).
* `sortedV`, `recordV`, `visitsS`: the stamp visit list, read from sketches and the split sizes.
  A group's size is the sum of its two split counts (`visits_eq`).
* `sizeFees`: the stamp fee product read from visits and split sizes (`fees_eq`). This is
  `stampFees` of SlotWords (Exact, "Policy and supply": tariff at date `b+d`, input one, on each
  member, split `r` returned and `m−r` idle).
* `slotValue d g mask layout sizes`: `chargeS · sizeFees`.
* `slot_closed`: every live strip has `t.w.marker = slotValue d g t.mask t.layout t.sizes`.
  `slotFee_closed`: so `slotFee (slotKey t) = slotValue … / perm t.sizes`.

The policy does not enter. It only decides which slot words occur, which is the support of `L`
and is not treated here. No hypotheses beyond membership in `strips`.
-/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section

namespace Coins.Account.CarrierFinite
open Colors Rolling CarrierSupply CarrierAccept PhysicalRanks Wide.Repair.Hybrid
variable {n g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census} {σ : CarrierAccept.Shape}

/-! ### The record charge from sketches -/

def ticketS (s : ℕ) (d : Fin 4) : ℕ → List ℕ → ℚ
  | _,[] => 1
  | g,k::ks => min 1 ((capacity s d k:ℚ) / g) * ticketS s d (g-capacity s d k) ks

def costS (s : ℕ) (d : Fin 4) : Sketch → ℚ
  | none => 1
  | some (_,_,h,_,ks) => ticketS s d h ks

def chargeS (s : ℕ) : List (Fin 4) → List Sketch → ℚ
  | [],[] => 1
  | d::ds,x::xs => costS s d x * chargeS s ds xs
  | _,_ => 0

theorem ticketS_eq {H : Type} (s : ℕ) (d : Fin 4) (h : ℕ) (xs : Hybrid.Packet H) :
    ticketCost s d h xs = ticketS s d h (xs.map Prod.snd) := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih => obtain ⟨i,k⟩ := x; simp only [ticketCost,ticketS,List.map_cons,ih]

theorem costS_eq {H : Type} (s : ℕ) (d : Fin 4) (u : Hybrid.Record H) :
    u.cost s d = costS s d (sketch u) := by
  cases u with
  | direct i => rfl
  | ordered ys b h l D xs => exact ticketS_eq s d h xs

theorem chargeS_eq {H : Type} (s : ℕ) (ds : List (Fin 4)) (us : List (Hybrid.Record H)) :
    chargeList s ds us = chargeS s ds (us.map sketch) := by
  induction ds generalizing us with
  | nil => cases us <;> rfl
  | cons a ds ih =>
    cases us with
    | nil => rfl
    | cons u us => simp only [chargeList,chargeS,List.map_cons,costS_eq,ih]

/-! ### Stamp visits from sketches and sizes -/

def pairCard : Sizes → ℕ
  | (_,a)::(_,b)::_ => a+b
  | _ => 0

def sortedV (s : ℕ) (d : Fin 4) : ℕ → ℕ → ℕ → Sizes → List Visit
  | _,_,0,_ => []
  | j,r,y+1,zs => stampVisit s d j :: sortedV s d (Hybrid.step j r (pairCard zs)) (r-pairCard zs) y (zs.drop 2)

def recordV (s r : ℕ) (d : Fin 4) : Sketch → Sizes → List Visit
  | none,_ => [stampVisit s d 0]
  | some (y,_,_,_,ks),zs => sortedV s d 1 r y zs ++ ks.map (stampVisit s d)

def visitsS (s r : ℕ) : List (Fin 4) → List Sketch → Sizes → List Visit
  | d::ds,x::xs,zs => recordV s r d x zs ++ visitsS s r ds xs (zs.drop (2*x.size))
  | _,_,_ => []

variable {H : Type} [DecidableEq H]

theorem split_append (R : Finset H) (X Y : Stamps H) :
    splitMarks R (X ++ Y) = splitMarks R X ++ splitMarks R Y := by
  induction X with
  | nil => rfl
  | cons x X ih => obtain ⟨v,U⟩ := x; simp only [List.cons_append,splitMarks,ih]

theorem sizes_append (R : Finset H) (X Y : Stamps H) :
    stType (splitMarks R (X ++ Y)) = stType (splitMarks R X) ++ stType (splitMarks R Y) := by
  rw [split_append,stType,List.map_append]; rfl

theorem sizes_length (R : Finset H) (X : Stamps H) :
    (stType (splitMarks R X)).length = 2 * X.length := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    obtain ⟨v,U⟩ := x
    simp only [splitMarks,stType,List.map_cons,List.length_cons] at ih ⊢
    omega

theorem sizes_cons (R : Finset H) (v : Visit) (U : Finset H) (X : Stamps H) :
    stType (splitMarks R ((v,U)::X)) =
      (decide v.now,(U∩R).card)::(decide v.now,(U\R).card)::stType (splitMarks R X) := rfl

theorem sorted_visits (R : Finset H) (s : ℕ) (d : Fin 4) (T : Stamps H) :
    ∀ (ys : List (Finset H)) (j r : ℕ),
    (sortedStamps s d j r ys).map Prod.fst =
      sortedV s d j r ys.length (stType (splitMarks R (sortedStamps s d j r ys ++ T)))
  | [],_,_ => rfl
  | U::ys,j,r => by
    simp only [sortedStamps,List.map_cons,List.length_cons,List.cons_append,sortedV,sizes_cons,
      pairCard,List.drop_succ_cons,List.drop_zero,card_inter_add_card_sdiff]
    rw [sorted_visits R s d T ys]

omit [DecidableEq H] in
theorem record_length (s r : ℕ) (d : Fin 4) (u : Hybrid.Record H) :
    (u.stamps s r d).length = (sketch u).size := by
  cases u with
  | direct i => rfl
  | ordered ys b h l D xs =>
    simp only [Hybrid.Record.stamps,sketch,Sketch.size,List.length_append,List.length_map]
    have e1 : ∀ (zs : List (Finset H)) (j r : ℕ), (sortedStamps s d j r zs).length = zs.length := by
      intro zs; induction zs with
      | nil => intros; rfl
      | cons U zs ih => intro j r; simp [sortedStamps,ih]
    have e2 : ∀ zs : Hybrid.Packet H, (packetStamps s d zs).length = zs.length := by
      intro zs; induction zs with
      | nil => rfl
      | cons x zs ih => obtain ⟨i,k⟩ := x; simp [packetStamps,ih]
    rw [e1,e2]

omit [DecidableEq H] in
theorem packet_visits (s : ℕ) (d : Fin 4) (xs : Hybrid.Packet H) :
    (packetStamps s d xs).map Prod.fst = (xs.map Prod.snd).map (stampVisit s d) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => obtain ⟨i,k⟩ := x; simp only [packetStamps,List.map_cons,ih]

theorem record_visits (R : Finset H) (s r : ℕ) (d : Fin 4) (T : Stamps H) (u : Hybrid.Record H) :
    (u.stamps s r d).map Prod.fst =
      recordV s r d (sketch u) (stType (splitMarks R (u.stamps s r d ++ T))) := by
  cases u with
  | direct i => rfl
  | ordered ys b h l D xs =>
    simp only [Hybrid.Record.stamps,sketch,recordV,List.map_append,List.append_assoc]
    rw [sorted_visits R s d (packetStamps s d xs ++ T) ys 1 r,packet_visits]

theorem visits_eq (R : Finset H) (s r : ℕ) :
    ∀ (ds : List (Fin 4)) (us : List (Hybrid.Record H)),
    (stamps s r ds us).map Prod.fst =
      visitsS s r ds (us.map sketch) (stType (splitMarks R (stamps s r ds us)))
  | [],_ => rfl
  | _::_,[] => rfl
  | a::ds,u::us => by
    simp only [stamps,List.map_append,List.map_cons,visitsS]
    rw [record_visits R s r a (stamps s r ds us) u,sizes_append,← record_length s r a u,
      ← sizes_length R (u.stamps s r a),List.drop_left,visits_eq R s r ds us]

/-! ### Fees from visits and sizes -/

def sizeFees : List Visit → Sizes → ℚ
  | v::vs,(_,a)::(_,b)::zs => (v.fee 1 true)^a * (v.fee 1 false)^b * sizeFees vs zs
  | _,_ => 1

theorem fees_eq (R : Finset (Fin n)) (X : Stamps (Fin n)) :
    stampFees R X = sizeFees (X.map Prod.fst) (stType (splitMarks R X)) := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    obtain ⟨v,U⟩ := x
    rw [sizes_cons]
    simp only [stampFees,ih,List.map_cons,sizeFees]

/-- The marker as a function of the date, the budget, the mask and the slot word. -/
def slotValue (d g : ℕ) (mask : List (Fin 4)) (layout : List Sketch) (sizes : Sizes) : ℚ :=
  chargeS d mask layout * sizeFees (visitsS d g mask layout sizes) sizes

theorem slot_closed {t : Colors.Strip} (ht : t ∈ strips g q f d M z p σ) :
    t.w.marker = slotValue d g t.mask t.layout t.sizes := by
  obtain ⟨b,hb,rfl⟩ := mem_strips.mp ht
  change b.Y.marks g d b.M =
    slotValue d g b.Y.mask (b.Y.row.map sketch) (stType (splitMarks b.M (stamps d g b.Y.mask b.Y.row)))
  rw [marks_eq hb.1,Colors.Body.sheet,slotValue,chargeS_eq,fees_eq,visits_eq b.M d g]

theorem slotFee_closed {t : Colors.Strip} (ht : t ∈ strips g q f d M z p σ) :
    slotFee (slotKey t) = slotValue d g t.mask (slots (slotKey t)).1 (slots (slotKey t)).2 /
      (perm (slots (slotKey t)).2 : ℚ) := by
  simp only [slotFee,slotKey,slots]
  rw [slot_closed ht]

end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
#print axioms Coins.Account.CarrierFinite.chargeS_eq
#print axioms Coins.Account.CarrierFinite.visits_eq
#print axioms Coins.Account.CarrierFinite.fees_eq
#print axioms Coins.Account.CarrierFinite.slot_closed
#print axioms Coins.Account.CarrierFinite.slotFee_closed
