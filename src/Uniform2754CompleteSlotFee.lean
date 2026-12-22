import Uniform2754CompleteStampFee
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

def sketchFee (s r : ℕ) (a : Fin 4) (tail : Sizes → ℚ) : Hybrid.Sketch → Sizes → ℚ
  | none => visitFee (stampVisit s a 0) (fun _ => tail)
  | some (l,_,_,_,ks) => sortedFee s a (packetFee s a tail ks) l 1 r

def layoutFee (s r : ℕ) : Mask → List Hybrid.Sketch → Sizes → ℚ
  | a::m,u::us => sketchFee s r a (layoutFee s r m us) u
  | _,_ => fun _ => 1

theorem layoutFee_eq (s r : ℕ) (m : Mask) (ys : List (Hybrid.Record (Fin n)))
    (R : Finset (Fin n)) :
    layoutFee s r m (ys.map sketch) (stType (splitMarks R (stamps s r m ys))) =
      stampFees R (stamps s r m ys) := by
  induction m generalizing ys with
  | nil => cases ys <;> rfl
  | cons a m ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      cases y with
      | direct i =>
        simp only [List.map_cons,sketch,layoutFee,sketchFee,stamps,Hybrid.Record.stamps,
          List.cons_append,List.nil_append]
        apply visitFee_eq
        exact ih ys
      | ordered us b h l D xs =>
        simp only [List.map_cons,sketch,layoutFee,sketchFee,stamps,Hybrid.Record.stamps,
          List.append_assoc]
        exact sortedFee_eq _ _ _ _ _ (packetFee_eq _ _ _ (ih ys))

def sketchCost (s : ℕ) (a : Fin 4) : Hybrid.Sketch → ℚ
  | none => 1
  | some (_,_,h,_,ks) => ticketCost s a h (ks.map fun k => ((),k))

def layoutCost (s : ℕ) : Mask → List Hybrid.Sketch → ℚ
  | [],[] => 1
  | a::m,u::us => sketchCost s a u * layoutCost s m us
  | _,_ => 0

theorem listCost_eq (s : ℕ) (a : Fin 4) (h : ℕ) (xs : Hybrid.Packet (Fin n)) :
    ticketCost s a h ((xs.map Prod.snd).map fun k => ((),k)) = ticketCost s a h xs := by
  induction xs generalizing h with
  | nil => rfl
  | cons u xs ih =>
    obtain ⟨i,k⟩ := u
    simp only [List.map_cons,ticketCost,ih]

theorem layoutCost_eq (s : ℕ) (m : Mask) (ys : List (Hybrid.Record (Fin n))) :
    layoutCost s m (ys.map sketch) = chargeList s m ys := by
  induction m generalizing ys with
  | nil => cases ys <;> rfl
  | cons a m ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      cases y <;> simp only [List.map_cons,layoutCost,sketch,sketchCost,chargeList,
        Hybrid.Record.cost,ih,listCost_eq]

def markerPrice (s r : ℕ) (m : Mask) (w : SlotWord) :=
  layoutCost s m w.1 * layoutFee s r m w.1 w.2 / (perm w.2 : ℚ)

theorem markerPrice_eq {t : Colors.Strip} (ht : t ∈ strips g q f d M z p σ) :
    slotFee (slotKey t) = markerPrice d g t.mask (slots (slotKey t)) := by
  obtain ⟨b,hb,rfl⟩ := mem_strips.mp ht
  change b.Y.marks g d b.M / (perm (stType (b.sheet g d)) : ℚ) =
    layoutCost d b.Y.mask (b.Y.row.map sketch) *
    layoutFee d g b.Y.mask (b.Y.row.map sketch) (stType (b.sheet g d)) / _
  rw [marks_eq hb.1,layoutCost_eq,Bin.sheet,Colors.Body.sheet,layoutFee_eq]
  rfl

#print axioms markerPrice_eq

end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
