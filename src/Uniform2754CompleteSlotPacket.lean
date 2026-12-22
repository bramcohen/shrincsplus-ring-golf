import Uniform2754CompleteSlotFee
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

/-- Record both the returning and ordinary group sizes for one visit.
A zero group still occupies an entry in the ordered key. -/
def pairSizes (v : Visit) (m : ℕ) : Finset Sizes :=
  (range (m+1)).image fun r => [(decide v.now,r),(decide v.now,m-r)]

def stampSizes (R : Finset (Fin n)) (X : Stamps (Fin n)) := stType (splitMarks R X)

theorem sizePair (R U : Finset (Fin n)) (v : Visit) :
    stampSizes R [(v,U)] ∈ pairSizes v U.card := by
  have h := card_sdiff_add_card_inter U R
  refine mem_image.mpr ⟨(U ∩ R).card,mem_range.mpr (by omega),?_⟩
  simp only [stampSizes,stType,splitMarks,List.map_cons,List.map_nil]
  rw [show U.card - (U ∩ R).card = (U \ R).card by omega]

theorem sizeAppend (R : Finset (Fin n)) (X Y : Stamps (Fin n)) :
    stampSizes R (X ++ Y) = stampSizes R X ++ stampSizes R Y := by
  induction X with
  | nil => rfl
  | cons p X ih =>
    obtain ⟨v,U⟩ := p
    simp only [stampSizes,stType,splitMarks,List.cons_append,List.map_cons] at ih ⊢
    rw [ih]

abbrev PacketCode := List ℕ × Sizes × ℕ

def packetCodes (s : ℕ) (a : Fin 4) (base : ℕ) : ℕ → ℕ → ℕ → Finset PacketCode
  | 0,_,c => {([],[],c)}
  | l+1,g,c =>
    if g = 0 then {([],[],c)} else
    (Ico base (Wide.Repair.cut s a)).biUnion fun k =>
      (pairSizes (stampVisit s a k) 1).biUnion fun u =>
        (packetCodes s a base l (g-capacity s a k) (c+1)).image
          fun e => (k::e.1,u ++ e.2.1,e.2.2)

theorem packetCodes_mem {s base l : ℕ} {a : Fin 4} {A : Finset (Fin n)}
    {xs : Hybrid.Packet (Fin n)} (R : Finset (Fin n)) (h : bag s a base l g A xs) :
    (xs.map Prod.snd,stampSizes R (packetStamps s a xs),(grow A xs).card) ∈
      packetCodes s a base l g A.card := by
  induction xs generalizing g l A with
  | nil =>
    cases l with
    | zero => exact mem_singleton_self _
    | succ l =>
      have z : g=0 := h.resolve_right (by omega)
      simp [packetCodes,z,grow,packetStamps,stampSizes,stType,splitMarks]
  | cons x xs ih =>
    obtain ⟨i,k⟩ := x
    cases l with
    | zero => exact False.elim h
    | succ l =>
      obtain ⟨pos,ne,lo,hi,ok⟩ := h
      rw [packetCodes,if_neg pos.ne']
      have u := ih ok
      rw [card_insert_of_notMem ne] at u
      have m := sizePair R {i} (stampVisit s a k)
      rw [card_singleton] at m
      refine mem_biUnion.mpr ⟨k,mem_Ico.mpr ⟨lo,hi⟩,mem_biUnion.mpr
        ⟨_,m,mem_image.mpr ⟨_,u,?_⟩⟩⟩
      simp only [List.map_cons,grow,packetStamps,← sizeAppend,List.cons_append,List.nil_append]

#print axioms packetCodes_mem

end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
