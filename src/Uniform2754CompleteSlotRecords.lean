import Uniform2754CompleteSlotRoute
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

abbrev RecordCode := Hybrid.Sketch × Sizes × ℕ

def recordCodes (s q : ℕ) (a : Fin 4) (policy : Policy) (r g c : ℕ) : Finset RecordCode :=
  (if 0 < g ∧ ¬(Hybrid.feasible q s a 1 g ∧ Hybrid.stop policy 1 r g = some 0) then (pairSizes (stampVisit s a 0) 1).image (fun u => (none,u,c+1)) else ∅) ∪
    (routeCodes s q a policy (Wide.Repair.cut s a+r+1) 1 r g c).biUnion fun e =>
      (packetCodes s a e.base e.finish e.gap e.count).image fun v =>
        (some (e.length,e.base,e.gap,e.finish,v.1),e.sizes ++ v.2.1,v.2.2)

theorem recordCodes_mem {s r : ℕ} {a : Fin 4} {policy : Policy} {A : Finset (Fin n)}
    {x : Hybrid.Record (Fin n)} (R : Finset (Fin n)) (ok : x.fits policy r q s a A g)
    (allow : x.allowed policy r q s a g) :
    (sketch x,stampSizes R (x.stamps s r a),(x.output A).card) ∈ recordCodes s q a policy r g A.card := by
  cases x with
  | direct i =>
    obtain ⟨pos,ne⟩ := ok
    apply mem_union_left
    rw [if_pos ⟨pos,allow⟩]
    have h := sizePair R {i} (stampVisit s a 0)
    rw [card_singleton] at h
    exact mem_image.mpr ⟨_,h,by simp [sketch,Hybrid.Record.stamps,Hybrid.Record.output,ne]⟩
  | ordered ys b h l D xs =>
    refine mem_union_right _ (mem_biUnion.mpr ⟨_,routeCodes_mem R ok.1 (by omega),
      mem_image.mpr ⟨_,packetCodes_mem R ok.2,?_⟩⟩)
    simp only [sketch,Hybrid.Record.stamps,Hybrid.Record.output,sizeAppend]

def slotCodes (s r q f : ℕ) (m : Menu) : Mask → ℕ → Finset SlotWord
  | [],_ => {([],[])}
  | a::ds,c =>
    (recordCodes s q a (m a c) r (Wide.Repair.quota s q f a c) c).biUnion fun u =>
      (slotCodes s r q f m ds u.2.2).image fun t => (u.1::t.1,u.2.1 ++ t.2)

theorem slotCodes_mem {s r : ℕ} {m : Menu} {ds : Mask} {A : Finset (Fin n)}
    {xs : List (Hybrid.Record (Fin n))} (R : Finset (Fin n)) (ok : schema m r q f s ds A xs)
    (chosen : strict m r q f s ds A xs) :
    (xs.map sketch,stampSizes R (stamps s r ds xs)) ∈ slotCodes s r q f m ds A.card := by
  induction ds generalizing A xs with
  | nil =>
    cases xs with
    | nil => exact mem_singleton_self _
    | cons x xs => exact False.elim ok
  | cons a ds ih =>
    cases xs with
    | nil => exact False.elim ok
    | cons x xs =>
      rw [slotCodes]
      refine mem_biUnion.mpr ⟨_,recordCodes_mem R ok.1 chosen.1,mem_image.mpr ⟨_,ih ok.2 chosen.2,?_⟩⟩
      simp only [List.map_cons,stamps,sizeAppend]

#print axioms slotCodes_mem

end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
