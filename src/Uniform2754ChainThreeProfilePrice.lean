import Uniform2754ChainThreePrune
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 28000
set_option Elab.async false

open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Grant

variable {k : Fin 3} {n : ℕ} {j : Fin 44} {s : Fin 3}

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix (Role)
open Coins.Account Coins.Account.CarrierPaid Coins.Account.CarrierAlign
open Coins.Account.CarrierEvent Coins.Account.CarrierEncode
namespace Project

open Reentry.Partial.Flex.Wide.Repair.Hybrid
open Reentry.Uniform2754.HighSource
open Coins
open Rolling
open CarrierTapePaid CarrierClose CarrierSupply CarrierRolled CarrierAccept


namespace Opening

variable {hj : j.val ≤ 27} {i : Fin 25}

/-- Owner multiplicity, accepted rank rows, and the remaining constant
factors in one profile charge. -/
def factor (j : Fin 44) (g : Fin 3 ↪ Fin n) (k : Fin 3) (p : Atom n) (z : Profile n j) :=
  let C := OwnerCode.copies k ^ (n+1) * ((∏ l : Fin 11,
    WordCount.total l (schedule j g p.1.val z.traces) (WordCount.times (alignedStart j) l) []) *
    Fintype.card (Leftovers (n+1)))
  Load.unitCap k * (Fintype.card Directions * (C : ℚ) / Fintype.card Ticket) /
    Fintype.card (Bucket (n+1))

def charge (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) (k : Fin 3)
    (p : Atom n) (W : Price) :=
  avg (fun r : HeadBits j => ∑ z ∈ reachableRows s hj g k p r,
    costAt z s hj g k p W r * factor j g k p z)

theorem chargeEq (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    (k : Fin 3) (p : Atom n) (W : Price) :
    charge s hj g k p W =
      ∑ z ∈ profiles s hj g k p,
        (((z.pool s hj g k p).trim (alignedStart j)).tighten (alignedStart j)).idlePrice
          k (alignedStart j) W := by
  have e (r : HeadBits j) := prune s hj g k p r W (factor j g k p)
  unfold charge
  simp_rw [←e]
  rw [avg,sum_comm,sum_div]
  apply sum_congr rfl
  intro z _
  rw [costEq,WordCount.profileCodes,←sum_mul,avg]
  unfold factor
  ring


def eligible (j : Fin 44) (s : Fin 3) (g : Fin 3 ↪ Fin n) (k : Fin 3) (p : Atom n) :=
  feasible j s k p ∧ 0 < fraction j p.1.val p.2 ∧ p.1.val ≤ remaining j ∧
    match p.2 with
    | none => True
    | some (l,_) => l ∉ Set.range g

def candidates (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) (k : Fin 3) (p : Atom n) :=
  if eligible j s g k p then profiles s hj g k p else ∅

theorem covers (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) (k : Fin 3) (p : Atom n) :
    catalog j s hj g k p ⊆ candidates s hj g k p := by
  intro z hz
  have ok := catalogSub hj s g k p hz
  obtain ⟨⟨b,r⟩,e,rfl⟩ := mem_image.mp hz
  obtain ⟨f,q,h⟩ := (mem_filter.mp e).2
  have l : eligible j s g k p := by
    refine ⟨f,q,h.2.2.2.1.1,?_⟩
    obtain ⟨a,_|⟨x,y⟩⟩ := p
    · trivial
    exact h.2.2.2.2.1
  rwa [candidates,if_pos l]

def priced (i : Fin 25) (j : Fin 44) (k : Fin 3) (hj : j.val ≤ 27) (s : Fin 3)
    (W : Price) :=
  ∑ p : Atom (i.val+4), cost j s hj k p *
    (if eligible j s (roles i) k p then charge s hj (roles i) k p W else 0)

def assembled (i : Fin 25) (j : Fin 44) (k : Fin 3) (hj : j.val ≤ 27) (s : Fin 3)
    (M : Menu (i.val+4) j) :=
  (manual i j k hj s M (candidates s hj (roles i) k)
    (covers s hj (roles i) k)).trim.tighten

theorem priceEq (M : Menu (i.val+4) j) :
    (assembled i j k hj s M).price = priced i j k hj s M.table := by
  simp only [assembled,Book.price,Book.tighten,Book.trim,manual,one_mul,priced,chargeEq]
  apply sum_congr rfl
  intro p _
  congr 1
  by_cases h : eligible j s (roles i) k p
  · rw [if_pos h,←show candidates s hj (roles i) k p = profiles s hj (roles i) k p from if_pos h]
    let D := candidates s hj (roles i) k p
    rw [←sum_attach D]
    exact Fintype.sum_equiv D.equivFin.symm _ _ (fun _ => rfl)
  rw [if_neg h]
  apply sum_eq_zero
  intro l _
  have f := l.isLt
  simp [candidates,h] at f

#print axioms chargeEq
#print axioms priceEq


abbrev Menus := ∀ i : Fin 25, ∀ j : Fin 44, ∀ k : Fin 3, ∀ _ : active j k,
  Fin 3 → Menu (i.val+4) j

def cell (M : Menus) (i : Fin 25) (j : Fin 44) (k : Fin 3) (h : active j k) :=
  weight i k * ((i.val+4).descFactorial 3 *
    ∑ s, priced i j k h.1.2 s (M i j k h s).table)

def excess (M : Menus) (i : Fin 25) (j : Fin 44) (k : Fin 3) :=
  if h : active j k then max 0 (cell M i j k h - tripleCell i j k) else 0

theorem byMenus (M : Menus)
    (bound : ∀ i, (∑ j, ∑ k, excess M i j k) ≤
      (reserveTicks i : ℚ)/2^32 + ∑ k, debit i k) :
    totalCost tripleRows ≤ (Prices.targets exactRows).three := by
  let C : Books := fun i j k h s => assembled i j k h.1.2 s (M i j k h s)
  apply byBooks C
  intro i
  simpa only [recordedExcess,recordedCell,C,priceEq,cell,excess] using bound i

#print axioms byMenus

end Opening
end Project

end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
