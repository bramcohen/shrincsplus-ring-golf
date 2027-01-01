import ReaderOwnerLinks2752

/-! Explicit half indices on a successful owner tree. See ReaderOwnerInversion2752.md. -/
noncomputable section
namespace Uniform2752.GiveUp.LogRows.Orders.OwnerModel
open Alias29.Shortage (Ans)
open Uniform2754.Calls (Width halves)
open Uniform2754.Calls.Wire (queue tickets queue_length rootCount rootQueue rootTickets rootLength)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

theorem ticketPrefix {V : Type} (xs : List V) {n : ℕ} (le : n ≤ xs.length) :
    xs.take n = List.ofFn (fun i : Fin n => xs.get (i.castLE le)) := by
  refine List.ext_getElem (by simp [Nat.min_eq_left le]) fun i hi hj => ?_
  rw [List.getElem_take,List.getElem_ofFn] <;> rfl

theorem halfPrefix (w : Width) : queue.take (halves w) = List.ofFn (tickets w) :=
  ticketPrefix queue (by rw [queue_length]; cases w <;> decide)

theorem rootPrefix (w : Width) :
    (rootQueue w).take (rootCount w) = List.ofFn (rootTickets w) :=
  ticketPrefix _ (rootLength w)

def halfHead (load : Inputs) (j : ℕ) (lt : j < 128) :
    Named (PairSite QuarterPorts Endpoint) (2*j) 2 8 :=
  let site : Fin 256 := ⟨j,by omega⟩
  let left := quarterAt load ⟨2*j,by omega⟩
  let right := quarterAt load ⟨2*j+1,by omega⟩
  let pair : (Endpoint × Endpoint) ↪ Atom :=
    ⟨fun a => .ring 0 site 7 0 a.1 a.2,by rintro ⟨x,y⟩ ⟨z,w⟩ e; cases e; rfl⟩
  (left.glue right).addSite (by decide) pair (fun _ => rfl) (fun _ => rfl)

def halfEnd (a : Atom → Ans) (load : Inputs) (w : Width) (j : ℕ) (lt : j < 128)
    (k : Fin (halves w)) : Endpoint :=
  let site : Fin 256 := ⟨j,by omega⟩
  let l := quarterEnd a load ⟨2*j,by omega⟩ (tickets w k).1
  let r := quarterEnd a load ⟨2*j+1,by omega⟩ (tickets w k).2
  linkEnd a 0 site (menuDec (a (.ring 0 site 7 0 l r)))

variable {Q : Type}

theorem half_inv (load : Inputs) (w : Width) (j : ℕ) (lt : j < 128)
    (e : Atom ↪ Q) (z : Q → Ans) {xs : List Endpoint}
    (ok : ((half (halves w)).build ((halfAt load j lt).run.trans e)).tree.evalPhys z = some xs) :
    xs = List.ofFn (halfEnd (z ∘ e) load w j lt) := by
  let site : Fin 256 := ⟨j,by omega⟩
  let b := halfHead load j lt
  obtain ⟨ys,head,out⟩ := seven_inv (square quarter (halves w) menuDec menu_low)
    rfl (by rw [Shape.extra,if_pos rfl]) 0 site rfl rfl b (by decide) e z ok
  obtain ⟨l,r,hl,hr,_,_,eq⟩ := square_inv (m := 5) quarter rfl rfl (halves w)
    menuDec menu_low (b.run.trans e) z head
  have left := List.ofFn_injective (quarter_inv load ⟨2*j,by omega⟩ e z
    (xs := List.ofFn l) hl)
  have right := List.ofFn_injective (quarter_inv load ⟨2*j+1,by omega⟩ e z
    (xs := List.ofFn r) hr)
  change ys = (queue.take (halves w)).map
    (fun ij => menuDec (z (e (.ring 0 site 7 0 (l ij.1) (r ij.2))))) at eq
  rw [out,eq,left,right,halfPrefix,List.map_ofFn,List.map_ofFn] <;> rfl

def Named.shift {P : Type} {i j n k : ℕ} (h : i = j) (b : Named P j n k) : Named P i n k := by
  rw [h]
  exact b

theorem Named.shift_run {P : Type} {i j n k : ℕ} (h : i = j) (b : Named P j n k) :
    (Named.shift h b).run = b.run := by
  subst i
  rfl

def selectedPair (a : Atom → Ans) (load : Inputs) (w : Width) (j : Fin 64)
    (k : Fin (rootCount w)) : Endpoint × Endpoint :=
  (halfEnd a load w (2*j.val) (by omega) (rootTickets w k).1,
   halfEnd a load w (2*j.val+1) (by omega) (rootTickets w k).2)

theorem numberedTip (load : Inputs) (w : Width) (j : Fin 64) (e : Atom ↪ Q)
    (z : Q → Ans) {xs : List Label}
    (ok : ((tip (halves w) (rootCount w)).build
      ((tipAt load j.val j.isLt).run.trans e)).tree.evalPhys z = some xs) :
    Function.Injective (selectedPair (z ∘ e) load w j) ∧
    xs = List.ofFn (fun k =>
      let p := selectedPair (z ∘ e) load w j k
      labelDec (z (e (.tip j p.1 p.2)))) := by
  obtain ⟨l,r,hl,hr,_,_,inj,eq⟩ := tip_inv w _ z ok
  let L := halfAt load (2*j.val) (by omega)
  let R := halfAt load (2*j.val+1) (by omega)
  change ((half (halves w)).build ((Named.shift
    (show 4*j.val = 2*(2*j.val) by omega) L).run.trans e)).tree.evalPhys z = some (List.ofFn l) at hl
  change ((half (halves w)).build ((Named.shift
    (show 4*j.val+2 = 2*(2*j.val+1) by omega) R).run.trans e)).tree.evalPhys z = some (List.ofFn r) at hr
  rw [Named.shift_run] at hl hr
  have left := List.ofFn_injective (half_inv load w (2*j.val) (by omega) e z hl)
  have right := List.ofFn_injective (half_inv load w (2*j.val+1) (by omega) e z hr)
  rw [left,right] at inj eq
  refine ⟨inj,?_⟩
  rw [eq,rootPrefix,List.map_ofFn] <;> rfl

#print axioms ticketPrefix
#print axioms halfPrefix
#print axioms rootPrefix
#print axioms half_inv
#print axioms Named.shift_run
#print axioms numberedTip
end Uniform2752.GiveUp.LogRows.Orders.OwnerModel
end
