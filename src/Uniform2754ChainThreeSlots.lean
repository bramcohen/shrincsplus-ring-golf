import Uniform2754ChainThreeTrace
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


namespace Project


open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Coins.Account Coins.Account.CarrierEncode Paired


open Coins CarrierEvent CarrierEncode.OwnerCode



variable {d a : ℕ}


open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair.Hybrid
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix




variable {hj : j.val ≤ 27} {g : Fin 3 ↪ Fin n} {r : Ticket} {b : Bucket (n+1)} {p : Atom n}

theorem Holds.centerTurn (h : Holds j s hj g k r b p) (hd : j.val+1+d < 44) :
    centerBit j s r (draw k (b 0)) d = Event.turn (b 0) (j.val+1+d) := by
  unfold centerBit
  split
  next l =>
    have le : j.val+1+d < (cut j s hj).val := by simp only [cut];omega
    have e : Event.turn (b 0) (j.val+1+d) =
        (if j.val+1+d ≤ j.val then Event.turn r (j.val+1+d)
        else (firstFrame k r j.val).turnBit false) :=
      congrFun (congrArg Prod.snd h.1) ⟨j.val+1+d,le⟩
    rw [if_neg (by omega : ¬j.val+1+d ≤ j.val)] at e
    exact e.symm
  rfl

theorem Holds.centerSite (h : Holds j s hj g k r b p) (hd : j.val+1+d ≤ 44) :
    center j s r (draw k (b 0)) d = (Event.path k (b 0)).site (j.val+1+d) := by
  induction d with
  | zero =>
    have eq : ∀ i ≤ j.val+1, (Event.path k r).site i = (Event.path k (b 0)).site i := by
      intro i hi
      induction i with
      | zero =>
        have e : Event.owner k (b 0) = Event.owner k r := congrArg Prod.fst h.1
        have q := congrArg Fin.val e.symm
        exact Fin.ext q
      | succ i ih =>
        have le : i < (cut j s hj).val := by simp only [cut];omega
        have e : Event.turn (b 0) i =
            (if i ≤ j.val then Event.turn r i else (firstFrame k r j.val).turnBit false) :=
          congrFun (congrArg Prod.snd h.1) ⟨i,le⟩
        rw [if_pos (by omega : i ≤ j.val)] at e
        rw [Path.follows,Path.follows,ih (by omega)]
        exact congrArg (_root_.Short2755.Primary.RootGame.Alias29.step _) e.symm
    exact eq _ le_rfl
  | succ d ih =>
    rw [center,ih (by omega),h.centerTurn (by omega),←Nat.add_assoc,Path.follows _ (j.val+1+d)]
    rfl

def original (v : Fin (n+1) → View) : Slot (n+1) :=
  ⟨(∃ i : Fin n,(v i.succ).visit) ∨ (∀ c, ∃ i : Fin n,(v i.succ).covers c),
    Fin.cons False fun i => (v i.succ).send⟩

def restarted (g : Fin 3 ↪ Fin n) (v : Fin (n+1) → View) : Slot (n+1) :=
  ⟨(v 0).visit ∨ ∃ i : Fin n, i ∉ Set.range g ∧ (v i.succ).visit,
    Fin.cons (v 0).send fun i => i ∉ Set.range g ∧ (v i.succ).send⟩

theorem originalEq (k : Fin 3) (r : Ticket) (b : Bucket (n+1)) (d : ℕ) :
    before k (fun i : Fin n => b i.succ) r d =
      original (fun i => observed k r (b i) d) := by
  simp only [before,original,observed,watch,Visited,Immediate,Event.tapes,Path.follows]
  rfl

theorem Holds.restartedEq (h : Holds j s hj g k r b p) (e : ℕ) (he : 0 < e)
    (hi : j.val+e < 44) :
    after j s g k (fun i => b i.succ) r (b 0) e =
      restarted g (fun i => observed k r (b i) (j.val+e)) := by
  simp only [after,restarted,observed,watch,Event.tapes,h.centerSite
    (by omega : j.val+1+(e-1) ≤ 44),h.centerTurn (by omega : j.val+1+(e-1) < 44),
    show j.val+1+(e-1)=j.val+e by omega]

#print axioms Holds.centerTurn
#print axioms Holds.centerSite
#print axioms originalEq
#print axioms Holds.restartedEq


def schedule (j : Fin 44) (g : Fin 3 ↪ Fin n) (e : ℕ)
    (V : Fin (n+1) → Trace (alignedStart j)) (t : ℕ) : Demand (n+1) :=
  if l : t < alignedStart j then
    let v := fun i => V i ⟨t,l⟩
    if t < j.val then .pass (original v)
    else if t = j.val then .miss (original v)
    else if e = 0 ∨ t < j.val+e then .pass (restarted g v)
    else if t = j.val+e then .miss (restarted g v)
    else .skip
  else .skip

def charts (j : Fin 44) (k : Fin 3) (r : Ticket) (b : Bucket n) :=
  fun i => historyOf k r (b i) (alignedStart j)

theorem Holds.scheduleEq (h : Holds j s hj g k r b p) (t : ℕ) (ht : t < alignedStart j) :
    request j s g k (fun i => b i.succ) r (b 0) p.1.val t =
      schedule j g p.1.val (charts j k r b) t := by
  have hi := safeCut hj
  simp only [request,schedule,dif_pos ht,charts,historyOf,originalEq]
  split
  · rfl
  split
  · rfl
  split
  · rw [h.restartedEq _ (by omega) (by omega),Nat.add_sub_of_le (by omega : j.val ≤ t)]
  split
  next e =>
    subst t
    rw [h.restartedEq _ (by omega) (by omega)]
  rfl

theorem choicesCongr {m u : ℕ → Demand n} (h : ∀ i < d, m i = u i) :
    choices d m = choices d u := by
  funext l
  apply filter_congr
  intro y _
  exact ⟨fun a i hi e => h i hi ▸ a i hi e,fun a i hi e => (h i hi).symm ▸ a i hi e⟩

#print axioms Holds.scheduleEq
#print axioms choicesCongr


/-- A single prefix row fixes each observed trace and derives all word
tests from the collection. Neither rank digits nor future bits are indices. -/
def row (j : Fin 44) (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    (k : Fin 3) (u : Fin 64) (p : Atom n) (lit : Fin (n+1) → Bool)
    (V : Fin (n+1) → Trace (alignedStart j)) :=
  slice j s hj g k u p lit (schedule j g p.1.val V) (fun i x => x = V i)

theorem rowValid (u : Fin 64) (lit : Fin (n+1) → Bool)
    (V : Fin (n+1) → Trace (alignedStart j)) :
    (row j s hj g k u p lit V).valid (alignedStart j) := sliceValid ..

theorem Holds.inRow (h : Holds j s hj g k r b p) :
    (row j s hj g k r.1.1 p (lights j k r b) (charts j k r b)).contains
      k (alignedStart j) b r := by
  have m := h.sliced (fun i x => x = charts j k r b i) (fun _ => rfl)
  unfold row slice Project.guided
  rw [←choicesCongr h.scheduleEq]
  exact m

#print axioms rowValid
#print axioms Holds.inRow

end Project

end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
