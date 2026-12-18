import Alias29ContactsTicket
import Alias29Marked
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8500

def vacancy (d : ℕ) (e : Atom) := d ≥ 4 ∨ e.hi ≠ e.visit ∨ (e.lo=3 ∧ e.hi=4 ∧ e.stay=0) ∨ d < e.lo ∨ e.hi < d

theorem offMark {r : Run} {d : ℕ} (v : r.valid) (h : 0 < d)
    (a : (r.atSlot d).central=false) (m : ℕ) : vacancy d (r.atom m) := by
  cases r <;> simp only [Run.valid,Run.atSlot,Run.atom,Run.streak,vacancy] at * <;>
    (try split_ifs at a ⊢) <;> simp only [Event.central,Bool.true_eq_false,and_true] at * <;> omega

theorem physicalMark {p w : Path} {s d : ℕ} {r : Run} (v : Models p w s r)
    (h : 0 < d) (off : p.site (s+d) ≠ w.site (s+d)) (m : ℕ) : vacancy d (r.atom m) := by
  by_cases z : 4 ≤ d
  · exact Or.inl z
  apply offMark v.1 h
  rw [←v.2 d (by omega)]
  exact Bool.eq_false_iff.mpr (mt (sameCenter ..).mp off)

variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Stage}

theorem validRun {s : ℕ} {r : Run} {late : Bool} (h : r ∈ activeRuns s late) :
    r.valid ∧ s ≤ r.first := by
  obtain ⟨i,g,m⟩ := List.mem_flatMap.mp h
  have t := of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp g).2).1
  have k := List.mem_range.mp (List.mem_filter.mp g).1
  simp only [inRuns,List.mem_cons,List.mem_map] at m
  rcases m with rfl|rfl|⟨j,m,rfl⟩ <;> simp only [Run.first,Run.valid] <;> try omega
  simp [streaks] at m
  omega

namespace Frame
variable (f : Frame g) (s : ℕ) (i : f.Pick s)

omit [DecidableEq H] in
theorem goodRun (j : H) : (f.emit s i j).valid := by
  by_cases h : j ∈ f.active
  · have m := List.get_mem (f.runs s ⟨j,h⟩) (i ⟨j,h⟩)
    rw [←activeAt] at m
    rw [runs] at m
    split at m
    · simp only [rootRuns,List.mem_map] at m
      obtain ⟨k,e,t⟩ := m
      rw [←t]
      simp [streaks] at e
      change k ≤ 4
      omega
    exact (validRun m).1
  rw [emit,dif_neg h]
  trivial

theorem limitSurvivors (d v : ℕ) (hd : d < 4)
    (allOff : ∀ j : f.Act, vacancy d ((f.emit s i j.val).atom v)) :
    Reentry.survivors (f.emit s i) ≤ Fintype.card f.Early + Fintype.card f.Late := by
  let z : f.Act → Fin (radix 0) := fun _ => ⟨0,by decide⟩
  let y := f.split
  rw [f.countNext s 0 2 i z,continuing]
  let B := Groups (Fintype.card f.Main) (Fintype.card f.Early) (Fintype.card f.Late)
  let cost : B → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)
  have k : ∑ j : f.Act, cost (y j) =
      Fintype.card f.Early + Fintype.card f.Late := by
    rw [Equiv.sum_comp y cost,Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp [cost]
  refine le_trans ?_ k.le
  apply sum_le_sum
  intro j _
  rw [selected]
  have m := List.get_mem (f.runs s j) (i j)
  rw [←activeAt] at m
  have a := allOff j
  have l := f.goodRun s i j.val
  by_cases c : (g j.val).live=true
  · rw [runs,if_pos c] at m
    obtain ⟨t,_,u⟩ := List.mem_map.mp m
    rw [←u] at a ⊢
    by_cases z : t=4
    · simp [vacancy,Run.atom,Run.streak,z] at a;omega
    simp [Run.atom,Run.streak,z]
  have t : cost (y j) = 1 := by
    have x : (Equiv.sumCompl (fun j : f.Act => (g j.val).live=true)).symm j = Sum.inr ⟨j,c⟩ :=
      (Equiv.sumCompl _).symm_apply_eq.mpr rfl
    simp [cost,y,split,x]
  rw [t,Run.endStay _ _ l]
  cases ((f.emit s i j.val).atSlot 3).live <;> decide


theorem noCenter (b : ℕ) (z : H → Fin (radix b)) (k : Fintype.card f.Main=0)
    (pos : 0 < outcome b (f.emit s i) z) : 0 < Fintype.card f.Early ∧ s=0 := by
  rw [populationEq f s b 2 i z,population,admitted] at pos
  obtain ⟨a,h⟩ := card_pos.mp pos
  have v := (mem_filter.mp h).2 (0 : Fin 4)
  rw [_root_.Alias29.Transform.Dep.maximum] at v
  obtain ⟨j,_,m⟩ := Finset.lt_sup_iff.mp v
  rw [←onSignal] at m
  have c : ¬(g j.val).live=true := by
    intro e
    have h' : 0 < Fintype.card f.Main := Fintype.card_pos_iff.mpr ⟨⟨j,e⟩⟩
    omega
  have h' := List.get_mem (f.runs s j) (i j)
  rw [←activeAt,runs,if_neg c] at h'
  have y := validRun h'
  have l := activeTraits h'
  have u : (f.emit s i j.val).first=0 := by
    by_contra d
    have t : offerAt b ((f.emit s i j.val).atom 2) (z j.val) 0 = 0 := by
      obtain ⟨n,_,e⟩ := List.mem_flatMap.mp h'
      simp only [inRuns,List.mem_cons,List.mem_map] at e
      rcases e with e|e|⟨t,_,e⟩ <;> (first | rw [e] at d ⊢ | rw [←e] at d ⊢) <;>
        simp only [Run.first] at d <;> simp [Run.atom,offerAt,Paths.select,d,Run.streak]
      have := y.1
      rw [← e,Run.valid] at this
      split <;> simp <;> omega
    rw [t] at m;omega
  rw [u] at l
  have e : ¬f.late j.val=true := by
    have := l.2
    simp at this
    simp [this]
  exact ⟨Fintype.card_pos_iff.mpr ⟨⟨⟨j,c⟩,e⟩⟩,by have := y.2;omega⟩

theorem markedOff (b d v : ℕ) (z : f.Act → Fin (radix b)) (h : 0 < d)
    (p : H → Path) (w : Path) (a : ∀ j, Models (p j) w (4*b) (f.emit s i j))
    (off : ∀ j, (p j).site (4*b+d) ≠ w.site (4*b+d)) :
    Paths.keep b (f.atoms s v) d (f.ticket s b v (i,z)) := by
  intro j
  rw [Paths.gate,selected,markAllowed]
  exact decide_eq_true (physicalMark (a j.val) h (off j.val) v)


def vacant (r : H → Run) (d : ℕ) := ∀ j, vacancy d ((r j).atom 2)

omit [DecidableEq H] in
theorem markInvariant (r : Run) (d v : ℕ) :
    vacancy d (r.atom 2) ↔ markAllowed d (r.atom v)=true := by
  simp only [vacancy,markAllowed,decide_eq_true_eq]
  cases r <;> rfl

theorem sameMark (b v : ℕ) (z : f.Act → Fin (radix b)) :
    vacant (f.emit s i) = fun d => Paths.keep b (f.atoms s v) d (f.ticket s b v (i,z)) := by
  funext d
  apply propext
  constructor
  · intro m j
    rw [Paths.gate,selected]
    exact (markInvariant _ _ _).mp (m j.val)
  intro m j
  by_cases h : j ∈ f.active
  · have a := m ⟨j,h⟩
    rw [Paths.gate,selected] at a
    exact (markInvariant _ _ _).mpr a
  rw [emit,dif_neg h]
  exact Or.inr (Or.inl (by decide))

end Frame
#print axioms Frame.markedOff
#print axioms Frame.limitSurvivors
#print axioms Frame.noCenter
#print axioms Frame.sameMark
end
end Short2755.Primary.RootGame.Alias29.Reentry
