import Alias29ContactsModeSplit
import Alias29PathWord
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 8500

variable {H : Type} [Fintype H] [DecidableEq H] (p : H → Path) (w : Path)
def paths : Tapes H := ⟨fun j => (p j).site,fun j => (p j).dir,fun j => (p j).follows⟩

variable {b : ℕ} {r : H → Run}

omit [Fintype H] [DecidableEq H] in
theorem eventUsed (m : ∀ j, Models (p j) w (4*b) (r j)) (j : H) :
    (∃ d ∈ range 4, Used (paths p) w (4*b+d) j) ↔
      r j ≠ .dark ∧ (p j).site (4*b) ≠ w.site (4*b) := by
  constructor
  · rintro ⟨d,h,e⟩
    have f := mem_range.mp h
    have z : (slot (p j) w (4*b) d).arrival=true :=
      (arrivalEq ..).mpr (show Used (unitTape (p j)) w (4*b+d) () from e)
    rw [(m j).2 d f] at z
    exact ⟨fun x => by rw [x] at z;contradiction,
      fun x => noActivationFromCenter (paths p) w (t:=4*b) (h:=j) x d f.le (usedFar _ _ e)⟩
  rintro ⟨d,e⟩
  have c := incomingRuns d (mt (current w b (m j)).1.mpr e)
  have h := Run.span (m j).1 d
  exact ⟨(r j).first,mem_range.mpr (by omega),(contact (m j) c).1⟩

omit [Fintype H] [DecidableEq H] in
theorem eventExtra (m : ∀ j, Models (p j) w (4*b) (r j)) (j : H) :
    (∃ d ∈ range 4, Extra (paths p) w (4*b+d) j) ↔ (r j).wide=true := by
  have a (d : ℕ) (hd : d<4) :
      Extra (paths p) w (4*b+d) j ↔ ((r j).atSlot d).extra=true := by
    rw [←(m j).2 d hd]
    exact (extraEq (p j) w _).symm
  constructor
  · rintro ⟨d,h,e⟩
    have z := (a d (mem_range.mp h)).mp e
    cases f : r j <;> rw [f] at z <;> simp only [Run.atSlot,Run.wide] at * <;> (try split_ifs at z) <;>
      first | rfl | contradiction
  intro v
  have l := (m j).1
  cases q : r j <;> rw [q] at v l <;> try contradiction
  rename_i i
  exact ⟨i,mem_range.mpr l,(a i l).mpr (by simp [q,Run.atSlot,Event.extra])⟩

theorem chargedRun {g : H → Stage}
    (m : ∀ j, Models (p j) w (4*b) (r j))
    (live : ∀ j, (p j).site (4*b) = w.site (4*b) ↔ (g j).live=true) :
    Contacts.charge (paths p) w (4*b) = (moving r).card - (centers g).card - hit true r := by
  classical
  have k : centers g ⊆ moving r := by
    intro j hj
    have a := (current w b (m j)).1.mp ((live j).mpr (mem_filter.mp hj).2)
    exact mem_filter.mpr ⟨mem_univ _,fun d => by rw [d] at a;contradiction⟩
  have u : labels (Used (paths p) w) (4*b) 4 = (moving r \ centers g).card := by
    simp only [labels,flag,eventUsed p w m,ne_eq,live]
    rw [←sum_filter,←card_eq_sum_ones]
    congr 1
    ext j
    simp [moving,centers]
  have t : min 1 (labels (Extra (paths p) w) (4*b) 4) = hit true r := by
    rw [labels,hit]
    simp_rw [flag,eventExtra p w m,←sum_filter,←card_eq_sum_ones]
    by_cases h : hasWide r
    · have n : 0 < (univ.filter fun j => (r j).wide=true).card := by
        obtain ⟨j,z⟩ := h;exact card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,z⟩⟩
      rw [if_pos ⟨trivial,h⟩,min_eq_left n]
    have z (j : H) : (r j).wide = false := Bool.eq_false_iff.mpr fun e => h ⟨j,e⟩
    simp [h,z]
  rw [Contacts.charge,u,card_sdiff_of_subset k,t]

def directionFrame (p : H → Path) (w : Path) (b : ℕ) (z : H → Fin (radix b)) : Lanes.Frame :=
  frame (paths p) (fun j => digitAt b (z j)) (fun _ _ => false) (w.route 44) b

omit [DecidableEq H] in
theorem frameValue (v : Word44) (m : ∀ j, Models (p j) (fromRoute v) (4*b) (r j))
    (z : H → Fin (radix b)) :
    (directionFrame p (fromRoute v) b z).f = Frame.outcome b r z := by
  rw [directionFrame,fromEq]
  let d : H → Fin (radix b) → Draw := fun j t => ⟨p j,digitAt b t⟩
  rw [frame,Frame.outcome,admitted]
  simp only [targets]
  apply congrArg Finset.card
  apply filter_congr
  intro a _
  have q := exactDigits d (fromRoute v) (4*b) (fun _ => cap b) z (digitAt b a)
    (fun _ => Paths.bounded b a _)
  refine q.trans ?_
  apply forall_congr'
  intro i
  have k : offer d (fromRoute v) (4*b) (fun _ => cap b) =
      fun j t => offerAt b ((r j).atom 2) t := by
    funext j t
    exact (modelDirect d (fromRoute v) b j t 2 (r j) t (m j) (fun _ => rfl)).2
  rw [k]
  rfl

def liveAt (t : ℕ) := ∃ j, (p j).site t = w.site t
def darkSpot (b : ℕ) := ∃ d ∈ Icc 1 3, ¬ liveAt p w (4*b+d)
def fullFrom (b : ℕ) := ∀ t, 4*b ≤ t → t ≤ 44 → liveAt p w t

omit [DecidableEq H] [Fintype H] in
theorem fullShift (hb : b < 11) :
    fullFrom p w b ↔ liveAt p w (4*b) ∧ ¬ darkSpot p w b ∧ fullFrom p w (b+1) := by
  constructor
  · intro e
    refine ⟨e _ le_rfl (by omega),?_,fun t l h => e t (by omega) h⟩
    rintro ⟨d,hd,n⟩
    have := mem_Icc.mp hd
    exact n (e _ (by omega) (by omega))
  rintro ⟨a,c,e⟩ t l h
  by_cases q : t=4*b
  · rwa [q]
  by_cases u : 4*(b+1) ≤ t
  · exact e t u h
  by_contra v
  exact c ⟨t-4*b,mem_Icc.mpr ⟨by omega,by omega⟩,by rwa [show 4*b+(t-4*b)=t by omega]⟩

omit [DecidableEq H] in
theorem liveCount {g : H → Stage} (o : Overlay b g)
    (h : ∀ j, (p j).site (4*b) = w.site (4*b) ↔ (g j).live=true) :
    liveAt p w (4*b) ↔ o.count.k ≠ 0 := by
  rw [Overlay.count]
  simp [liveAt,centers,← Nat.pos_iff_ne_zero,card_pos,Nonempty,h]

def participants (b : ℕ) :=
  (univ.filter (fun j => (p j).site (4*b) = w.site (4*b))).card +
  labels (Used (paths p) w) (4*b) 4

theorem partEq {g : H → Stage} (m : ∀ j, Models (p j) w (4*b) (r j))
    (live : ∀ j, (p j).site (4*b) = w.site (4*b) ↔ (g j).live=true) :
    participants p w b = (moving r).card := by
  have k : centers g ⊆ moving r := by
    intro j hj
    have a := (current w b (m j)).1.mp ((live j).mpr (mem_filter.mp hj).2)
    exact mem_filter.mpr ⟨mem_univ _,fun d => by rw [d] at a;contradiction⟩
  have u : labels (Used (paths p) w) (4*b) 4 = (moving r \ centers g).card := by
    simp only [labels,flag,eventUsed p w m,ne_eq,live]
    rw [←sum_filter,←card_eq_sum_ones]
    congr 1
    ext j
    simp [moving,centers]
  rw [participants,u,add_comm]
  simp_rw [live]
  exact card_sdiff_add_card_eq_card k

#print axioms frameValue
#print axioms chargedRun
#print axioms partEq
end
end Short2755.Primary.RootGame.Alias29.Reentry
