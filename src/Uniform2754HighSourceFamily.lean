import Uniform2754HighSourceHistory
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

variable {k : Fin 3} {n i h : ℕ} {x : Ticket} {H : Fin n → Ticket → Prop}
def Incoming.fee (v : Incoming k n i x H) (a : Fin n) :=
  v.rate a * (degreeScale k.val (i+1)/2048)

theorem Incoming.nn (v : Incoming k n i x H) (a : Fin n) : 0 ≤ v.fee a := by
  have g : 0 ≤ degreeScale k.val (i+1) := le_trans (by norm_num : (0:ℚ)≤1) (le_max_left ..)
  exact mul_nonneg (v.pos _) (by positivity)

theorem Incoming.individual (v : Incoming k n i x H) (hh : h≤11) (last : i+h≤44)
    (xs : List (Cover.Mark (Fin n))) (m : xs ∈ menu k n i h hh x) :
    probability (fun b => history H b ∧ shape k (Event.path k x) i xs b) ≤
      probability (history H) * sizeFactor xs.length *
      (∏ a ∈ owners xs, v.fee a) * returnPrice xs := by
  obtain ⟨_,_,_,_,b,_,w⟩ := menuValid k n i h hh x xs m
  let A := fun b => history H b ∧ shape k (Event.path k x) i xs b
  by_cases event : ∃ a, A a
  · obtain ⟨a,u,g⟩ := event
    have e := replayShape (k:=k) (x:=x) (i:=i) (h:=h) (a:=b) w g
    obtain ⟨y,z⟩ := v.describe hh last e u
    have bound := shapePrice y e hh (by omega) z
      (fun a _ => (v.exposed a).later (by omega))
    exact le_trans (probMono (fun _ t => ⟨t,t.2⟩)) bound
  have zero : probability A=0 := by simp [probability,avg,Masks.ind,not_exists.mp event]
  change probability A ≤ _
  rw [zero,bitsPrice]
  have sf : 0 ≤ sizeFactor xs.length := by unfold sizeFactor;split <;> norm_num
  exact mul_nonneg (mul_nonneg (mul_nonneg (probNN _) sf)
    (prod_nonneg fun a _ => v.nn a)) (by positivity)

def Incoming.bill (v : Incoming k n i x H) (hh : h≤11) :=
  ∑ u ∈ (menu k n i h hh x).image code, probability (history H) * sizeFactor u.route.length *
    (1/2:ℚ)^u.bits * orderedCost univ v.fee u.degree

theorem Incoming.complete (v : Incoming k n i x H) (hh : h≤11) (last : i+h≤44) :
    probability (fun b => whole i h k n b x ∧ history H b) ≤ v.bill hh := by
  refine patternMenu k x hh i (history H) (fun _ => v.fee)
    (fun u => probability (history H) * sizeFactor u.route.length) (fun _ => v.nn) ?_ ?_
  · intro u
    apply mul_nonneg (probNN _)
    unfold sizeFactor;split <;> norm_num
  intro xs m
  simpa only [code,List.length_map] using v.individual hh last xs m

theorem historyFamily (k : Fin 3) (n i h : ℕ) (hh : h≤11) (last : i+h≤44) (K : Occurrence)
    {α : Type} (sets : Ticket → Finset α)
    (F : Ticket → α → Fin n → Ticket → Prop)
    (v : ∀ x a, Incoming k n i x (F x a))
    (cover : ∀ x b, retain (whole i h) K k n b x →
      ∃ a ∈ sets x, history (F x a) b) :
    occurrenceCost (retain (whole i h) K) k n ≤
      Load.unitCap k * avg (fun x => ∑ a ∈ sets x, (v x a).bill hh) := by
  apply casesCost k n _ _ (fun x a b => whole i h k n b x ∧ history (F x a) b)
  · intro x b t
    obtain ⟨a,m,z⟩ := cover x b t
    exact ⟨a,m,t.1,z⟩
  exact fun x a _ => (v x a).complete hh last
#print axioms historyFamily
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
