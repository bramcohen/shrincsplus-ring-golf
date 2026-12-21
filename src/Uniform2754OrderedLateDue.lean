import Uniform2754OrderedBilled
import Uniform2754OrderedCountSweep
import Uniform2754OrderedExitActual
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {bs : List ℕ} {us : Atlas (Fin n)} {m m' : Masks} {g : ℕ} {X Y : Tracks n}
    {z : Lanes n} {K T : Finset (Fin n)} {v : DrawRanks n} {S : Fin n → Finset Seed}
    {t : Tape} {c : Fin n → Account} {a : Fin n → Contacts.Path} {q f : ℕ}
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {M : Policies} {u : Archive n}
    {x : Fin n → Seed} {b : Bonus n}

namespace Offers

section
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Stopping
variable {G d : ℕ}

variable {a : Contacts.Path} {i : Fin n} {j : Tagged n} {D : Finset Seed}

theorem fullBlock {r : Run} (model : Models a w s r)
    (first : live a w s=true) (last : live a w (s+4)=true) : r=.initial 4 := by
  have zero : (r.atSlot 0).central=true := by rw [←model.2 0 (by decide)];exact first
  have third : (r.atSlot 3).live=true := by
    rw [←model.2 3 (by decide),Reentry.carry]
    exact last
  have mem := (Reentry.liveRuns model.1 zero).1
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp mem
  have valid := model.1
  change b ≤ 4 at valid
  by_cases h : b=4
  · rw [h]
  have small : b ≤ 3 := by omega
  interval_cases b <;> contradiction

theorem fullRate (dates : calendar s bs) (rows : seenRows a w g i m (X i) bs us)
    (endLive : z i=.centered) (on : ∀ t,s ≤ t → t ≤ 36 → live a w t=true) :
    backward g m X z bs us i=.centered ∧ traceRate g m X z i bs us * 2^(36-s) = 1 := by
  induction bs generalizing s us with
  | nil =>
    rw [calendar] at dates
    subst s
    simp [backward,traceRate,endLive]
  | cons b bs ih =>
    cases us with
    | nil => simp [seenRows] at rows
    | cons y ys =>
      obtain ⟨rfl,hi,dates⟩ := dates
      rw [seenRows] at rows
      have start := fullBlock rows.1 (on _ le_rfl (by omega)) (on _ (by omega) hi)
      obtain ⟨nextLane,rate⟩ := ih dates rows.2.2 (fun t lo => on t (by omega))
      constructor
      · rw [backward,earlier,ops,start]
        rfl
      rw [traceRate,start,nextLane,show 36-b=4+(36-(b+4)) by omega,pow_add]
      have eq (vs : List Visit) : oneRate b (.initial 4) vs .centered = (1:ℚ)/2^4 := by
        simp [oneRate,runRate,returnRate,Run.finalBit,Run.first]
      rw [eq,mul_mul_mul_comm,rate]
      norm_num

theorem liveThrough (base : a.site s=w.site s) (run : prefixRun a w s G d)
    (cross : 36-s<G) (on : 36-s ≤ d) :
    ∀ t,s ≤ t → t ≤ 36 → live a w t=true := by
  intro t lo hi
  rcases lo.eq_or_lt with rfl|lt
  · exact (Reentry.sameCenter _ _ _ 0).mpr base
  have h := (run (t-s-1) (by omega)).mpr (by omega)
  rw [Reentry.carry] at h
  unfold live Reentry.slot
  unfold Reentry.slot at h
  rwa [show s+(t-s-1+1)=t by omega] at h
#print axioms fullRate
#print axioms liveThrough
end

section
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Stopping
variable {G d : ℕ}

variable {a : Contacts.Path} {i : Fin n} {j : Tagged n} {D : Finset Seed}

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered (len)

theorem lateFinish {P : ℚ} (hg : G ≤ 8) (hd : d<G) (before : s<36) (on : 36-s ≤ d)
    (run : ∀ x∈D,prefixRun (play x) w s G d)
    (price : (D.card:ℚ) * 2^(min G (d+1)) ≤ P * 2^(36-s)) :
    finish w D .centered P := by
  refine ⟨by simp,?_⟩
  intro a plain _ key
  rcases plain with rfl|rfl
  · have : false=true := key.mpr rfl
    contradiction
  let T := D.filter fun x => ((play x).site 36=w.site 36 ↔ Status.centered.live=true)
  have tr (x) (hx : x∈T) := observedCross (run x (mem_filter.mp hx).1) before (by omega) on
  refine ⟨_,early_input (U:=T) (g:=G-(36-s)) (d:=d-(36-s)) (by omega) (by omega)
    (fun x hx => (mem_filter.mp hx).2.mpr rfl) (fun x hx => (tr x hx).2),?_⟩
  apply le_of_mul_le_mul_right _ (show (0:ℚ)<2^(36-s) by positivity)
  rw [mul_assoc,←pow_add,show len (G-(36-s)) (d-(36-s))+(36-s)=min G (d+1) by unfold len;omega]
  exact (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (show T⊆D from filter_subset _ _))) (by positivity)).trans price

theorem lateDue {ρ : Fin n → Lane → ℚ}
    (dates : calendar s bs) (hg : G ≤ 8) (hd : d<G) (before : s<36) (on : 36-s ≤ d)
    (one : (restricted B g bs S j t i).Nonempty)
    (run : ∀ y∈S i,prefixRun (play y) (goal B t) s G d)
    (base : ∀ y∈S i,(play y).site s=(goal B t).site s)
    (cap : ((S i).card:ℚ) * 2^min G (d+1) ≤ ρ i .centered) :
    due ρ g bs j (goal B t) (restricted B g bs S j t) i := by
  obtain ⟨x,hx⟩ := one
  obtain ⟨mem,rows,key⟩ := inRows hx
  have all := liveThrough (base x mem) (run x mem) (by omega) on
  have endLive : terminalLane j.1.all j.1.live i=.centered := by
    rw [terminalLane,if_pos (key.mp (all 36 before.le le_rfl))]
  obtain ⟨start,rate⟩ := fullRate dates rows endLive all
  unfold due taggedStart
  dsimp only
  rw [Archive.initial,start,endLive]
  refine lateFinish hg hd before on (fun y hy => run y (inRows hy).1) ?_
  rw [mul_assoc,rate,mul_one]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
    (by positivity)).trans cap
#print axioms lateDue
end

end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
