import Uniform2754ChainRepairPhysicalMergeRanks
import Uniform2754ChainRepairPhysicalTeams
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

theorem meanSpl {I J : Type} [Fintype J] (R : Finset I) (f : I → J → ℚ) :
    avg (fun j => ∑ i∈R,f i j)=∑ i∈R,avg (f i) := by
  simp only [avg,←sum_div];rw [sum_comm]

theorem allTeams {I : Type} [DecidableEq I] (D : Finset I) (S : Fin n → Finset Seed)
    (P : I → Round n → Prop) :
    wholeMean S (fun z => Contacts.Masks.ind (∃ i∈D,P i z)) ≤
      ∑ i∈D,wholeMean S (fun z => Contacts.Masks.ind (P i z)) := by
  unfold wholeMean
  rw [←meanSpl]
  apply avgMono;intro v
  rw [←meanSpl]
  apply avgMono;intro t
  rw [sum_comm (s:=D)]
  refine sum_le_sum fun x _ => ?_
  simp only [Contacts.Masks.ind]
  split
  · rename_i h
    obtain ⟨i,m,e⟩ := h
    exact le_trans (le_of_eq (show (1:ℚ)=(if P i (v,t,x) then 1 else 0) from (if_pos e).symm))
      (single_le_sum (f:=fun j => if P j (v,t,x) then (1:ℚ) else 0)
        (fun _ _ => by split <;> norm_num) m)
  exact sum_nonneg fun _ _ => by split <;> norm_num

def allEvent (D : Finset (Teams n)) (s B q f : ℕ) (bs : List ℕ) (H : Fin n → Bool)
    (z : Round n) : Prop :=
  ∃ i∈D,qualifies s B q f bs i.all i.live H z.1 z.2.1 z.2.2

theorem joinTeams {E : ℕ → ℕ → ℚ} (h : B≤44) (dates : calendar s bs)
    (hq : n≤q) (vr : Wave.valid q f) (D : Finset (Teams n))
    (tbl : ∀ i : Teams n,table8 i.live.card (i.all.card-i.live.card) ≤ i.cost E)
    (pos : ∀ i : Teams n,0 ≤ i.cost E) (ok : ∀ i,stable (S i))
    (H : Fin n → Bool) (C : Tape → Fin n → Account)
    (initial : ∀ t i,ready (goal B t) s (S i) (C t i))
    (hot : ∀ t i,(C t i).hot=H i)
    (g : ℕ) (M : Policies) :
    ∃ V : Finset (Tagged n),
      (∀ j∈V,admittedForm bs g q f M H j) ∧
      wholeMean S (fun z => Contacts.Masks.ind (allEvent D s B q f bs H z)) ≤
        avg (fun t => ∑ u∈V,(u.2.rate bs * u.2.price S (C t) s g bs u.1.all u.1.live E) *
          markedRate bs u.2) := by
  choose U pass le using fun i : Teams n => mergeRanks (K:=i.live) (T:=i.all)
    h dates hq vr (E:=E) (tbl i) (pos i) ok H C initial hot g M
  refine ⟨D.sigma U,?_,?_⟩
  · rintro ⟨i,u⟩ hu
    exact pass i u (mem_sigma.mp hu).2
  refine le_trans (allTeams D S (fun i z => qualifies s B q f bs i.all i.live H z.1 z.2.1 z.2.2)) ?_
  refine (sum_le_sum fun i _ => le i).trans ?_
  rw [←meanSpl]
  apply avgMono;intro t
  rw [sum_sigma]

#print axioms joinTeams
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

