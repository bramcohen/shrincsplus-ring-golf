import Uniform2754OrderedNarrow
import Uniform2754ChainRepairPhysicalTight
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

def witness (B : ℕ) (t : Tape) (s g q f : ℕ) (M : Policies)
    (T K : Finset (Fin n)) (R : Ranks (Fin n)) (S : Fin n → Finset Seed)
    (c : Fin n → Account) (bs : List ℕ) (u : Archive n) :=
  ∃ b x, x ∈ Fintype.piFinset S ∧
    u.selected bs g q f M (terminalLane T K) R (play ∘ shifts b x) (goal B (Coins.shift b t)) ∧
    u.admits B t s g c bs T K x

theorem narrowBound (c : Fin n → Account) (h : B≤44) (dates : calendar s bs)
    (hq : n≤q) (vr : Wave.valid q f)
    (P : Ranks ↥T → Bonus n → (Fin n → Seed) → Prop)
    (event : ∀ A b x,x∈Fintype.piFinset S → P A b x →
      offered bs q f R (play ∘ shifts b x) (goal B (Coins.shift b t)) ∧
      (∀ i,(c i).hot=live (play (shifts b x i)) (goal B (Coins.shift b t)) s) ∧
      (∀ i,i∈K ↔ live (play (shifts b x i)) (goal B (Coins.shift b t)) 36=true) ∧
      terminalTrial B T K (switchRanks T v A) t b.1 x b.2)
    (g : ℕ) (M : Policies) :
    ∃ U : Finset (Archive n),
      (∀ u∈U,witness B t s g q f M T K R S c bs u ∧ 0≤u.rate bs ∧
        compatible g u.masks u.tracks (terminalLane T K) bs u.rows ∧
        (∀ i,u.initial g bs T K i=.centered ↔ (c i).hot=true)) ∧
      avg (fun A => avg (fun b => ∑ x∈Fintype.piFinset S,Contacts.Masks.ind (P A b x))) ≤
        ∑ u∈U,u.rate bs * avg (fun A => renewCount B (narrow (goal B t) g bs K S u) T K (switchRanks T v A) t) := by
  let cond := fun j : Trial T => j.2.2∈Fintype.piFinset S ∧ P j.1 j.2.1 j.2.2
  let test := fun (j : Trial T) (u : Archive n) =>
    u.selected bs g q f M (terminalLane T K) R (play ∘ shifts j.2.1 j.2.2)
      (goal B (Coins.shift j.2.1 t)) ∧ u.admits B t s g c bs T K j.2.2
  have pay (j : Trial T) (k : cond j) : Pays (test j) (Archive.rate bs) := by
    obtain ⟨e,l,r,_⟩ := event j.1 j.2.1 j.2.2 k.1 k.2
    exact draw h dates hq vr e l r T g M
  obtain ⟨U,ok,meet⟩ := unite cond test _ pay
  refine ⟨U,?_,?_⟩
  · intro u hu
    obtain ⟨⟨j,hj,v,w⟩,nn⟩ := ok u hu
    exact ⟨⟨j.2.1,j.2.2,hj.1,v,w⟩,nn,w.2.2,anchor w⟩
  refine byMean (B:=B) S U T K v t P (narrow (goal B t) g bs K S)
    (Archive.rate bs) (fun u hu => (ok u hu).2) ?_
  · intro A b x hx yes
    obtain ⟨W,faces,sum⟩ := meet (A,b,x) ⟨hx,yes⟩
    refine ⟨W,?_,sum⟩
    intro u hu
    obtain ⟨⟨inside,sel,adm⟩,nn⟩ := faces u hu
    exact ⟨⟨inside,narrowMem h dates sel adm.2.1 hx,(event A b x hx yes).2.2.2⟩,nn⟩
#print axioms narrowBound
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
