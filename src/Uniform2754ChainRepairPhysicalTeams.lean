import Uniform2754ChainRepairPhysicalEncode
import Uniform2754ChainRepairPhysicalInduct
import Uniform2754ChainRepairPhysicalMergeRanks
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

abbrev Teams (n : ℕ) := {p : Finset (Fin n) × Finset (Fin n) // p.2 ⊆ p.1}

namespace Teams
def all (i : Teams n) := i.val.1
def live (i : Teams n) := i.val.2
def final (i : Teams n) : Lanes n := terminalLane i.all i.live
def cost (E : ℕ → ℕ → ℚ) (i : Teams n) := E i.live.card (i.all.card-i.live.card)

theorem unique : Function.Injective (final (n:=n)) := by
  have k (i : Teams n) (j) : i.final j=.centered ↔ j∈i.live := by
    by_cases a : j∈i.live <;> by_cases b : j∈i.all <;> simp [final,terminalLane,a,b]
  have t (i : Teams n) (j) : i.final j≠.none ↔ j∈i.all := by
    by_cases a : j∈i.live
    · have b : j∈i.all := i.property a
      simp [final,terminalLane,a,b]
    by_cases b : j∈i.all <;> simp [final,terminalLane,a,b]
  intro i z eq
  apply Subtype.ext
  apply Prod.ext
  · change i.all=z.all
    ext j
    rw [←t,←t,eq]
  change i.live=z.live
  ext j
  rw [←k,←k,eq]
end Teams

abbrev Tagged (n : ℕ) := Σ _ : Teams n,Archive n

def taggedRoute (g : ℕ) (bs : List ℕ) (u : Tagged n) :=
  u.2.route g bs u.1.all u.1.live

def taggedStart (g : ℕ) (bs : List ℕ) (u : Tagged n) :=
  u.2.initial g bs u.1.all u.1.live

def admittedForm (bs : List ℕ) (g q f : ℕ) (M : Policies) (H : Fin n → Bool) (u : Tagged n) :=
  permittedForm bs g q f M u.1.all u.1.live H u.2

theorem uniqueRows {H : Fin n → Bool} {i j : Tagged n}
    (yes : admittedForm bs g q f M H i) (yes' : admittedForm bs g q f M H j)
    (e : i.1.final=j.1.final) (same : taggedRoute g bs i=taggedRoute g bs j) : i=j := by
  obtain ⟨t,u⟩ := i
  obtain ⟨p,y⟩ := j
  change t.final=p.final at e
  obtain rfl := Teams.unique e
  obtain ⟨⟨v,j⟩,_,ok,_⟩ := yes
  obtain ⟨⟨a,b⟩,_,ok',_⟩ := yes'
  have eq : u=y := codeUnique same j b ok ok'
  rw [eq]

theorem actsOn {H : Fin n → Bool} {i : Tagged n} (dates : calendar s bs)
    (yes : admittedForm bs g q f M H i) :
    chainOK g q f M i.1.final bs (taggedRoute g bs i) (taggedStart g bs i) := by
  obtain ⟨⟨v,j⟩,_,ok,_⟩ := yes
  refine routed (v:=v) j.2.2 ok dates ?_
  intro d hd
  exact ⟨by rw [j.1,fullMask,if_pos hd],(j.2.1 d).1⟩

#print axioms uniqueRows
#print axioms actsOn
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

