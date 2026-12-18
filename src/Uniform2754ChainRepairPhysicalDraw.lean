import Uniform2754ChainRepairPhysicalFocused
import Uniform2754ChainRepairPhysicalUnite
import Uniform2754ChainRepairPhysicalAdmission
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

def offered (bs : List ℕ) (q f : ℕ) (R : Ranks (Fin n))
    (a : Fin n → Contacts.Path) (w : Contacts.Path) :=
  ∀ b∈bs,∀ d : Fin 4, Joined (paths a) (45-(b+d.val)) (b+d.val+1) (Sibling w (b+d.val)) ∨
      covered w a R (b+d.val)

def Archive.selected (bs : List ℕ) (g q f : ℕ) (M : Policies)
    (z : Lanes n) (R : Ranks (Fin n)) (a : Fin n → Contacts.Path) (w : Contacts.Path)
    (u : Archive n) :=
  ∃ X : Tracks n, (∀ i b,Models (a i) w b (X i b)) ∧
    guided g q f a w R X z M bs u.rows ∧
    strictRows g q f (Wide.Repair.missing a w R) (Wide.busy a w) X z M bs u.rows ∧
    u=truncate X (Wide.Repair.missing a w R) bs u.rows

instance : DecidableEq (Archive n) := Classical.typeDecidableEq _

theorem draw (h : B≤44) (dates : calendar s bs) (hq : n≤q) (vr : Wave.valid q f)
    (covers : offered bs q f R (play ∘ shifts b x) (goal B (Coins.shift b t)))
    (start : ∀ i,(c i).hot=live (play (shifts b x i)) (goal B (Coins.shift b t)) s)
    (key : ∀ i,i∈K ↔ live (play (shifts b x i)) (goal B (Coins.shift b t)) 36=true)
    (T : Finset (Fin n)) (g : ℕ) (M : Policies) :
    Pays (fun u : Archive n =>
      u.selected bs g q f M (terminalLane T K) R (play ∘ shifts b x) (goal B (Coins.shift b t)) ∧
      u.admits B t s g c bs T K x) (Archive.rate bs) := by
  let a := play ∘ shifts b x
  let w := goal B (Coins.shift b t)
  let m := Wide.Repair.missing a w R
  choose X phys using fun i d => classify (a i) w d
  let policy := pick g m X (terminalLane T K) M bs
  have p := focused (a:=a) (w:=w) (R:=R) policy g M X (terminalLane T K) dates
    (fun _ _ _ => rfl) hq vr covers
  refine narrowPays (truncate X m bs) (fun _ _ eq => congrArg Archive.rows eq) p ?_ ?_
  · intro us legal
    have ok := adaptive (all:=bs) (ascending dates).1 (fun _ _ => rfl) legal.1
    exact ⟨⟨X,phys,ok,legal.2,rfl⟩,afterDraw h dates phys legal.1 start key⟩
  intro us
  exact rateMatch (a:=a) (w:=w) (R:=R) (m:=(truncate X m bs us).masks)
    (bs:=bs) us (fun d mem => by simp [truncate,mem,m])

#print axioms draw
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

