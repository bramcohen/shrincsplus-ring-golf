import Uniform2754ChainRepairPhysicalMask
import Uniform2754ChainRepairPhysicalSchema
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

def skeleton (r q f : ℕ) (m : Masks) (X : Tracks n) (z : Lanes n) (M : Policies) :
    List ℕ → Atlas (Fin n) → Prop
  | [],[] => True
  | d::ds,y::ys =>
    let h := demand (backward r m X z ds ys)
    (strict (M d h) r q f d (m d) (participants (fun i => X i d)) y ∧
     schema (M d h) r q f d (m d) (participants (fun i => X i d)) y) ∧
      skeleton r q f m X z M ds ys
  | _,_ => False

theorem projectRows (phy : ∀ i d,Models (a i) w d (X i d))
    (guide : guided g q f a w R X z M bs us)
    (select : strictRows g q f (Wide.Repair.missing a w R) (Wide.busy a w) X z M bs us)
    (same : ∀ d∈bs,m d=Wide.Repair.missing a w R d ∧ ∀ i,Y i d=X i d) :
    skeleton g q f m Y z M bs us := by
  induction bs generalizing us with
  | nil => cases us <;> exact guide
  | cons d ds ih =>
    cases us with
    | nil => exact guide
    | cons y ys =>
      have rest (j) (hj : j∈ds) := same j (List.mem_cons_of_mem _ hj)
      obtain ⟨_,eq,_⟩ := project (g:=g) ys z rest
      obtain ⟨k,l⟩ := same d List.mem_cons_self
      rw [guided] at guide
      rw [skeleton]
      refine ⟨?_,ih guide.2 select.2 rest⟩
      have h (i) : Models (a i) w d (Y i d) := by rw [l i];exact phy i d
      rw [eq,k,←activeSet h]
      exact ⟨select.1,forgetPlan guide.1⟩

def fullMask (v : DrawRanks n) (bs : List ℕ) (X : Tracks n) : Masks :=
  fun d => if d∈bs then holes d v (participants fun i => X i d) (fun i => X i d) else []

def Archive.form (bs : List ℕ) (g q f : ℕ) (M : Policies) (z : Lanes n)
    (v : DrawRanks n) (u : Archive n) :=
  u.masks=fullMask v bs u.tracks ∧
    (∀ d,(fun i => u.tracks i d)∈traces (participants (fun i => u.tracks i d)) ∧
      (d∉bs → ∀ i,u.tracks i d=.dark)) ∧
    skeleton g q f u.masks u.tracks z M bs u.rows

theorem erase (yes : u.permitted bs g q f M T K (symbols v) B t) :
    u.form bs g q f M (terminalLane T K) v := by
  refine ⟨funext (fun d => (shaped yes d).1),fun d => (shaped yes d).2,?_⟩
  obtain ⟨b,x,X,phys,guide,sel,e⟩ := yes
  apply projectRows phys guide sel
  intro d hd
  exact ⟨(congrArg (fun r => r.masks d) e).trans (if_pos hd),
    fun i => (congrArg (fun r => r.tracks i d) e).trans (if_pos hd)⟩

#print axioms erase
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

