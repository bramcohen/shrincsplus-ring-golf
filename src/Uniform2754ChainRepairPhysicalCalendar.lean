import Uniform2754ChainRepairPhysicalChoices
import Uniform2754ChainRepairPhysicalItinerary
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
open Paired PhysicalRanks Wide.Repair.Hybrid

def calendar : ℕ → List ℕ → Prop
  | s,[] => s=36
  | s,b::bs => b=s ∧ s+4≤36 ∧ calendar (s+4) bs

def script (r : ℕ) (i : Fin n) (m : ℕ → List (Fin 4)) (R : ℕ → Run) :
    Account → List ℕ → Atlas (Fin n) → List Act
  | c,b::bs,x::xs =>
    let y := choose b c (R b) (readRow r b i (m b) x)
    y :: script r i m R (y.target b c) bs xs
  | _,_,_ => []

theorem labels {p : Menu} {r q z : ℕ} {a : Fin n → Contacts.Path}
    {ds : List (Fin 4)} {us : List (Record (Fin n))} {A : Finset (Fin n)}
    (sm : s+4≤36) (h : plan p r q z s a w ds A us) (i : Fin n) :
    ∀ v∈readRow r s i ds us,v.block=s ∧ v.holds (a i) w := by
  intro v hv
  refine ⟨?_,((readOne sm h i).2 v hv).2.2⟩
  clear h
  induction ds generalizing us with
  | nil => simp [readRow] at hv
  | cons d ds ih =>
    cases us with
    | nil => simp [readRow] at hv
    | cons u us =>
      rw [readRow] at hv
      rcases List.mem_append.mp hv with m|m
      · obtain ⟨k,_,rfl⟩ := List.mem_map.mp m
        simp [stampVisit,sm]
      exact ih m

theorem compile {r q z : ℕ} {a : Fin n → Contacts.Path} {R : Ranks (Fin n)}
    {us : Atlas (Fin n)} {bs : List ℕ} {c : Account} {p : Choose (Fin n)}
    (i : Fin n) (X : ℕ → Run) (dates : calendar s bs)
    (h : Wide.Repair.Hybrid.possible p r q z a w R bs us)
    (m : ∀ b∈bs,Models (a i) w b (X b)) (start : c.hot=live (a i) w s) :
    let acts := script r i (Wide.Repair.missing a w R) X c bs us
    program s c acts ∧ reads (a i) w s acts ∧ (process s c acts).hot=live (a i) w 36 := by
  dsimp only
  induction bs generalizing s c us with
  | nil =>
    rw [calendar] at dates
    subst s
    cases us <;> simp [script,program,reads,process,start]
  | cons b bs ih =>
    cases us with
    | nil => simp [Wide.Repair.Hybrid.possible] at h
    | cons u us =>
      rw [calendar] at dates
      obtain ⟨rfl,small,rest⟩ := dates
      rw [Wide.Repair.Hybrid.possible] at h
      obtain ⟨ok,hit,next⟩ := chooseReal start (m b List.mem_cons_self) (labels small h.1 i)
      obtain ⟨d,e,f⟩ := ih rest h.2 (fun j hj => m j (List.mem_cons_of_mem _ hj)) next
      rw [script]
      exact ⟨⟨small,ok,d⟩,⟨hit,e⟩,f⟩

#print axioms compile
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

