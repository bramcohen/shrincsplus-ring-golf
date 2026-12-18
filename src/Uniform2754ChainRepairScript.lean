import Uniform2754ChainRepairNames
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


namespace Coins

variable {A : Finset (Fin n)} {q z : ℕ} {d : Fin 4} {g l : ℕ}
    {Y : Wide.Repair.Offer (Fin n)} {x : Wide.Repair.Row (Fin n)} {ds : List (Fin 4)}

def fitsRow (s : ℕ) (d : Fin 4) : ℕ → ℕ → List Wide.Ticket → Prop
  | r,g,[] => g=0 ∨ r=0
  | 0,_,_::_ => False
  | r+1,g,t::ts => 0<g ∧ Wide.Repair.legal s d t ∧ t.j≠0 ∧ fitsRow s d r (g-t.credit (Wide.Repair.cut s d)) ts

def permitted (s : ℕ) (d : Fin 4) (g : ℕ) (x : List Wide.Ticket) :=
  fitsRow s d 2 g x ∨ (0<g ∧ ∃ t,x=[t] ∧ Wide.Repair.legal s d t ∧ t.j=0)

theorem stripAllowed (a : Wide.Repair.allowed s d l g A x) :
    fitsRow s d l g (x.map Prod.snd) := by
  induction x generalizing l g A with
  | nil => simpa only [Wide.Repair.allowed,List.map_nil,fitsRow] using a
  | cons p x ih =>
    cases l with
    | zero => simp [Wide.Repair.allowed] at a
    | succ l =>
      obtain ⟨i,t⟩ := p
      rw [Wide.Repair.allowed] at a
      exact ⟨a.1,a.2.2.1,a.2.2.2.1,ih a.2.2.2.2⟩

theorem stripRequest (a : Wide.Repair.request s d g A x) :
    permitted s d g (x.map Prod.snd) := by
  rcases a with v|⟨p,i,t,rfl,_,u,l⟩
  · exact Or.inl (stripAllowed v)
  exact Or.inr ⟨p,t,rfl,u,l⟩

def script (s q z : ℕ) : List (Fin 4) → ℕ → Template → Prop
  | [],_,[] => True
  | d::ds,a,x::xs => permitted s d (Wide.Repair.quota s q z d a) x ∧ script s q z ds (a+x.length) xs
  | _,_,_ => False

def tariffRow (J : ℕ) : ℕ → List Wide.Ticket → ℚ
  | _,[] => 1
  | g,t::ts => if t.j=0 then 1 else min 1 ((t.credit J:ℚ)/g)*tariffRow J (g-t.credit J) ts

def scriptFee (s q z : ℕ) : List (Fin 4) → ℕ → Template → ℚ
  | [],_,[] => 1
  | d::ds,a,x::xs => tariffRow (Wide.Repair.cut s d) (Wide.Repair.quota s q z d a) x * scriptFee s q z ds (a+x.length) xs
  | _,_,_ => 0

theorem stripWeight (J g : ℕ) (x : Wide.Repair.Row (Fin n)) :
    Wide.Repair.weight J g x=tariffRow J g (x.map Prod.snd) := by
  induction x generalizing g with
  | nil => simp [Wide.Repair.weight,tariffRow]
  | cons p x ih =>
    obtain ⟨i,t⟩ := p
    simp only [List.map_cons,Wide.Repair.weight,tariffRow,ih]

theorem stripSchedule (h : Wide.Repair.schedule s q z ds A Y) :
    script s q z ds A.card (tags Y) ∧
      Wide.Repair.quote s q z A.card Y=scriptFee s q z ds A.card (tags Y) := by
  rw [←h.quoteEq]
  induction ds generalizing A Y with
  | nil =>
    cases Y with
    | nil => simp [script,scriptFee,tags,Wide.Repair.factor]
    | cons => simp [Wide.Repair.schedule] at h
  | cons d ds ih =>
    cases Y with
    | nil => simp [Wide.Repair.schedule] at h
    | cons x Y =>
      rw [Wide.Repair.schedule] at h
      obtain ⟨u,e⟩ := ih h.2
      rw [h.1.card.1] at u e
      rw [Wide.Repair.factor,stripWeight,e]
      change script _ _ _ _ _ ((x.map Prod.snd)::tags Y) ∧
        _ = scriptFee _ _ _ _ _ ((x.map Prod.snd)::tags Y)
      rw [script,scriptFee,List.length_map]
      exact ⟨⟨stripRequest h.1,u⟩,rfl⟩
#print axioms stripSchedule
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

