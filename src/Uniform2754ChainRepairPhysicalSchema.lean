import Uniform2754ChainRepairPhysicalBlock
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair.Hybrid
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {H : Type} [DecidableEq H] {V A : Finset H} {t : H → Ticket}
variable {s q z : ℕ} {w : Contacts.Path}
variable {d : Fin 4} {j r g : ℕ} {a : H → Contacts.Path}
def bag (s : ℕ) (d : Fin 4) (base : ℕ) : ℕ → ℕ → Finset H → Packet H → Prop
  | l,g,_,[] => g=0 ∨ l=0
  | 0,_,_,_::_ => False
  | l+1,g,A,(i,k)::xs =>
    0<g ∧ i∉A ∧ base≤k ∧ k<cut s d ∧ bag s d base l (g-capacity s d k) (insert i A) xs

def route (q s : ℕ) (d : Fin 4) (p : Policy) :
    ℕ → ℕ → ℕ → Finset H → List (Finset H) →
    ℕ → ℕ → ℕ → Finset H → Prop
  | j,r,g,A,[],b,h,l,D => feasible q s d j g ∧ stop p j r g=some l ∧
      b=j ∧ h=g ∧ D=A
  | j,r,g,A,U::ys,b,h,l,D => feasible q s d j g ∧ stop p j r g=none ∧
      Disjoint A U ∧ U.card≤r ∧ (U.card=0 ∨ (U.card-1)*capacity s d j<g) ∧
      route q s d p (step j r U.card) (r-U.card) (g-U.card*capacity s d j) (A∪U) ys b h l D

def Record.fits (p : Policy) (r q s : ℕ) (d : Fin 4) (A : Finset H) (g : ℕ) : Record H → Prop
  | .direct i => 0<g ∧ i∉A
  | .ordered ys b h l D xs => route q s d p 1 r g A ys b h l D ∧ bag s d b l h D xs

def schema (p : Menu) (r q z s : ℕ) : List (Fin 4) → Finset H → List (Record H) → Prop
  | [],_,[] => True
  | d::ds,A,x::xs => x.fits (p d A.card) r q s d A (quota s q z d A.card) ∧
      schema p r q z s ds (x.output A) xs
  | _,_,_ => False

variable {p : Policy} {l b h : ℕ} {D : Finset H}

theorem forgetBag {xs : Packet H} (h : legalPacket s d j a w l g A xs) : bag s d j l g A xs := by
  induction xs generalizing l g A with
  | nil => cases l <;> exact h
  | cons y xs ih =>
    cases l with
    | zero => exact h
    | succ l =>
      obtain ⟨i,k⟩ := y
      obtain ⟨pos,dis,lo,hi,_,tail⟩ := h
      exact ⟨pos,dis,lo,hi,ih tail⟩

theorem forgetRoute {ys : List (Finset H)} (m : Trail q s d p a w j r g A ys b h l D) :
    route q s d p j r g A ys b h l D := by
  induction m with
  | done ok last => exact ⟨ok,last,rfl,rfl,rfl⟩
  | take ok e dis size early real tail ih => exact ⟨ok,e,dis,size,early,ih⟩

theorem forgetRow {x : Record H} (m : x.valid p r q s d a w A g) : x.fits p r q s d A g := by
  cases x with
  | direct => exact ⟨m.1,m.2.1⟩
  | ordered => exact ⟨forgetRoute m.1,forgetBag m.2⟩

theorem forgetPlan {P : Menu} {ds : List (Fin 4)} {xs : List (Record H)}
    (m : plan P r q z s a w ds A xs) : schema P r q z s ds A xs := by
  induction ds generalizing xs A with
  | nil => cases xs <;> exact m
  | cons d ds ih =>
    cases xs with
    | nil => exact m
    | cons x xs => exact ⟨forgetRow m.1,ih m.2⟩

#print axioms forgetPlan
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair.Hybrid
