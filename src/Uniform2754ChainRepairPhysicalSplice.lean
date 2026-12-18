import Uniform2754ChainRepairPhysicalRemainder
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


namespace Forest.Physical
open Paths

variable {m : ℕ}

def index (h : m≤n) (i : Fin (n-m)) : Fin n := ⟨m+i.val,by omega⟩
def splice (h : m≤n) (X : Bucket m) (Y : Bucket (n-m)) : Bucket n :=
  fun i => if u : i.val < m then X ⟨i.val,u⟩ else Y ⟨i.val-m,by omega⟩

theorem first (h : m≤n) (X : Bucket m) (Y : Bucket (n-m)) (i : Fin m) :
    splice h X Y (Fin.castLE h i)=X i := by simp [splice]
theorem last (h : m≤n) (X : Bucket m) (Y : Bucket (n-m)) (i : Fin (n-m)) :
    splice h X Y (index h i)=Y i := by simp [splice,index]

def split (h : m≤n) : Bucket n ≃ Bucket m × Bucket (n-m) where
  toFun b := (b ∘ Fin.castLE h,b ∘ index h)
  invFun b := splice h b.1 b.2
  left_inv b := by
    funext i
    by_cases u : i.val < m
    · simp [splice,u]
    simp only [splice,dif_neg u,Function.comp_apply]
    exact congrArg b (Fin.ext (show m+(i.val-m)=i.val by omega))
  right_inv b := Prod.ext (funext (first h b.1 b.2)) (funext (last h b.1 b.2))


theorem double (h : m≤n) (P : Bucket n → Prop) :
    probability P = avg (fun X => probability (fun Y => P (splice h X Y))) := by
  unfold probability
  rw [avgCongr (split h),avgProd]
  rfl

def restPrefix (k : Fin 3) (y : Ticket) (n j m : ℕ) (Y : Bucket (n-m)) :=
  ∀ t,t < j → j+m≤t+10 → prior k y t Y

variable {g : List Tile}
def fits (g : List Tile) : Prop :=
  ∀ u ∈ g,u.1+2 ≤ g.length ∧ 0 ≤ u.2 ∧ u.2≤ size u.1

theorem fitRoute {b : Bucket n} {y : Ticket} {j H : ℕ}
    {xs : List (Cover.Mark (Fin n))} (e : realization k y j H b xs) (hh : H≤11) :
    fits (xs.map Cover.forget) := by
  intro u hu
  obtain ⟨v,m,rfl⟩ := List.mem_map.mp hu
  obtain ⟨_,l,p,_⟩ := (Cover.Band.Trail.after _ e _ m).1
  rw [List.length_map]
  exact ⟨Cover.levels e hh _ m,l,p⟩

#print axioms double
end Forest.Physical
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

