import Uniform2754IncompleteTerminalTable
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Terminal
variable {X Y : Type} {m : ℕ}

def packOld : (m : ℕ) → (Fin m → X) → Chain X m
  | 0, _ => ()
  | m+1, x => (x 0, packOld m (fun i => x i.succ))

def packNew : (m : ℕ) → (Fin m → Bool × X) → Y → Tagged X Y m
  | 0, _, y => y
  | m+1, x, y => ⟨(x 0).1,(x 0).2,packNew m (fun i => x i.succ) y⟩

theorem packOldInj : Function.Injective (packOld (X:=X) m) := by
  induction m with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ m ih =>
    intro x y e
    have h : (x 0,packOld m (fun i => x i.succ)) =
        (y 0,packOld m (fun i => y i.succ)) := e
    obtain ⟨a,b⟩ := Prod.mk.inj h
    funext i
    exact Fin.cases a (fun j => congrFun (ih b) j) i

theorem packNewInj {x z : Fin m → Bool × X} {y w : Y}
    (eq : packNew m x y = packNew m z w) : x = z ∧ y = w := by
  induction m with
  | zero => exact ⟨Subsingleton.elim _ _,eq⟩
  | succ m ih =>
    have h : (⟨(x 0).1,(x 0).2,packNew m (fun i => x i.succ) y⟩ :
        Σ _ : Bool, X × Tagged X Y m) =
        ⟨(z 0).1,(z 0).2,packNew m (fun i => z i.succ) w⟩ := eq
    have a := congrArg Sigma.fst h
    have b := congrArg (fun q : Σ _ : Bool, X × Tagged X Y m => q.2) h
    obtain ⟨c,d⟩ := Prod.mk.inj b
    obtain ⟨e,f⟩ := ih d
    refine ⟨?_,f⟩
    funext i
    exact Fin.cases (Prod.ext a c : x 0 = z 0) (fun j => congrFun e j) i

theorem packOldMem (D : Outcomes X) (fee : ℚ≥0) (x : Fin m → X)
    (mem : ∀ i, x i ∈ D.items) : packOld m x ∈ (incoming D fee m).items := by
  induction m with
  | zero => exact mem_singleton_self ()
  | succ m ih =>
    exact mem_product.mpr ⟨mem 0,ih _ (fun i => mem i.succ)⟩

theorem packNewMem (A : FamilyOf Y) (D : Bool → Outcomes X) (x : Fin m → Bool × X)
    (y : Y) (hy : y ∈ A.items) (mem : ∀ i, (x i).2 ∈ (D (x i).1).items) :
    packNew m x y ∈ (appendNew A D m).items := by
  induction m with
  | zero => exact hy
  | succ m ih =>
    exact mem_sigma.mpr ⟨mem_univ _,mem_product.mpr ⟨mem 0,ih _ (fun i => mem i.succ)⟩⟩

#print axioms packOldInj
#print axioms packNewInj
#print axioms packNewMem
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
