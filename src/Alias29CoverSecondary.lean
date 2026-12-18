import Alias29CoverDistinct
import Alias29CoverClip
namespace Short2755.Primary.RootGame.Alias29.Reentry.Cover.Many
open Finset Contacts _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {H : Type} {f : FrameOf} {p : Tapes H} {t h n : ℕ} {g : ℤ}
theorem clippedKeys {xs : List (Mark H)} {d N : ℤ} (hg : 0<g) (small : g*size h ≤ 1024)
    (tr : ((fields f p t h g).clip N).Trail d N (-1) 0 xs) :
    Function.Injective (fun j : Fin xs.length => (xs.get j).key) := by
  have u (j : Fin xs.length) := (Band.Trail.after _ tr _ (List.get_mem xs j)).1
  intro i j he
  apply Band.inject tr
  have a := (u i).2
  change (xs.get i).key = (xs.get j).key at he
  rw [he] at a
  obtain ⟨m,o⟩ := one a (u j).2 hg small (u i).1 (u j).1
  simp only [Band.clip,fields,m,o]
def roots (f : FrameOf) (p : Tapes H) (t n : ℕ) (g : ℤ) :=
  ∀ z, 0≤z → z < g → f.openSite p t n 0 z
def Packed (f : FrameOf) (p : Tapes H) (t h : ℕ) (g d : ℤ) :=
  ∃ xs, ((fields f p t h g).clip (g*size h-d)).Trail d (g*size h-d) (-1) 0 xs ∧
    Function.Injective (fun j : Fin xs.length => (xs.get j).key)
theorem advance (v : roots f p t n g) (hg : 0<g) (small : g*size h ≤ 1024)
    (hh : h ≤ n) (d : ℤ) (hd : 0≤d) (hn : d≤g*size h) :
    Packed f p t h g d ∨ (h < n ∧ ∃ w : FrameOf, w.reverse=f.reverse ∧
      (∃ y, 0≤y ∧ y+d+1≤g*size h ∧ f.atSite h w.site y) ∧ roots w p (t+h) (n-h) (d+1)) := by
  rcases (fields f p t h g).orRun _ _ hd hn (fun _ _ => le_max_left ..) with
    ⟨xs,tr⟩|⟨y,lo,_,hi,holes⟩
  · exact Or.inl ⟨xs,tr,clippedKeys hg small tr⟩
  have openAll (z : ℤ) (a : y≤z) (b : z < y+(d+1)) : f.openSite p t n h z := by
    have low := lo.trans a
    have high := b.trans_le hi
    apply (frontier f p t g v h hh z low high).resolve_left
    rintro ⟨i,l,x,key,m,r,s⟩
    exact holes z a b ⟨⟨i,x,key⟩,⟨l,m⟩,max_le low r,lt_min high s⟩
  obtain ⟨q,o,j,k⟩ := openAll y le_rfl (by omega)
  have last : h < n := by
    by_contra e
    rw [Nat.sub_eq_zero_of_le (by omega)] at j
    exact k j
  refine Or.inr ⟨last,⟨q,f.reverse⟩,rfl,⟨y,lo,by omega,o⟩,?_⟩
  intro z a b
  obtain ⟨w,r,s,u⟩ := openAll (y+z) (by omega) (by omega)
  exact ⟨w,origin f o r,s,u⟩
#print axioms advance
end Short2755.Primary.RootGame.Alias29.Reentry.Cover.Many
