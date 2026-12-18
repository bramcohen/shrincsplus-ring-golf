import Alias29CoverSplitRole
namespace Short2755.Primary.RootGame.Alias29.Reentry.Cover
open Contacts _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 1700000
set_option maxRecDepth 14000
abbrev Tile := ℕ × ℤ
def tile (h : ℕ) (r : ℤ) (i : ℕ) : Tile :=
  let d := size (h-i-1)
  (i,(r+d)/(2*d))
theorem tileForced {h i : ℕ} {r x : ℤ} (a : L h i x ≤ r) (b : r < R h i x) :
    (i,x) = tile h r i := by
  let d := size (h-i-1)
  have p : 0 < 2*d := by have : 1 ≤ d := size_pos _;omega
  have u : (2*x-1)*d ≤ r := (max_le_iff.mp a).2
  have v : r < (2*x+1)*d := (lt_min_iff.mp b).2
  rw [Int.sub_mul,Int.one_mul,Int.mul_comm 2 x,Int.mul_assoc] at u
  rw [Int.add_mul,Int.one_mul,Int.mul_comm 2 x,Int.mul_assoc] at v
  refine Prod.ext rfl ?_
  change x = (r+d)/(2*d)
  symm
  apply le_antisymm
  · have e := (Int.ediv_lt_iff_lt_mul p).mpr (show r+d < (x+1)*(2*d) by
      rw [Int.add_mul,Int.one_mul];omega)
    omega
  · exact (Int.le_ediv_iff_mul_le p).mpr (by omega)
def legal (h : ℕ) (l r : ℤ) (i : ℕ) : Prop :=
  let x := (tile h r i).2
  l < L h i x ∧ L h i x ≤ r ∧ r < R h i x
instance (h : ℕ) (l r : ℤ) (i : ℕ) : Decidable (legal h l r i) := by unfold legal;dsimp;infer_instance
def routes (h cap : ℕ) : ℕ → ℤ → ℤ → List (List Tile)
  | 0,_,r => if r=size h then [[]] else []
  | n+1,l,r => (List.range cap).flatMap fun i =>
    if legal h l r i then
      let z := tile h r i
      (routes h cap n r (R h i z.2)).map (z :: ·)
    else []
def forget {H : Type} (m : Mark H) : Tile := (m.i,m.x)
variable {H : Type} {f : FrameOf} {p : Tapes H} {t h cap : ℕ} {l r : ℤ} {xs : List (Mark H)}
theorem route (e : (profile f p t h).Trail 0 (size h) l r xs)
    (b : ∀ m ∈ xs, m.i < cap) : xs.map forget ∈ routes h cap xs.length l r := by
  induction e with
  | done => simp [routes]
  | @take l r m xs u v t ih =>
    have a : L h m.i m.x ≤ r := by simpa [profile] using u.2.1
    have c : r < R h m.i m.x := u.2.2
    have z := tileForced a c
    have q : legal h l r m.i := by unfold legal;rw [←z];exact ⟨v,a,c⟩
    rw [List.length_cons,routes,List.mem_flatMap]
    refine ⟨m.i,List.mem_range.mpr (b m List.mem_cons_self),?_⟩
    rw [if_pos q,←z]
    simp only [add_zero] at ih
    exact List.mem_map.mpr ⟨_,ih (fun y hy => b y (List.mem_cons_of_mem _ hy)),rfl⟩
theorem enumerated (e : Complete f p t h xs) (hh : h ≤ 11) :
    xs.map forget ∈ routes h (min h (xs.length-1)) xs.length (-1) 0 := by
  apply route e
  intro m hm
  have l := levels e hh m hm
  exact lt_min (Band.Trail.after _ e _ hm).1.1 (by omega)
def triples : List (List Tile) := [[(0,0),(1,1),(1,2)],[(1,0),(1,1),(0,1)],[(1,0),(1,1),(1,2)]]
theorem tripleList : ∀ n : Fin 10, routes (n.val+2) 2 3 (-1) 0 = triples := by decide +kernel
theorem triple (e : Complete f p t h xs) (hh : h ≤ 11) (l : 2 ≤ h) (len : xs.length=3) :
    xs.map forget ∈ triples := by
  have a := enumerated e hh
  rw [len,show min h (3-1) = 2 by omega] at a
  have q := tripleList ⟨h-2,by omega⟩
  simp only [Nat.sub_add_cancel l] at q
  exact q ▸ a
#print axioms triple
#print axioms route
end Short2755.Primary.RootGame.Alias29.Reentry.Cover
