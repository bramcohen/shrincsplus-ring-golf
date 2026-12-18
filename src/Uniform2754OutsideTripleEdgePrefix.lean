import Uniform2754OutsideTripleEdgeExtract
import Uniform2754OutsideTripleEdgeShort
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
open Contacts Batch Finset Uniform2754.HighSource Cover
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
private theorem sumMono (S : List ℕ) {f g : ℕ → ℕ} (le : ∀ i, f i ≤ g i) :
    (S.map f).sum ≤ (S.map g).sum := by
  induction S with
  | nil => simp
  | cons i s ih => simpa only [List.map_cons, List.sum_cons] using Nat.add_le_add (le i) ih

private theorem scanStep (h i r : ℕ) :
    let d := 2^(h-i-1)
    let c := ((r+d)/(2*d))*(2*d)
    Cover.L h i (tile h r i).2 = ↑(c-d) ∧ R h i (tile h r i).2 = ↑(min (2^h) (c+d)) := by
  have a (m n : ℕ) : (↑(m - n) : ℤ) = max 0 ((m:ℤ) - n) := by omega
  have b (m n : ℕ) : (↑(min m n) : ℤ) = min (m:ℤ) n := by omega
  have c (m n : ℕ) : (↑(m/n) : ℤ) = (m:ℤ) / n := by rfl
  dsimp only [Cover.L,R,tile,size]
  rw [a,b]
  simp only [Int.natCast_mul,c,Int.natCast_add,Int.natCast_pow,Nat.cast_ofNat]
  constructor <;> congr 1 <;> ring


def prefixRoutes (h : ℕ) : ℕ → ℤ → ℤ → List (List Tile)
  | 0,_,_ => [[]]
  | n+1,l,r => (List.range h).flatMap fun i =>
    if Cover.legal h l r i then
      let z := tile h r i
      (prefixRoutes h n r (R h i z.2)).map (z :: ·)
    else []

theorem takeRoutes {h k n m : ℕ} {l r : ℤ} {g : List Tile}
    (e : g ∈ routes h k m l r) (cap : k ≤ h) (small : n ≤ m) :
    g.take n ∈ prefixRoutes h n l r := by
  induction n generalizing m l r g with
  | zero => simp [prefixRoutes]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [routes] at e
      obtain ⟨i,q,z⟩ := List.mem_flatMap.mp e
      rw [prefixRoutes]
      refine List.mem_flatMap.mpr ⟨i,List.mem_range.mpr ((List.mem_range.mp q).trans_le cap),?_⟩
      split at z
      next u =>
        obtain ⟨v,d,rfl⟩ := List.mem_map.mp z
        rw [if_pos u]
        exact List.mem_map.mpr ⟨_,ih d (by omega),rfl⟩
      next => simp at z

theorem takeCount (h n l r : ℕ) :
    (prefixRoutes h n (l-1 : ℤ) r).length ≤ paths h h n l r := by
  unfold paths
  induction n generalizing l r with
  | zero => simp [prefixRoutes,quick]
  | succ n ih =>
    rw [prefixRoutes,List.length_flatMap,quick]
    split
    next =>
      rw [←sumRange]
      apply sumMono
      intro i
      dsimp only
      split
      next v =>
        have L' := v.1
        rw [(scanStep h i r).1] at L'
        have g : l ≤ (((r+2^(h-i-1))/(2*2^(h-i-1)))*(2*2^(h-i-1)))-2^(h-i-1) := by omega
        simp only [List.length_map,(scanStep h i r).2,Nat.ble_eq_true_of_le g,nowEq]
        simpa using ih (r+1) (min (2^h) ((((r+2^(h-i-1))/(2*2^(h-i-1)))*(2*2^(h-i-1)))+2^(h-i-1)))
      next => exact Nat.zero_le _
    next w =>
      have e (i : ℕ) : ¬ legal h (l-1:ℤ) r i := by
        intro v
        have p := v.2.2
        have q := (lt_min_iff.mp p).1
        unfold size at q
        have z : (2:ℤ)^h = ↑((2:ℕ)^h) := by push_cast;rfl
        omega
      simp [e]

theorem twelve {h : ℕ} (ht : h=10 ∨ h=11) :
    (templates h 12).card ≤ 176436 ∧ (prefixRoutes h 12 (-1) 0).toFinset.card ≤ 12301240 := by
  have p := (List.toFinset_card_le _).trans (takeCount h 12 0 0)
  have a : (prefixRoutes h 12 (-1) 0).toFinset.card ≤ paths h h 12 0 0 := by simpa using p
  have b := limitScan h 12
  rw [min_eq_left (show h≤12-1 by omega)] at b
  rcases ht with rfl|rfl
  · obtain ⟨u,v⟩ := unpack 10 _ _ (by decide) long10 (by decide)
    exact ⟨b.trans (v.le.trans (by decide)),a.trans (u.le.trans (by decide))⟩
  · obtain ⟨u,v⟩ := unpack 11 _ _ (by decide) long11 (by decide)
    exact ⟨b.trans v.le,a.trans u.le⟩

#print axioms twelve
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
