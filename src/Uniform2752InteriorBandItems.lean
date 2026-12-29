import Uniform2752InteriorBandTariff
import Mathlib

/-! Read the nonempty selection entries and their packed
columns directly from the tariff algorithm. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Transform
open Uniform2752InteriorBandTariff
set_option autoImplicit false

abbrev Pair := List ℕ × ℕ

def scale (K : Consts) (j : List ℕ) :=
  j.foldl (fun s x => s * (K.common / K.shape.getD x 1)) 1

def item (K : Consts) (t p : Pair) : Item :=
  let j := p.1.map code
  (keyOf j,j,(removeAll (t.1.map code) j).map (fun x => K.groups.getD x 0),
    scale K j * (t.2 * K.unit^(4-t.1.length)) * p.2)

def entries (K : Consts) (t : Pair) := ((parts t.1).drop 1).map (item K t)

def items (K : Consts) (q c : ℕ) := (polynomial K q c).flatMap (entries K)

def sorted (K : Consts) (q c : ℕ) :=
  msort (fun x y : Item => decide (x.1 ≤ y.1)) 20 (items K q c)

def line (g : List Item) :=
  ((g.head?.map (·.2.1.length)).getD 0,
    g.foldl (fun r it => radd r it.2.2.1 it.2.2.2) [])

def lines (K : Consts) (q c : ℕ) (i : ℕ) :=
  ((groupItems (sorted K q c)).map line).filter (·.1 == i+1)

def column (K : Consts) (q c : ℕ) (i : ℕ) :=
  pack K ((lines K q c i).foldl (fun rows p => keep rows p.2) [])

private theorem zip_map {X Y Z : Type} (l : List X) (f : X → Y) (g : X → Z) :
    (l.map f).zip (l.map g) = l.map fun a => (f a,g a) := by
  induction l <;> simp_all

theorem columns (K : Consts) (q c : ℕ) :
    (tariff K q c).columns = (List.range 4).map (column K q c) := by
  unfold tariff
  dsimp only
  rw [zip_map,List.flatMap_map,List.map_map]
  rfl

theorem column_at (K : Consts) (q c i : ℕ) (hi : i < 4) :
    (column K q c i,i) ∈ (tariff K q c).columns.zipIdx := by
  rw [columns]
  exact List.mem_iff_getElem.mpr ⟨i,by simpa using hi,by simp⟩

#print axioms column_at
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Transform
