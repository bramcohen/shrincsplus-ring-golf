import Uniform2754HighLoadCarrierSupply

/-! Finite enumeration of the physical record rows. The policy may return an arbitrary
packet length. We enumerate that length only at the reached stopping state. -/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair.Hybrid
open Finset
open scoped Classical
noncomputable section

namespace Enumeration
variable {H : Type} [Fintype H] [DecidableEq H]

def packets (s : ℕ) (d : Fin 4) : ℕ → Finset (Packet H)
  | 0 => {[]}
  | l+1 => insert [] ((univ ×ˢ range (cut s d)).biUnion fun x =>
      (packets s d l).image (List.cons x))

theorem packet_mem {s j l g : ℕ} {d : Fin 4} {A : Finset H} {xs : Packet H}
    (h : bag s d j l g A xs) : xs ∈ packets s d l := by
  induction xs generalizing l g A with
  | nil => cases l <;> simp [packets]
  | cons x xs ih =>
    obtain ⟨i,k⟩ := x
    cases l with
    | zero => exact False.elim h
    | succ l =>
      rw [packets]
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨(i,k),
        mem_product.mpr ⟨mem_univ _,mem_range.mpr h.2.2.2.1⟩,
        mem_image_of_mem _ (ih h.2.2.2.2)⟩)

abbrev EndPoint (H : Type) := List (Finset H) × ℕ × ℕ × ℕ × Finset H

def routes (s : ℕ) (d : Fin 4) (p : Policy) :
    ℕ → ℕ → ℕ → ℕ → Finset H → Finset (EndPoint H)
  | 0, _, _, _, _ => ∅
  | fuel+1, j, r, g, A =>
    match stop p j r g with
    | some l => {([],j,g,l,A)}
    | none => univ.biUnion fun U : Finset H =>
        (routes s d p fuel (step j r U.card) (r-U.card) (g-U.card*capacity s d j) (A∪U)).image
          (fun e => (U::e.1,e.2))

theorem route_mem {q s j r g b h l fuel : ℕ} {d : Fin 4} {p : Policy}
    {A D : Finset H} {ys : List (Finset H)}
    (ok : route q s d p j r g A ys b h l D)
    (bound : cut s d - j + r < fuel) : (ys,b,h,l,D) ∈ routes s d p fuel j r g A := by
  induction ys generalizing j r g A fuel with
  | nil =>
    obtain ⟨_,e,rfl,rfl,rfl⟩ := ok
    cases fuel with
    | zero => omega
    | succ fuel => simp [routes,e]
  | cons U ys ih =>
    obtain ⟨feas,e,_,_,_,tail⟩ := ok
    have gp : 0 < g := by by_contra! h; simp [stop, Nat.eq_zero_of_le_zero h] at e
    have rp : 0 < r := by by_contra! h; simp [stop, Nat.ne_of_gt gp, Nat.eq_zero_of_le_zero h] at e
    have live := (feas gp).1
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [routes,e]
      refine mem_biUnion.mpr ⟨U,mem_univ _,mem_image.mpr ⟨(ys,b,h,l,D),ih tail ?_,rfl⟩⟩
      unfold step
      split <;> omega

def records (s : ℕ) (d : Fin 4) (p : Policy) (r g : ℕ) (A : Finset H) :
    Finset (Record H) :=
  univ.image Record.direct ∪
    (routes s d p (cut s d + r + 1) 1 r g A).biUnion fun ⟨ys,b,h,l,D⟩ =>
      (packets s d l).image (Record.ordered ys b h l D)

theorem record_mem {q s r g : ℕ} {d : Fin 4} {p : Policy} {A : Finset H}
    {x : Record H} (ok : x.fits p r q s d A g) : x ∈ records s d p r g A := by
  cases x with
  | direct i => exact mem_union_left _ (mem_image_of_mem _ (mem_univ i))
  | ordered ys b h l D xs =>
    refine mem_union_right _ (mem_biUnion.mpr ⟨(ys,b,h,l,D),route_mem ok.1 (by omega),?_⟩)
    exact mem_image_of_mem _ (packet_mem ok.2)

def rows (m : Menu) (r q f s : ℕ) : List (Fin 4) → Finset H → Finset (List (Record H))
  | [], _ => {[]}
  | d::ds, A =>
    (records s d (m d A.card) r (quota s q f d A.card) A).biUnion fun x =>
      (rows m r q f s ds (x.output A)).image (List.cons x)

theorem row_mem {m : Menu} {r q f s : ℕ} {ds : List (Fin 4)} {A : Finset H}
    {xs : List (Record H)} (ok : schema m r q f s ds A xs) :
    xs ∈ rows m r q f s ds A := by
  induction ds generalizing A xs with
  | nil => cases xs <;> simp_all [rows,schema]
  | cons d ds ih =>
    cases xs with
    | nil => exact False.elim ok
    | cons x xs =>
      rw [rows]
      exact mem_biUnion.mpr ⟨x,record_mem ok.1,mem_image_of_mem _ (ih ok.2)⟩

end Enumeration
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair.Hybrid

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
namespace Coins.Account.CarrierFinite
open Colors Rolling Wide.Repair.Hybrid PhysicalRanks

variable {n g q f d : ℕ} {M : Policies}

def lanes (n : ℕ) : Finset (Lanes n) :=
  Fintype.piFinset fun _ => ({.centered, .a, .b, .c, .d, .none} : Finset Lane)

theorem lane_mem (z : Lanes n) : z ∈ lanes n := by
  apply Fintype.mem_piFinset.mpr
  intro i
  cases z i <;> simp

def masks := ([0,1,2,3] : List (Fin 4)).sublists.toFinset

def legs (n g q f d : ℕ) (M : Policies) : Finset (Leg n) :=
  (lanes n).biUnion fun z =>
    (univ : Finset (Finset (Fin n))).biUnion fun A =>
      (traces A).biUnion fun Y =>
        masks.biUnion fun mask =>
          (Enumeration.rows (M d (demand z)) g q f d mask A).image
            fun xs => (⟨Y,mask,xs,z⟩ : Leg n)

theorem leg_mem {u : Leg n} (ok : u.valid g q f d M) : u ∈ legs n g q f d M := by
  obtain ⟨tr,_,sch,_,j,_,y,eq⟩ := ok
  have hm : u.mask ∈ masks := by
    rw [eq]
    exact List.mem_toFinset.mpr (List.mem_sublists.mpr (List.filter_sublist))
  exact mem_biUnion.mpr ⟨u.next,lane_mem _,
    mem_biUnion.mpr ⟨participants u.run,mem_univ _,
      mem_biUnion.mpr ⟨u.run,tr,mem_biUnion.mpr ⟨u.mask,hm,
        mem_image.mpr ⟨u.row,Enumeration.row_mem sch,rfl⟩⟩⟩⟩⟩

def bins (n g q f d : ℕ) (M : Policies) : Finset (Bin n) :=
  (legs n g q f d M).image (groupOf g d)

theorem bin_mem {z : Lanes n} {b : Bin n} (ok : b.available g q f d M z) :
    b ∈ bins n g q f d M := by
  obtain ⟨u,_,valid,rfl⟩ := ok
  exact mem_image_of_mem _ (leg_mem valid)

#print axioms bin_mem
end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
