import Uniform2754OrdinaryHistoryProbeTreeFront
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
section
namespace Seam.Tree

def internal : ℕ → Finset Boundary
  | 0 => ∅
  | n+1 => merged n (internal n) (internal n)

theorem inside (e : Boundary) (n : ℕ) : e ∈ internal n ↔ layer e < n := by
  induction n generalizing e with
  | zero => simp [internal]
  | succ n ih =>
    rw [internal]
    cases e with
    | joint d => simp [merged,layer]
    | inside b e => cases b <;> simp [merged,layer,ih]

theorem limited {x : Leaves} {n : ℕ} (h : x ∈ all n) : banned x ⊆ internal n := by
  intro e he
  obtain ⟨c,z,hz⟩ := (touches _ _).mp he
  have g := (memWords _ _).mp (selected h hz)
  rw [List.length_append,addressLen] at g
  rw [inside]
  omega

theorem layerCount (n : ℕ) : (internal n).card + (n+1) = 2^n := by
  induction n with
  | zero => simp [internal]
  | succ n ih =>
    rw [internal,mergedCard,pow_succ]
    omega

theorem distinctIndex (e f : Boundary) (g : layer e=layer f) (h : index e=index f) :
    e=f := by
  induction e generalizing f with
  | joint d =>
    cases f with
    | joint i => simp [layer] at g;rw [g]
    | inside b f =>
      have s := indexBound f
      simp only [layer,Nat.succ.injEq] at g
      cases b <;> simp [index,g] at h <;> omega
  | inside a e ih =>
    have r := indexBound e
    cases f with
    | joint i =>
      simp only [layer,Nat.succ.injEq] at g
      cases a <;> simp [index,←g] at h <;> omega
    | inside b f =>
      have s := indexBound f
      simp only [layer,Nat.succ.injEq] at g
      rw [g] at r
      rw [index,index,g] at h
      have k : a=b := by cases a <;> cases b <;> simp at h ⊢ <;> omega
      subst b
      rw [ih f g (Nat.add_left_cancel h)]
#print axioms limited
#print axioms distinctIndex
end Seam.Tree
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Tree
section
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {w : Path} {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {t : ℕ} {S : Finset Probe}

def position (w : Path) (lo : 36≤t) (e : ↥(internal (45-t))) : ↥(entire w) :=
  have h := (inside _ _).mp e.property
  ⟨(⟨t+1+layer e.val-36,by omega⟩,parentAt e.val (Sibling w t)),
    mem_filter.mpr ⟨mem_univ _,parentFront w e.val lo h⟩⟩

theorem distinctParent (x : Site) (e f : Boundary) (g : layer e=layer f) (k : layer f≤9)
    (u : parentAt e x=parentAt f x) : e=f := by
  apply distinctIndex e f g
  have i := indexBound e
  have j := indexBound f
  have h : 2^layer f ≤ (512:ℕ) := Nat.pow_le_pow_right (by decide) k
  rw [g] at i
  have s := congrArg Fin.val u
  simp only [parentAt,g] at s
  omega

theorem positionInj (w : Path) (lo : 36≤t) : Function.Injective (position w lo) := by
  intro e f h
  have u := congrArg (fun x : ↥(entire w) => x.val.1.val) h
  have v := congrArg (fun x : ↥(entire w) => x.val.2) h
  have k := (inside _ _).mp f.property
  simp only [position] at u v
  exact Subtype.ext (distinctParent _ _ _ (by omega) (by omega) v)

def sitesOf (w : Path) (lo : 36≤t) := univ.image (position w lo)

theorem positions (w : Path) (lo : 36≤t) :
    (sitesOf w lo).card + (45-t+1) = 2^(45-t) := by
  rw [sitesOf,card_image_of_injective _ (positionInj _ _),card_univ,Fintype.card_coe,layerCount]
end

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {w : Path} {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {t : ℕ} {S : Finset Probe}

theorem used (tot : ∑ j,v j=1) (w : Path) (lo : 36≤t) (hi : t<44)
    {s : Leaves} (h : s ∈ all (45-t)) (keep : ∀ ys ∈ paths s,Probe.later t ys ∈ S) :
    (∑ u ∈ sitesOf w lo,Center.occupancy v S w ranks (family t (paths s)) u) = blocked s := by
  rw [sitesOf,sum_image (positionInj w lo).injOn]
  have k : (∑ e : ↥(internal (45-t)),if e.val ∈ banned s then (1:ℚ) else 0) =
      (blocked s:ℚ) := by
    let B := (univ : Finset ↥(internal (45-t))).filter (fun e => e.val ∈ banned s)
    have eq : B.image Subtype.val = banned s := by
      ext e
      constructor
      · rintro he
        obtain ⟨x,hx,rfl⟩ := mem_image.mp he
        exact (mem_filter.mp hx).2
      intro he
      exact mem_image.mpr ⟨⟨e,limited h he⟩,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩
    have c := congrArg Finset.card eq
    rw [card_image_of_injective _ Subtype.val_injective,banCount] at c
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact congrArg Nat.cast c
  refine Eq.trans ?_ k
  apply sum_congr rfl
  intro e _
  exact seamUse v ranks tot lo hi h e.val (by simp only [position];omega) rfl keep
end Tree
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
