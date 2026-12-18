import Uniform2754CallsQueue

/-! The two half subtrees and the kind-five owner roots. Each physical
pairing uses zero nonce. First reads form an independent full auxiliary
column even if several ticket pairs share a single child. -/
namespace Uniform2754.Calls.Wire
open Alias29.Shortage (Ans merkleNodeOf)
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp Finset BigOperators
noncomputable section
set_option maxHeartbeats 500000
set_option exponentiation.threshold 600

def rootCount : Width → ℕ
  | .w16 => 616 | .w32 => 274 | .w64 => 211

abbrev HSize := Calls.halves
abbrev Side (w : Width) := Quarters × Column (HSize w) 7
abbrev Both (w : Width) := Side w × Side w

def rootQueue (w : Width) :=
  disc (fun _ _ => true) (List.finRange (HSize w)) (List.finRange (HSize w)) (2 * HSize w)

theorem rootLength (w : Width) : rootCount w ≤ (rootQueue w).length := by
  cases w <;> decide +kernel

def rootTickets (w : Width) : Fin (rootCount w) ↪ (Fin (HSize w) × Fin (HSize w)) where
  toFun t := (rootQueue w).get (t.castLE (rootLength w))
  inj' := by
    intro i j h
    have hn : (rootQueue w).Nodup :=
      disc_nodup _ _ _ (List.nodup_finRange _) (List.nodup_finRange _) _
    exact Fin.castLE_injective (rootLength w) (hn.get_inj_iff.mp h)

def sub (o : Fin 64) (b : Fin 2) : Fin 128 := ⟨2*o.val + b.val,by omega⟩

theorem half_loc {p i k} (h : halfRegion p i k) :
    ∃ r : Ring, r.p = p ∧ (if r.row = 0 then r.site.val else r.site.val/2) = i.val ∧
      r.packet = k.val := by
  rcases h with (⟨r,hp,hj,hi,e⟩|⟨r,hp,hj,hi,e⟩)|⟨r,hp,hj,hi,e⟩
  all_goals
    refine ⟨r,hp,?_,e⟩
    simp [hj,hi,children] <;> omega

def bothRegion (p : Position) (o : Fin 64) (k : Packet) :=
  halfRegion p (sub o 0) k ∨ halfRegion p (sub o 1) k

abbrev Base := (Label × Label) × (Label × Label)

def both (w : Width) (p : Position) (o : Fin 64) (l r : Base) :
    Reader Packet Ans (Both w) (bothRegion p o) :=
  (halfTree w p (sub o 0) l.1 l.2).bind (fun _ => halfTree w p (sub o 1) r.1 r.2)
    (by
      intro k hx hy
      obtain ⟨x,_,i,e⟩ := half_loc hx
      obtain ⟨y,_,j,f⟩ := half_loc hy
      rw [Ring.unique (e.trans f.symm)] at i
      have h := i.symm.trans j
      simp [sub] at h)

variable (w : Width) (p : Position) (o : Fin 64)

theorem small : HSize w ≤ 2^129 := by cases w <;> decide

def root (a : Both w) (t : Fin (rootCount w)) : Root :=
  ⟨p,o,route (small w) (a.1.2 0) (rootTickets w t).1,
       route (small w) (a.2.2 0) (rootTickets w t).2⟩

def rootAddr (a : Both w) (t : Fin (rootCount w)) : Packet :=
  ⟨(root w p o a t).packet,(root w p o a t).bound⟩

theorem rootDistinct (a : Both w) : Function.Injective (rootAddr w p o a) := by
  intro u v e
  have h : root w p o a u = root w p o a v := Root.unique (congrArg Fin.val e)
  exact (rootTickets w).injective (Prod.ext
    (route_inj _ _ (congrArg Root.x h)) (route_inj _ _ (congrArg Root.y h)))

def rootRegion (k : Packet) := ∃ r : Root, r.p = p ∧ r.owner = o ∧ r.packet = k.val

private theorem pull {K V I : Type} [Fintype K] [DecidableEq K] [Fintype I]
    [DecidableEq I] [Fintype V] [DecidableEq V] [Nonempty V]
    (f : I → K) (hf : Function.Injective f) (F : (I → V) → ℝ) :
    (𝔼 h, F (h ∘ f)) = 𝔼 a, F a :=
  ex_pull id (fun _ => by simp [filter_eq']) _ hf F

def roots (a : Both w) : Reader Packet Ans (Fin (rootCount w) → Ans) (rootRegion p o) where
  get h := h ∘ rootAddr w p o a
  localRead := by
    intro h g eq
    funext i
    exact eq _ ⟨root w p o a i,rfl,rfl,rfl⟩
  law := pull _ (rootDistinct w p o a)

def ownerRegion (k : Packet) := bothRegion p o k ∨ rootRegion p o k

def owner (l r : Base) :
    Reader Packet Ans (Both w × (Fin (rootCount w) → Ans)) (ownerRegion p o) :=
  (both w p o l r).bind (roots w p o) (by
    rintro k h ⟨z,_,_,hz⟩
    rcases h with h|h
    all_goals
      obtain ⟨x,_,_,hx⟩ := half_loc h
      exact separate x z (hx.trans hz.symm))

theorem root_at (a : Both w)
    (l : Function.Injective (merkleNodeOf ∘ a.1.2 0))
    (r : Function.Injective (merkleNodeOf ∘ a.2.2 0)) (k : Fin (rootCount w)) :
    let left := labelOf ∘ a.1.2 0
    let right := labelOf ∘ a.2.2 0
    let xs := List.finRange (HSize w)
    (disc (fun _ _ => true) (xs.map left) (xs.map right) (2*HSize w))[k.val]? =
      some ((root w p o a k).x,(root w p o a k).y) := by
  dsimp only
  have hk : k.val < (rootQueue w).length := k.isLt.trans_le (rootLength w)
  unfold rootQueue at hk
  rw [discovered,List.getElem?_map,List.getElem?_eq_getElem hk,root,direct _ _ l,direct _ _ r]
  rfl

#print axioms owner
#print axioms root_at
end
end Uniform2754.Calls.Wire
