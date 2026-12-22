import Uniform2754ChainLateProofSatInvoice
import Uniform2754ChainLateProofSatUnknown
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
open Contacts Paths Finset Batch
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

/-- w is the concrete window, v the window passed to the verifier. -/
structure WindowCovers (n age : ℕ) (w v : Window) : Prop where
  size : v.k+v.x+v.y+v.z ≤ n
  center : w.k = v.k
  recent : w.x = v.x
  mark : w.tx = v.tx
  tail : (age = 1 ∧ v.y = 0 ∧ w.y+w.z ≤ v.z) ∨
    (age = 2 ∧ w.y = v.y ∧ w.ty = v.ty ∧ w.z ≤ v.z) ∨ (age = 3 ∧ w = v)

variable {n age : ℕ} {w v : Window}

theorem WindowCovers.count (h : WindowCovers n age w v) : w.x+w.y+w.z ≤ v.x+v.y+v.z := by
  have := h.recent
  rcases h.tail with h|h|⟨_,rfl⟩ <;> omega

theorem WindowCovers.concrete (h : WindowCovers n age w v) : w.k+w.x+w.y+w.z ≤ n := by
  have := h.count
  have := h.center
  have := h.size
  omega

theorem up4_ge (x : ℕ) : x ≤ up4 x := by unfold up4; omega

theorem WindowCovers.step (h : WindowCovers n age w v) (b j a s : ℕ) (hs : s ≤ j) (hj : j+v.x ≤ n) :
    WindowCovers n (depth b age v j) (move w n j s (Badges.raise a))
      (shift n age v j a s (depth b age v j)) := by
  have ex := h.recent
  have et := h.mark
  by_cases r : (b = 0 ∨ j ≤ 5) ∧ j+v.x+v.y ≤ 9
  · rw [depth,if_pos r]
    rcases h.tail with ⟨rfl,hy,hz⟩|⟨rfl,ey,ty,hz⟩|⟨rfl,rfl⟩
    · have := up4_ge v.z
      refine ⟨?_,rfl,rfl,rfl,Or.inr (Or.inl ⟨rfl,ex,et,?_⟩)⟩ <;>
        simp only [shift,move,show min 3 (1+1) = 2 by decide,show (2:ℕ) ≠ 1 by decide,
          if_false,if_true] <;> omega
    · have e : move w n j s (Badges.raise a) = move v n j s (Badges.raise a) := by
        simp only [move,ex,et,ey,ty]
      rw [e]
      exact ⟨by change s+(j-s)+v.x+min v.y (n-v.x-j) ≤ n; omega,
        rfl,rfl,rfl,Or.inr (Or.inr ⟨rfl,rfl⟩)⟩
    exact ⟨by change s+(j-s)+w.x+min w.y (n-w.x-j) ≤ n; omega,
      rfl,rfl,rfl,Or.inr (Or.inr ⟨rfl,rfl⟩)⟩
  rw [depth,if_neg r]
  have bound := up4_ge (v.x + if age = 1 then v.z else v.y)
  have y : w.y ≤ if age = 1 then v.z else v.y := by
    rcases h.tail with ⟨rfl,_,_⟩|⟨rfl,_,_,_⟩|⟨rfl,rfl⟩ <;> simp <;> omega
  refine ⟨?_,rfl,rfl,rfl,Or.inl ⟨rfl,rfl,?_⟩⟩ <;>
    simp only [shift,move,if_true] <;> omega

#print axioms WindowCovers.step
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
open Contacts Paths Finset Batch
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

open Coarse (each)
variable {u b n age : ℕ} {w v : Window}

theorem rateLen (u b : ℕ) (h : WindowCovers n age w v) :
    (rates u b n age v).length = n-v.k-v.x := by
  have cohort (a t m : ℕ) : (Packed.cohort (den u b) a t m).length = m := by
    cases m <;> simp [Packed.cohort]
  have z := h.size
  rcases h.tail with ⟨rfl,e,_⟩|⟨rfl,_,_,_⟩|⟨rfl,rfl⟩ <;>
    simp [rates,Packed.detail,cohort] <;> omega

theorem eqThree (u b z L : ℕ) (hd : 0 < den u b) :
    (Packed.cohort (den u b) 3 2 z ++ List.replicate (L-z) (Packed.old u b)).map
      (Packed.fraction (den u b)) = fill (fresh u b) L [warm] z := by
  rw [List.map_append,Packed.cohortEq hd (Packed.divisible u b),List.map_replicate,Packed.fresh]
  cases z with
  | zero => simp [Fine.group,stack,fill,fresh]
  | succ z =>
    simp only [Fine.group,stack,List.cons_append,fill,List.headD_cons,List.tail_cons,fillNil,
      show L-1-z=L-(z+1) by omega]
    norm_num [Fine.quoteRate,budget,each,warm,fresh]

theorem eqBoth (u b z L : ℕ) (hd : 0 < den u b) :
    (List.replicate (min 1 z) (Packed.band (den u b) 0 4) ++
      (Packed.cohort (den u b) 3 2 (z-1) ++ List.replicate (L-z) (Packed.old u b))).map
      (Packed.fraction (den u b)) = fill (fresh u b) L [each 4,warm] z := by
  cases z with
  | zero => simp [Packed.cohort,fill,fresh,Packed.fresh]
  | succ z =>
    have e := eqThree u b z (L-1) hd
    rw [show L-1-z=L-(z+1) by omega] at e
    rw [List.map_append,List.map_replicate,show z+1-1=z by omega,e,fill,
      Packed.scaledBand hd (Packed.divisible u b) 0 0 4]
    norm_num [show min 1 (z+1) = 1 by omega,Fine.quoteRate,each,List.replicate_succ]

theorem gridLe (hu : Width u) (hb : b < 11) (h : WindowCovers n age w v) :
    Below (Fine.grid n u b w) ((rates u b n age v).map (Packed.fraction (den u b))) := by
  have hd := Packed.denPos hu b
  have z := h.size
  have k := h.center
  have x := h.recent
  rcases h.tail with ⟨rfl,hy,hz⟩|⟨rfl,hy,ht,hz⟩|⟨rfl,rfl⟩
  · simp only [rates,if_true,hy,Nat.sub_zero,eqBoth u b _ _ hd,Fine.grid,k,x,
      show n-v.k-v.x-w.y-w.z=n-v.k-v.x-(w.y+w.z) by omega]
    exact unknownLe hu hb _ _ _ _ _ _ hz (by omega)
  · simp only [rates,show (2:ℕ) ≠ 1 by decide,if_false,if_true,List.map_append,
      Packed.cohortEq hd (Packed.divisible u b),List.map_replicate,Packed.fresh,Fine.grid,k,x,hy,ht]
    have e := eqThree u b v.z (n-v.k-v.x-v.y) hd
    simp only [List.map_append,Packed.cohortEq hd (Packed.divisible u b),
      List.map_replicate,Packed.fresh] at e
    rw [e]
    exact attach (Fine.groupSafe _ _ _) (safeFill (freshNN ..) (by simp [warmLe]) _ _)
      (fun _ _ _ _ => le_rfl) (ageTwoLe hu hb _ _ _ _ hz (by omega))
  simp only [rates,show (3:ℕ) ≠ 1 by decide,show (3:ℕ) ≠ 2 by decide,if_false,
    Packed.detailEq u b n w hd]
  exact fun _ _ _ _ => le_rfl

#print axioms gridLe
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
open Contacts Paths Finset Batch
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

variable {u b n k : ℕ} {L R : List Packed.Pair}

theorem branchBelow (hu : Width u) (hL : L.length ≤ n) (hR : R.length ≤ n)
    (h : Below (L.map (Packed.fraction (den u b))) (R.map (Packed.fraction (den u b))))
    (H : ℕ → ℕ → ℕ) :
    Packed.branch u b n k L H ≤ Packed.branch u b n k R H := by
  let F := fun a l => (Packed.bump b n k H a l : ℚ) / (1:ℕ)
  have x := h F (fun _ _ => by unfold F; positivity) 0 0
  rw [Packed.scheduleNat L n _ 1 (Packed.denPos hu b) hL F (Packed.bump b n k H) (by intros; rfl),
    Packed.scheduleNat R n _ 1 (Packed.denPos hu b) hR F (Packed.bump b n k H) (by intros; rfl)] at x
  simp only [Nat.cast_one,div_one] at x
  have hd := Packed.denPos hu b
  unfold Packed.branch
  exact_mod_cast (div_le_div_iff_of_pos_right (by positivity : (0:ℚ) < (den u b:ℚ)^n)).mp x

theorem branchTrim (hu : Width u) (hL : L.length ≤ n) (H : ℕ → ℕ → ℕ) :
    Packed.branch u b n k L H =
      Packed.branch u b n k L (fun a l => if a+l ≤ L.length then H a l else 0) := by
  let F := fun a l => (Packed.bump b n k H a l : ℚ) / (1:ℕ)
  have h := Packed.scheduleNat L n _ 1 (Packed.denPos hu b) hL F (Packed.bump b n k H) (by intros; rfl)
  have e := Packed.scheduleNat L n _ 1 (Packed.denPos hu b) hL F
    (Packed.bump b n k (fun a l => if a+l ≤ L.length then H a l else 0))
    (by intro a l hl; simp only [F,Packed.bump,if_pos hl])
  have eq := h.symm.trans e
  simp only [Nat.cast_one,div_one] at eq
  have hd := Packed.denPos hu b
  unfold Packed.branch
  exact_mod_cast (div_left_inj' (by positivity : (den u b:ℚ)^n ≠ 0)).mp eq

variable {ι : Type}
theorem sumBranch (hu : Width u) (hL : L.length ≤ n) (s : Finset ι)
    (F : ι → ℕ → ℕ → ℕ) (G : ℕ → ℕ → ℕ)
    (le : ∀ a l, a+l ≤ L.length → (∑ j ∈ s, F j a l) ≤ G a l) :
    (∑ j ∈ s, Packed.branch u b n k L (F j)) ≤ Packed.branch u b n k L G := by
  conv_lhs => arg 2; ext j; rw [branchTrim hu hL]
  simp only [Packed.branch,Packed.amount,Packed.bump]
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  rw [←mul_sum]
  apply Nat.mul_le_mul_left
  split
  · rw [←mul_sum,←mul_sum]
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_left
    by_cases h : j%(n+1)+j/(n+1) ≤ L.length
    · simp only [if_pos h]; exact le _ _ h
    simp [h]
  simp

#print axioms sumBranch
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
open Contacts Paths Finset Batch
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

def menu (n : ℕ) (S : Sheet) : Sheet where
  kept i w :=
    let a := w.x+w.y+w.z
    let h : (Icc a (max a (n-w.k))).Nonempty := ⟨a,mem_Icc.mpr ⟨le_rfl,le_max_left ..⟩⟩
    min (S.kept i w) ((Icc a (max a (n-w.k))).inf' h (S.other i w.k))
  other i k _ := S.other i k (n-k)

theorem menuKept (n : ℕ) (S : Sheet) (i : Bool) (w : Window) :
    (menu n S).kept i w ≤ S.kept i w := min_le_left ..

theorem menuOther (n : ℕ) (S : Sheet) (i : Bool) (w : Window) (r : ℕ)
    (lo : w.x+w.y+w.z ≤ r) (hi : r ≤ n-w.k) :
    (menu n S).kept i w ≤ S.other i w.k r := by
  refine (min_le_right ..).trans ?_
  exact inf'_le _ (mem_Icc.mpr ⟨lo,hi.trans (le_max_right ..)⟩)

theorem menuBound {n b : ℕ} {S : ℕ → Fin 4 → Sheet} {I : ℕ → Page}
    (ok : Invoices n S I) (lo : 8 ≤ b) (hi : b ≤ 10)
    {age : ℕ} {w v : Window} (h : WindowCovers n age w v) (i : Bool) :
    (∑ c : Fin 4, (menu n (S b c)).kept i w) ≤ (I b).fine i age v := by
  have e : 1 ≤ age ∧ age ≤ 3 := by rcases h.tail with h|h|h <;> omega
  rcases (ok b lo hi).1 i age v e.1 e.2 h.size with ⟨rfl,hk⟩|⟨r,hr,hm,hp⟩
  · have eq : w = v := by rcases h.tail with h|h|h <;> first | exact h.2 | omega
    subst w
    exact (sum_le_sum fun _ _ => menuKept ..).trans hk
  rw [←h.center] at hm hp
  exact (sum_le_sum fun _ _ => menuOther _ _ _ _ r (h.count.trans hr) hm).trans hp

#print axioms menuBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
