import Uniform2754ChainRepairPhysicalGreedy
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair.Hybrid
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {H : Type} [DecidableEq H] {V A : Finset H} {t : H → Ticket}
variable {s q z : ℕ} {w : Contacts.Path}
variable {d : Fin 4} {j r g : ℕ} {a : H → Contacts.Path}
abbrev Packet (H : Type) := List (H × ℕ)

def kept (s : ℕ) (d : Fin 4) (j : ℕ) (a w : Contacts.Path) :=
  inGroup a w (s+d.val) 8 j (width j) ∨ (0<j ∧ inGroup a w (s+d.val) 8 (j+1) (width j))

theorem keep {x : Contacts.Path} {u : Ticket} (h : legal s d u) (m : u.keeps s x w) :
    kept s d (depthKey u) x w := by
  have l := legalBand h
  change inGroup x w (s+u.d.val) 8 u.j u.n at m
  rw [h.1,l.2.1] at m
  rcases l.1 with e|⟨f,e⟩
  · left
    exact Eq.mp (congrArg (fun b => inGroup x w (s+d.val) 8 b (width (depthKey u))) e) m
  exact Or.inr ⟨f,Eq.mp (congrArg (fun b => inGroup x w (s+d.val) 8 b (width (depthKey u))) e) m⟩

def ticketCost (s : ℕ) (d : Fin 4) : ℕ → Packet H → ℚ
  | _,[] => 1
  | g,(_,k)::xs => min 1 ((capacity s d k:ℚ) / g) * ticketCost s d (g-capacity s d k) xs

def legalPacket (s : ℕ) (d : Fin 4) (low : ℕ) (a : H → Contacts.Path) (w : Contacts.Path) :
    ℕ → ℕ → Finset H → Packet H → Prop
  | r,g,_,[] => g=0 ∨ r=0
  | 0,_,_,_::_ => False
  | r+1,g,A,(i,k)::xs => 0<g ∧ i∉A ∧ low≤k ∧ k<cut s d ∧ kept s d k (a i) w ∧
      legalPacket s d low a w r (g-capacity s d k) (insert i A) xs

theorem packed (low r g : ℕ) (A V : Finset H) (t : H → Ticket)
    (dis : Disjoint A V) (b : g ≤ ∑ i ∈ V,(t i).credit (cut s d))
    (real : ∀ i ∈ V,legal s d (t i) ∧ (t i).keeps s (a i) w)
    (cls : ∀ i∈V,low ≤ depthKey (t i)) :
    Pays (legalPacket s d low a w r g A) (ticketCost s d g) := by
  induction r generalizing g A V with
  | zero => exact single [] (by simp [legalPacket]) (by simp [ticketCost])
  | succ r ih =>
    by_cases g0 : g=0
    · exact single [] (by simp [legalPacket,g0]) (by simp [ticketCost])
    let J := cut s d
    have p : Pays (fun i => i ∈ V) (fun i => min 1 (((t i).credit J : ℚ) / g)) := by
      refine ⟨V,fun i hi => ⟨hi,le_min zero_le_one (by positivity)⟩,?_⟩
      apply Selection.fractional
      · exact_mod_cast Nat.pos_of_ne_zero g0
      · exact fun _ _ => by positivity
      exact_mod_cast b
    have next (i) (hi : i ∈ V) :
        Pays (legalPacket s d low a w r (g-(t i).credit J) (insert i A))
          (ticketCost s d (g-(t i).credit J)) := by
      refine ih _ _ (V.erase i) ?_ ?_ (fun j hj => real j (mem_of_mem_erase hj))
        (fun j hj => cls j (mem_of_mem_erase hj))
      · rw [disjoint_insert_left]
        exact ⟨notMem_erase _ _,disjoint_of_subset_right (erase_subset ..) dis⟩
      rw [← sum_erase_add _ _ hi] at b
      exact Nat.sub_le_iff_le_add.mpr b
    refine combine p next (fun i xs => (i,depthKey (t i))::xs) ?_ ?_
    · rintro ⟨i,x⟩ ⟨j,y⟩ h
      simp at h
      rcases h with ⟨⟨rfl,_⟩,rfl⟩
      rfl
    intro i xs hi he
    have y := real i hi
    have l := legalBand y.1
    have eq : capacity s d (depthKey (t i))=(t i).credit J := l.2.2.1.symm
    refine ⟨?_,by rw [ticketCost,eq]⟩
    rw [legalPacket,eq]
    exact ⟨Nat.pos_of_ne_zero g0,disjoint_right.mp dis hi,cls i hi,l.2.2.2,keep y.1 y.2,he⟩

#print axioms packed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair.Hybrid
