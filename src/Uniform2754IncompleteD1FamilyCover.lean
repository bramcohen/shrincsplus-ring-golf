import Uniform2754IncompleteD1FamilyFold

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily
open _root_.Uniform2754.D1.Fresh

open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Frame

variable {n j : ℕ} {k : Fin 3} {price : Price} {z : ℕ × ℕ} {q : Tariff n j}

def regular (p : ExactProof k price z q) :=
  ∀ t ≤ j, ∀ u, p.valid t u →
    ∀ x y b, 0 < q b x y → holds t u x y b → admissible ⟨Event.width k,0,j⟩ t u.state

theorem layerCover (p : ExactProof k price z q) (ok : regular p)
    {t : ℕ} (ht : t ≤ j+1) (u : Frame n j) (hu : p.valid t u) :
    (node q t u).charge ≤ Frame.allowance u (familyFold price ⟨Event.width k,0,j⟩ z (j+1-t) n) := by
  induction ht using Nat.decreasingInduction generalizing u with
  | self =>
    rw [Nat.sub_self]
    exact Frame.finish q u _ (p.done u hu)
  | of_succ t le ih =>
    let r : Row := ⟨Event.width k,0,j⟩
    let f := familyFold price r z (j-t) n
    have nn : ∀ s, 0 ≤ f s := familyNN _ _ _ _ _
    obtain ⟨l,valid,hit,budget⟩ := p.next t (by omega) u hu
    by_cases bad : ¬ admissible r t u.state
    · refine (Frame.cover q t u [] p.nn ?_).trans ?_
      · intro x y b pos hb
        exact False.elim (bad (ok t (by omega) _ hu x y b pos hb))
      change _ ≤ Frame.allowance u (familyFold price r z (j+1-t) n)
      unfold Frame.allowance
      rw [show j+1-t = (j-t)+1 by omega,familyFold]
      rw [show r.last-(j-t) = t from Nat.sub_sub_self (by omega : t ≤ j),if_neg bad]
      simp
    have good := not_not.mp bad
    have eq : familyFold price r z (j+1-t) n u.state = step price (atLoad r n) t f u.state := by
      rw [show j+1-t = (j-t)+1 by omega,familyFold]
      rw [show r.last-(j-t) = t from Nat.sub_sub_self (by omega : t ≤ j),
        if_pos good]
    unfold Frame.allowance
    rw [eq]
    refine (Frame.cover q t u l p.nn hit).trans (le_trans ?_ (budget f nn))
    rw [List.map_map]
    apply List.sum_le_sum
    intro v hv
    simpa only [Nat.add_sub_add_right,Function.comp_apply] using ih v (valid v hv)

theorem familyCover (p : ExactProof k price z q) (ok : regular p) :
    avg (fun x => avg (fun y => ∑ b, q b x y)) ≤
      root ⟨Event.width k,n,j⟩ (familyFold price ⟨Event.width k,0,j⟩ z (j+1) n) := by
  apply box_root
  intro o S
  have h := layerCover p ok (Nat.zero_le _) _ (p.start o S)
  rw [first_node] at h
  simpa only [Nat.sub_zero,Node.charge,rootNode,Frame.allowance,Frame.first,one_mul] using h

#print axioms familyCover
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
