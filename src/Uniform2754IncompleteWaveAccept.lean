import Uniform2754IncompleteWavePlan
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open _root_.Uniform2754.IncompleteSlots (Weight)
open _root_.Uniform2754.IncompleteSlots.Policy (Stock width names capacity fractional)

/-- The selected branch admits a certificate on this physical inventory. -/
inductive Accept : Plan → Stock → Prop where
  | grant (s : Stock) : Accept .grant s
  | split (s : Stock) (v : ℕ) (pos : 0 < v)
      (enough : 1 ≤ (s.map fun x => portion x.1 v * x.2).sum) :
      Accept (.fractional (s.map Prod.fst) v) s
  | take {w : Weight} {a m top : ℕ} {s : Stock} {next : ℕ → Plan}
      (fits : m ≤ a) (listed : m ≤ top) (tail : Accept (next m) s) :
      Accept (.full w top next) ((w,a)::s)

theorem acceptBranch {s : Stock} {p q : Prop} [Decidable p] [Decidable q]
    {u f : Plan} (a : Accept u s) (b : Accept f s) :
    Accept (if p then u else if q then .grant else f) s := by
  split_ifs
  · exact a
  · exact .grant _
  exact b

theorem planAccept (pen : ℚ≥0) (s : Stock) (v : ℤ) (L : ℕ)
    (order : s.Pairwise (fun r t => t.1.w ≤ r.1.w))
    (budget : _root_.Uniform2754.IncompleteSlots.Policy.names s ≤ L) (enough : v ≤ (width s : ℤ)) :
    Accept (plan pen (s.map Prod.fst) v L) s := by
  induction s generalizing v L with
  | nil =>
    simp [width] at enough
    simp only [List.map_nil,plan,if_pos enough]
    exact .grant _
  | cons r s ih =>
    obtain ⟨w,a⟩ := r
    obtain ⟨largest,tail⟩ := List.pairwise_cons.mp order
    change a + _root_.Uniform2754.IncompleteSlots.Policy.names s ≤ L at budget
    have cap := capacity ((w,a)::s) w.w (by simpa using largest)
    have can := cap.trans (Nat.mul_le_mul_left _ (show _root_.Uniform2754.IncompleteSlots.Policy.names ((w,a)::s) ≤ L from budget))
    have big : ¬ (w.w * L : ℤ) < v := by rw [←Nat.cast_mul];omega
    simp only [List.map_cons,plan,if_neg big]
    split
    · exact .grant _
    rename_i pos
    have hw : 0 < w.w := by
      by_contra! z
      rw [show w.w = 0 by omega, Nat.zero_mul] at can
      omega
    refine acceptBranch ?_ ?_
    · apply Accept.split ((w,a)::s) v.toNat (by omega)
      exact fractionQuota _ _ (by omega) ((show v.toNat ≤ min v.toNat (width ((w,a)::s))
        by omega).trans (fractional _ _))
    let m := min a ((v.toNat+w.w-1)/w.w)
    have ma : m ≤ a := min_le_left ..
    have mv : m ≤ limit w v L := by
      unfold limit
      rw [show (v+w.w-1) = ((v.toNat+w.w-1 : ℕ) : ℤ) by omega,←Int.natCast_ediv,Int.toNat_natCast]
      exact le_min (by omega) (min_le_right ..)
    have rem : v - w.w*m ≤ (width s : ℤ) := by
      change v ≤ ((w.w*a + width s : ℕ) : ℤ) at enough
      rw [←Nat.cast_mul]
      rcases _root_.Uniform2754.IncompleteSlots.Policy.select v.toNat w.w a
        (by omega) hw with e|e
      · change m = a at e
        rw [e];omega
      change v.toNat ≤ w.w*m at e
      omega
    exact .take ma mv (ih _ (L-m) tail (by omega) rem)

#print axioms planAccept
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
