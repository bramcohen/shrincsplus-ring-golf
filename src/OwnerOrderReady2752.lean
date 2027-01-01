import SignLogOwnerOrdered2752

open ShrincsGolf RiscvZkvm.Rv64
open Alias29.Shortage (Ans)
open Alias29.SearchCost (lost)
open Uniform2752.CountScreen (newCT)
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer (Tree query)
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Callback (Back Veto Done Resume status)
open Alias29.U2752.SignerLog (image)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Alias29.U2752.LogCap.OwnerPass

set_option autoImplicit false

theorem Ready2752.OwnerOrder.checked
  {ι : Type} {h : Hash} {l : Tree}
    {c : Fin (newCT 0)} {f : ι → Ans} {xs : List ι} {s : MachineState}
    (I : MachineState → List ι → Prop)
    (step : ∀ v x ys, I v (x::ys) → pad v < 14 →
      (x::ys).length ≤ slots v → Wins c f (x::ys) v →
      ∃ u i, Prefix image h ownerStop v u i ∧
        pad u = pad v ∧ slots u = slots v ∧ Ready l u ∧
        (u.getMem 0x18f0).toNat = c.val ∧ h (query u) = f x ∧
        (status u (h (query u)) = 1 → ¬ Veto u) ∧
        ∀ t, Done l u t (h (query u)) → Resume l u t → I t ys)
    (init : I s xs) (small : pad s < 14)
    (size : xs.length ≤ slots s) (win : Wins c f xs s) :
    ∃ t n, Prefix image h ownerStop s t n ∧ Back l t 1 := by
  induction xs generalizing s with
  | nil => simp [Wins, lost] at win
  | cons x ys ih =>
    obtain ⟨u, i, pre, eq, credit, ready, carry, answer, safe, post⟩ :=
      step s x ys init small size win
    have ok : Wins c f (x::ys) u := by unfold Wins; rw [eq]; exact win
    have capu : (x::ys).length ≤ slots u := by rw [credit]; exact size
    obtain ⟨t, j, path, _, done⟩ := ready.execute carry (eq.trans_lt small) answer ok
    rcases winning done carry (eq.trans_lt small) safe capu answer ok with
      yes | ⟨go, cap, room, rest⟩
    · obtain ⟨st1, nveto⟩ := done.selected_iff.mp yes
      cases done.exit with
      | stop four _ => exact absurd (four.symm.trans st1) (by decide)
      | last no _ _ => exact absurd (no.symm.trans st1) (by decide)
      | resume no _ _ => exact absurd (no.symm.trans st1) (by decide)
      | veto _ bad _ => exact absurd bad nveto
      | select _ _ back _ => exact ⟨t, _, pre.trans path, back⟩
    · obtain ⟨z, k, tail, back⟩ := ih (post t done go) room cap rest
      exact ⟨z, _, (pre.trans path).trans tail, back⟩

#print axioms Ready2752.OwnerOrder.checked
