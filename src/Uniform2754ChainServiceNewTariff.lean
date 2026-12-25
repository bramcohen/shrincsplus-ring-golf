import Uniform2754CallsRetry
import Uniform2753Bridge

/-! The 2753-byte signing bill. Rates, weights and retry induction use the same
definitions as Uniform2754CallsRetry. All sixteen power witnesses change here. -/
namespace Uniform2753.Service.Tariff
open Alt131 (ZR Z1 Z3)
open Uniform2754.Signing (acceptance wt build)
open Uniform2754.Calls (R rate_one)
open Uniform2753.Bridge (newSR offers)
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
set_option exponentiation.threshold 500000
set_option Elab.async false

def reserve : ℕ := 96
def fee (i : ℕ) := ([39151,40917,37500,14488,30989,34475,45337] : List ℕ).getD i 0
def hard (i : ℕ) := ([170284,174016,177984,82234] : List ℕ).getD i 0
def tree (i : ℕ) := ([570411,917683,570411,380723] : List ℕ).getD i 0
def sibC (i : ℕ) := ([1126,937,1126] : List ℕ).getD i 0
def FS (w : ℕ) := build w + reserve
def ws : List (Nat × Nat × Nat × Nat × Nat) := [(395211, 1, 11033, 16025, 1611592212739), (811229, 3, 5098, 10943, 1381148640178), (828546, 3, 7281, 13487, 1453824569221), (852727, 3, 3001, 4666, 1561749760916), (609562, 2, 3196, 5289, 1520212518273), (958600, 4, 771, 8074, 1068429489944), (607911, 2, 2878, 4819, 1512797978013), (154, 0, 8, 12159, 1000456159397), (804416, 3, 4617, 10571, 1353561979320), (1639216, 7, 54, 16199, 1002313304805), (2181741, 9, 2056, 6401, 1249369150664), (2076595, 8, 12369, 14185, 1830169718153), (1126, 0, 54, 11225, 1003340082190), (937, 0, 64, 15987, 1002778696725), (1126, 0, 54, 11225, 1003340082190), (889624, 3, 12599, 15733, 1742067909600)]
def U : List ℕ := [20331288186, 20415262711, 20499933705, 20585309870, 20671400055, 20758213255, 20845758620, 20934045453, 21023083215, 21112881531, 21203450188, 21294799145, 21386938530, 21479878651, 21573629992, 21668203224, 21763609205, 21859858984, 21956963807, 22054935123, 22153784584, 22253524051, 22354165577, 22455716847, 22557379668, 22522014250, 1000000]
def rows : List ℕ :=
  [tree 3 + fee 3, FS 16 + 1 + fee 4, FS 32 + 1 + fee 5, FS 64 + 1 + fee 6,
   tree 0 + fee 0, tree 1 + fee 1, tree 2 + fee 2, 154,
   hard 3 + offers 0 + 1, tree 0 + hard 0 + offers 1 + 1,
   tree 1 + hard 1 + offers 2 + 1, tree 2 + hard 2 + offers 3 + 1,
   sibC 0, sibC 1, sibC 2, FS 64 + 1 + hard 3]

theorem ws_ok : ws.all (fun x =>
  let d := x.2.2.2.1
  decide (0 < d ∧ 16*x.1*d ≤ (d*x.2.1 + x.2.2.1)*3744996 ∧
          2^x.2.2.1 * (10^12)^d ≤ x.2.2.2.2^d)) = true := by decide +kernel
theorem ws_n : ws.map (·.1) = rows ∧ ws.length = 16 := by decide +kernel
def z (i : Nat) : ℚ := let x := ws.getD i (0,0,0,1,0); (x.2.2.2.2 : ℚ) / 10^12 * 2^x.2.1
def Sr (l : Nat) : ℚ := newSR l / 10^10
def sib : Nat → ℚ | 3 => 1 | l => z (12+l)
def zT (l : Nat) : ℚ := z (4+l)
/-- Most calls of a failed search below layer `l`: a few-time top (layer 0; its owners are in `z 1` to `z 3`), or a tree with its leaves. -/
def zC (l : Nat) : ℚ := z (8+l)
def f (l : Nat) : ℚ := sib l * zC l * Uniform2753.Bridge.rate l
def Uq (j : Nat) : ℚ := (U.getD j 0 : ℚ) / 10^6

def avg := wt 0*z 1 + wt 1*z 2 + wt 2*z 3

def fresh (u : ℚ) := Sr 0*(Sr 1*zT 0*(Sr 2*zT 1*(Sr 3*zT 2*zT 3+f 3*u)+f 2*u)+f 1*u)+f 0*u
def reused (u : ℚ) := zC 0*(zC 1*(Sr 2*zT 1*(Sr 3*zT 2*zT 3+f 3*u)+f 2*u+sib 1*u)+sib 0*u)
def step (j : ℕ) (v u : ℚ) :=
  ZR*((1-acceptance)*v+acceptance*((j*(6/Z3) : ℚ)*v+avg*fresh u+
    (j*(6/Z3)*(6/Z1)/512 : ℚ)*(z 15*reused u)))
theorem exact_level : ∀ j < 26, step j (Uq j) (Uq (j+1)) ≤ Uq j := by decide +kernel
theorem signs : (∀ l < 4, 1 ≤ Sr l ∧ 1 ≤ zT l ∧ 1 ≤ zC l ∧ 1 ≤ sib l ∧ 0 ≤ f l) ∧
    (∀ j ≤ 26, 1 ≤ Uq j) ∧ (∀ s < 3, z (1+s) ≤ z 15) ∧
    1 ≤ ZR ∧ 0 ≤ avg ∧ 1 ≤ z 15 ∧ 1 ≤ z 0 := by decide +kernel
theorem moment_lt : z 0*ZR*Uq 0 < 2^16 := by decide +kernel
theorem row_bound (i : ℕ) (hi : i < 16) : R ^ rows.getD i 0 ≤ (z i : ℝ) := by
  have hl : i < ws.length := by rw [ws_n.2]; exact hi
  have h := List.all_eq_true.mp ws_ok (ws.getD i (0,0,0,1,0)) (by
    rw [← List.getElem_eq_getD (h := hl)]; exact List.getElem_mem hl)
  obtain ⟨hd,he,hp⟩ := of_decide_eq_true h
  have g := Alias29.Signing.grid hd he hp
  have hn : (ws.getD i (0,0,0,1,0)).1 = rows.getD i 0 := by
    rw [← ws_n.1,← List.getElem_eq_getD (h := hl),
      ← List.getElem_eq_getD (h := by rw [List.length_map];exact hl),List.getElem_map]
  rw [hn] at g
  unfold z
  push_cast
  exact g

#print axioms row_bound
#print axioms exact_level
#print axioms moment_lt
end
end Uniform2753.Service.Tariff
