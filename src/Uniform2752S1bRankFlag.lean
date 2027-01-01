import Uniform2752RankFlag

/-! Generalize `Uniform2752RankFlag` block-1 (`z = 1`) polynomial and leaf table
to widths `k = 0` (`u = 16`, support `{3}`) and `k = 2` (`u = 64`, support `{1, 2, 3}`). -/
namespace Uniform2752S1bRankFlag
open Uniform2752RankFlag
set_option autoImplicit false

def polynomial1W (w : Nat) (forced : Option Nat) (c m : Nat) (p : Profile) : Nat :=
  (List.range p.labels.length).foldl (fun acc i =>
    let x := p.data >>> (172 * i)
    let free :=
      if w = 0 then factor x 4
      else if w = 1 then factor x 3 + factor x 4
      else factor x 2 + factor x 3 + factor x 4
    let req := match forced with
      | none => 1
      | some r => factor x (r + 1)
    acc + x % 4096 * (factor x 0) ^ c * free ^ m * req) 0

def table1W (w : Nat) (forced : Option Nat) : Nat → Nat :=
  let profiles := (Array.range 16).map (build 1)
  let N := (book 1).1
  let H := 13
  let d := forced.isSome.toNat
  let M := 15 - d
  fun i : Nat =>
    let c := i / M
    let m := i % M
    let width := max 8 (62 - 3 * c - 2 * m) + 8
    let den := N * (16 * N) ^ (c + m + d) * 4096 ^ m * Nat.factorial m
    Uniform2752LawRebuild.leaf (profiles.map (polynomial1W w forced c m)) den H width

#print axioms polynomial1W
#print axioms table1W
end Uniform2752S1bRankFlag
