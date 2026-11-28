import Std

/-!
Executable model of Omar E. Pol's A194435 and its source A194434.
The local forking rule is given at https://oeis.org/A194270.
A stage is simultaneous. Two identical proposals place one physical stick;
two different diagonals of the same unit square cannot cross.
-/

namespace ToothpickGrowth

local instance {α β : Type} [Ord α] [Ord β] : Ord (α × β) where
  compare a b := match compare a.1 b.1 with
    | .eq => compare a.2 b.2
    | order => order

abbrev Point := Int × Int
abbrev Edge := Point × Point
structure Tip where
  point : Point
  heading : Nat
  deriving Repr

def move (p : Point) (d : Nat) : Point :=
  match d % 8 with
  | 0 => (p.1+1, p.2)
  | 1 => (p.1+1, p.2+1)
  | 2 => (p.1, p.2+1)
  | 3 => (p.1-1, p.2+1)
  | 4 => (p.1-1, p.2)
  | 5 => (p.1-1, p.2-1)
  | 6 => (p.1, p.2-1)
  | _ => (p.1+1, p.2-1)

def doubledMid (e : Edge) : Point := (e.1.1+e.2.1, e.1.2+e.2.2)

def propose (tips : List Tip) : Std.TreeMap Edge Tip := Id.run do
  let mut result : Std.TreeMap Edge Tip := ∅
  for tip in tips do
    for d in [(tip.heading+7)%8, (tip.heading+1)%8] do
      let dest := move tip.point d
      let edge := if d < 4 then (tip.point,dest) else (dest,tip.point)
      result := result.insert edge ⟨dest,d⟩
  return result

structure State where
  visited : Std.TreeSet Point
  midpoints : Std.TreeSet Point
  tips : List Tip
  born : Nat

def initial : State := Id.run do
  let origin : Point := (0,0)
  let mut visited : Std.TreeSet Point := (∅ : Std.TreeSet Point).insert origin
  let mut mids : Std.TreeSet Point := ∅
  let mut tips : List Tip := []
  for d in [1,3,5,7] do
    let p := move origin d
    visited := visited.insert p
    mids := mids.insert (doubledMid (origin,p))
    tips := ⟨p,d⟩ :: tips
  return ⟨visited,mids,tips,4⟩

def bump (counts : Std.TreeMap Point Nat) (p : Point) : Std.TreeMap Point Nat :=
  counts.insert p (counts.getD p 0 + 1)

def next (s : State) : State := Id.run do
  let candidates := (propose s.tips).toList
  let mut midCounts : Std.TreeMap Point Nat := ∅
  for (e,_) in candidates do
    midCounts := bump midCounts (doubledMid e)
  let mut arrivals : Std.TreeMap Point Nat := ∅
  let mut endpoints : List Tip := []
  let mut visited := s.visited
  let mut mids := s.midpoints
  for (e,tip) in candidates do
    let m := doubledMid e
    if !s.midpoints.contains m && midCounts.getD m 0 == 1 then
      visited := (visited.insert e.1).insert e.2
      mids := mids.insert m
      arrivals := bump arrivals tip.point
      endpoints := tip :: endpoints
  let tips := endpoints.filter fun tip =>
    !(s.visited.contains tip.point) && arrivals.getD tip.point 0 == 1
  return ⟨visited,mids,tips,endpoints.length⟩

/-- Index 0 of this auxiliary evolution is stage 1 of Pol's sequence. -/
def afterSeed : Nat → State
  | 0 => initial
  | n+1 => next (afterSeed n)

def added : Nat → Nat
  | 0 => 0
  | n+1 => (afterSeed n).born

def conjecture : Prop := ∀ k : Nat, 1 ≤ k → added (2^k+1) = 16

end ToothpickGrowth
