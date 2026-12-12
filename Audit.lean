import Std

/-! Independent finite check. Each row is stored in increasing order of degree. -/

abbrev PolynomialRow := Array Nat

/-- Fill the q-Pascal table one rectangle at a time. -/
def rectangles (maxK maxL : Nat) : Array (Array PolynomialRow) := Id.run do
  let mut table := #[Array.replicate (maxL+1) #[1]]
  for k in [1:maxK+1] do
    let mut row := #[#[1]]
    for L in [1:maxL+1] do
      let upper := table[k-1]![L]!
      let left := row[L-1]!
      let mut a := Array.mkEmpty (k*L+1)
      for j in [0:k*L+1] do
        let shifted := if j < k then 0 else left[j-k]!
        a := a.push (upper[j]?.getD 0 + shifted)
      row := row.push a
    table := table.push row
  return table

def agrees (a b : PolynomialRow) (h : Nat) : Bool := Id.run do
  let mut prev : Int := 0
  let mut falling := false
  for j in [0:a.size] do
    let sub := if j < h then 0 else b[j-h]?.getD 0
    let x := (a[j]! : Int) - sub
    if x < 0 || (falling && prev < x) then return false
    if x < prev then falling := true
    prev := x
  return true

def main : IO Unit := do
  -- For k ≥ 5, k/(k-2) ≤ 5/3 and L ≤ 115, hence B ≤ 191.
  let table := rectangles 16 191
  let mut passed := 0
  let mut exceptions := 0
  for k in [5:17] do
    let r := k-2
    for m in [80:121] do
      let L := m-k
      for B in [0:k*L/r+1] do
        let gap := k*L-r*B
        if gap % 2 != 0 then continue
        let h := gap/2
        let ok := agrees table[k]![L]! table[r]![B]! h
        if ok != (h != 1) then
          throw (IO.userError s!"Mismatch at k={k}, m={m}, B={B}, h={h}")
        if ok then passed := passed+1 else exceptions := exceptions+1
  IO.println s!"{passed+exceptions} triples, {passed} passed, {exceptions} exceptions at h=1"
  unless passed == 42594 && exceptions == 106 do
    throw (IO.userError "Unexpected enumeration totals")
