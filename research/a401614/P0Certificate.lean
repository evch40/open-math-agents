import Lean.Elab.Tactic.Omega

namespace SkylineP0Certificate

structure State where
  word : List Int
  dL : Int
  dR : Int
  Llo : Int
  Lhi : Option Int
  Rlo : Int
  Rhi : Option Int
  deriving DecidableEq, Repr

def table : List State := [
  ⟨[],1,1,1,none,1,none⟩,
  ⟨[2],2,2,2,none,2,none⟩,
  ⟨[2,3],3,2,3,none,2,some 3⟩,
  ⟨[3,2],2,3,2,some 3,3,none⟩,
  ⟨[2,3,3],4,2,4,none,2,some 2⟩,
  ⟨[3,3,2],2,4,2,some 2,4,none⟩,
  ⟨[2,4,2],3,3,3,some 7,3,some 7⟩,
  ⟨[2,4,2,5,2],4,3,4,some 7,3,some 5⟩,
  ⟨[2,5,2,4,2],3,4,3,some 5,4,some 7⟩,
  ⟨[2,4,2,6,2,4,2],4,4,4,some 7,4,some 7⟩,
  ⟨[2,4,2,6,2,4,2,7,2,4,2],5,4,5,some 7,4,some 7⟩,
  ⟨[2,4,2,7,2,4,2,6,2,4,2],4,5,4,some 7,5,some 7⟩]

def ceilDiv (a b : Int) : Int := -((-a) / b)
def bounded (a : Int) (b : Option Int) : Bool := match b with
 | none => true
 | some z => decide (a ≤ z)

def upperMin (a : Option Int) (b : Int) : Option Int :=
  some (match a with | none => b | some a => min a b)

def join (u v : State) : Option State := Id.run do
  let h := u.dR + v.dL
  if h < max u.Rlo v.Llo || !(bounded h u.Rhi && bounded h v.Lhi) then return none
  let p : Int := (u.word.length : Int) + 1
  let q : Int := (v.word.length : Int) + 1
  let word := u.word ++ [h] ++ v.word
  let m := word.length + 1
  let Llo := u.word.zipIdx.foldl (fun a (z,j) =>
    let i : Int := (j : Int)+1
    max a (ceilDiv (p*z-i*h) (p-i))) (max u.Llo (u.dL+1))
  let Rlo := v.word.zipIdx.foldl (fun a (z,k) =>
    let j : Int := (k : Int)+1
    max a (ceilDiv (q*z-(q-j)*h) j)) (max v.Rlo (v.dR+1))
  let Lhi := v.word.zipIdx.foldl (fun a (z,k) =>
    let j : Int := (k : Int)+1
    upperMin a (ceilDiv (j*h-p*(z-h)) j - 1)) u.Lhi
  let mv : Int := m
  let Rhi := u.word.zipIdx.foldl (fun a (z,k) =>
    let i := k+1
    let iv : Int := i
    let bound := fun r : Nat =>
      let j := i+1+r
      let jv : Int := j
      ceilDiv ((mv-iv)*word[j-1]!- (mv-jv)*z) (jv-iv)
    let threshold := (List.range (m-i-1)).foldl (fun a r => max a (bound r)) (bound 0)
    upperMin a (threshold-1)) v.Rhi
  if !(bounded Llo Lhi && bounded Rlo Rhi) then return none
  match Lhi,Rhi with
  | some a,some b => if q*a+p*b < (p+q)*h then return none
  | _,_ => pure ()
  return some ⟨word,u.dL+1,v.dR+1,Llo,Lhi,Rlo,Rhi⟩

def closed : Bool := table.all (fun u => table.all (fun v =>
  match join u v with | none => true | some w => table.contains w))

def goodCount : Nat :=
  (table.flatMap (fun u => table.filterMap (join u))).length

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem certificate : closed = true ∧ goodCount = 11 := by decide

#print axioms certificate

end SkylineP0Certificate
