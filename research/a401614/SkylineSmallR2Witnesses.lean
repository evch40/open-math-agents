import SkylineRestricted

namespace SkylineSmallR2
open OMA.S_oeis_a401614
open SkylineCut

/-- Computable check of the pinned (weak/collinear) roof line visibility convention. -/
def seesB {n : ℕ} (h : Fin n → ℕ) (i j : Fin n) : Bool :=
  decide (i ≠ j) && (List.finRange n).all fun k => decide
    ((i < k ∧ k < j ∨ j < k ∧ k < i) →
      (h k : ℤ) * |(j : ℤ)-i| ≤ (h i : ℤ) * |(j : ℤ)-k| + (h j : ℤ) * |(k : ℤ)-i|)

@[simp] theorem seesB_eq_true {n : ℕ} (h : Fin n → ℕ) (i j : Fin n) :
    seesB h i j = true ↔ Sees h i j := by
  simp only [seesB,Sees,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_finRange,true_implies]

def checkedDegree {n : ℕ} (h : Fin n → ℕ) (i : Fin n) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter (fun j => seesB h i j = true)).card

theorem checkedDegree_eq {n : ℕ} (h : Fin n → ℕ) (i : Fin n) :
    checkedDegree h i = deg h i := by
  classical
  rw [deg_filter_card]
  unfold checkedDegree
  congr 1
  ext j
  simp

def validB {n : ℕ} (h : Fin n → ℕ) : Bool :=
  (List.finRange n).all fun i => decide (checkedDegree h i = h i)

theorem validB_eq_true {n : ℕ} (h : Fin n → ℕ) : validB h = true ↔ Valid h := by
  simp only [validB,List.all_eq_true,List.mem_finRange, true_implies,
    decide_eq_true_eq,checkedDegree_eq]
  rfl

def smallSky : (n : ℕ) → Fin n → ℕ
  | 2 => ![1,1]
  | 3 => ![1,2,1]
  | 4 => ![1,2,2,1]
  | 5 => ![1,3,2,3,1]
  | 6 => ![2,2,3,3,2,2]
  | 7 => ![1,3,2,4,2,3,1]
  | 8 => ![2,2,4,2,4,2,3,1]
  | 9 => ![1,3,2,4,2,4,2,3,1]
  | 10 => ![1,3,3,2,4,4,2,3,3,1]
  | 11 => ![1,3,3,2,5,2,5,2,3,3,1]
  | 12 => ![1,3,3,2,5,2,5,2,4,2,4,1]
  | 13 => ![1,4,2,4,2,5,2,5,2,4,2,4,1]
  | 14 => ![1,3,2,6,2,4,2,5,2,5,2,4,2,2]
  | 15 => ![1,3,2,5,2,4,2,6,2,4,2,5,2,3,1]
  | 16 => ![1,3,3,2,5,2,6,2,4,2,5,2,5,2,3,1]
  | 17 => ![1,3,3,2,5,2,6,2,4,2,5,2,5,2,4,2,2]
  | 18 => ![1,4,2,4,2,6,2,4,2,6,2,4,2,5,2,4,2,2]
  | 19 => ![1,3,2,5,2,4,2,6,2,4,2,6,2,4,2,5,2,3,1]
  | 20 => ![1,3,2,5,2,4,2,6,2,4,2,6,2,4,2,5,2,4,2,2]
  | 21 => ![1,3,2,5,2,5,2,4,2,6,2,6,2,4,2,5,2,5,2,3,1]
  | 22 => ![1,3,2,5,2,5,2,4,2,6,2,6,2,4,2,5,2,5,2,4,2,2]
  | 23 => ![2,2,4,2,5,2,5,2,4,2,6,2,6,2,4,2,5,2,5,2,4,2,2]
  | 24 => ![1,4,2,4,2,6,2,4,2,7,2,4,2,6,2,4,2,6,2,5,2,3,3,1]
  | 25 => ![1,3,2,5,3,3,6,2,4,2,7,2,4,2,6,2,4,2,6,2,5,2,3,3,1]
  | 26 => ![2,2,4,2,5,3,3,6,2,4,2,7,2,4,2,6,2,4,2,6,2,5,2,3,3,1]
  | 27 => ![1,3,3,2,5,2,6,3,4,2,6,2,7,2,4,2,6,2,4,2,6,2,5,2,3,3,1]
  | _ => fun _ => 0

def smallCost : ℕ → ℕ
  | 2 => 2
  | 3 => 4
  | 4 => 6
  | 5 => 10
  | 6 => 14
  | 7 => 16
  | 8 => 20
  | 9 => 22
  | 10 => 26
  | 11 => 30
  | 12 => 34
  | 13 => 38
  | 14 => 42
  | 15 => 44
  | 16 => 48
  | 17 => 52
  | 18 => 56
  | 19 => 58
  | 20 => 62
  | 21 => 66
  | 22 => 70
  | 23 => 74
  | 24 => 78
  | 25 => 82
  | 26 => 86
  | 27 => 90
  | _ => 0

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 20000 in
theorem smallSky_valid_cost (n : ℕ) (hn : n ≤ 27) :
    Valid (smallSky n) ∧ (∑ i, smallSky n i) = smallCost n := by
  rw [←validB_eq_true]
  interval_cases n <;> decide +kernel


/-- A part is (number of lower roofs, lower bound for their total height). -/
abbrev Part := ℕ × ℕ

def tails (p d : ℕ) : List Part :=
  match d with
  | 0 => [(0,0)]
  | 1 => [(1,1)]
  | 2 => match p with
    | 2 => [(2,4)]
    | 3 => [(2,4),(3,6)]
    | 4 => [(2,4),(3,6),(4,10)]
    | 5 => [(2,4),(3,6),(5,14),(6,16)]
    | 6 => [(2,4),(6,18),(7,22),(8,24)]
    | _ => []
  | _ => []

def gaps (p d : ℕ) : List Part :=
  match d with
  | 0 => [(0,0)]
  | 1 => if 2 ≤ p then [(1,2)] else []
  | 2 => if 4 ≤ p then [(2,6),(3,8)] else if p = 3 then [(2,6)] else []
  | _ => []

def cAt (d j : ℕ) : ℕ := if j % 2 = 0 then d else 2-d

/-- First externally visible tail, internal components, and final external tail. -/
def componentOptions (p d : ℕ) : List (List Part) :=
  tails p d :: ((List.range (p-1)).map fun i => gaps p (cAt d (i+1))) ++
    [tails p (cAt d p)]

def optionSums : List (List Part) → List Part
  | [] => [(0,0)]
  | opt :: opts => opt.flatMap fun a => (optionSums opts).map fun b =>
      (a.1+b.1,a.2+b.2)

def checkedSmall (p d : ℕ) : Bool :=
  (optionSums (componentOptions p d)).all fun q =>
    decide (p + q.1 - 1 ≤ 27 ∧
      smallCost (p + q.1 - 1) + 2 ≤ p*(p+1)+q.2)

theorem checkedSmall_eq_true {p d : ℕ} (hp0 : 1 ≤ p) (hp : p ≤ 6) (hd : d ≤ 2) :
    checkedSmall p d = true := by
  interval_cases p <;> interval_cases d <;> decide +kernel

def LowerPart (opts : List Part) (x : Part) : Prop :=
  ∃ y ∈ opts, y.1 = x.1 ∧ y.2 ≤ x.2

/-- Every covered list of actual components supplies a member of the computed
Cartesian sum table with the same length and no greater cost. -/
theorem optionSums_lower {opts : List (List Part)} {parts : List Part}
    (h : List.Forall₂ LowerPart opts parts) :
    ∃ q ∈ optionSums opts, q.1 = (parts.map Prod.fst).sum ∧
      q.2 ≤ (parts.map Prod.snd).sum := by
  induction h with
  | nil => exact ⟨(0,0),by simp [optionSums],rfl,by simp⟩
  | @cons o a os as ha hs ih =>
    obtain ⟨x,hx,xe,xl⟩ := ha
    obtain ⟨y,hy,ye,yl⟩ := ih
    refine ⟨(x.1+y.1,x.2+y.2),?_,?_,?_⟩
    · exact List.mem_flatMap.2 ⟨x,hx,List.mem_map.2 ⟨y,hy,rfl⟩⟩
    · simp [xe,ye]
    · simpa using Nat.add_le_add xl yl

/-- Interface of the finite numerical certificate. The decomposition must
produce the adjacent component list, their total size/cost, and an inclusion
proof in the exact small-height gap/tail classes. No validity fact is assumed
about the witness returned here: it was checked against the pinned predicate. -/
theorem compare_of_components {p d n old : ℕ} (hp0 : 1 ≤ p) (hp : p ≤ 6)
    (hd : d ≤ 2) {parts : List Part}
    (h : List.Forall₂ LowerPart (componentOptions p d) parts)
    (hn : n = p + (parts.map Prod.fst).sum - 1)
    (hc : p*(p+1)+(parts.map Prod.snd).sum ≤ old) :
    ∃ w : Fin n → ℕ, Valid w ∧ (∑ i, w i)+2 ≤ old := by
  obtain ⟨q,hq,he,hl⟩ := optionSums_lower h
  have verified := List.all_eq_true.1 (checkedSmall_eq_true hp0 hp hd) q hq
  have tests := of_decide_eq_true verified
  have hn' : n = p + q.1 - 1 := by simpa only [he] using hn
  obtain ⟨hv,hcost⟩ := smallSky_valid_cost n (hn' ▸ tests.1)
  refine ⟨smallSky n,hv,?_⟩
  rw [hcost,hn']
  exact tests.2.trans ((Nat.add_le_add_left hl _).trans hc)

#print axioms smallSky_valid_cost
#print axioms checkedSmall_eq_true
#print axioms compare_of_components

end SkylineSmallR2

