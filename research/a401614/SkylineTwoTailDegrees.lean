import SkylineTwoTailEdges

namespace SkylineTwoTail
open OMA.S_oeis_a401614 SkylineCut

def firstW (k : ℕ) : Fin (N k) := ⟨1,by dsimp [N]; omega⟩
def lastW (k : ℕ) : Fin (N k) := ⟨2*k+2,by dsimp [N]; omega⟩
@[simp] theorem val_firstW (k : ℕ) : (firstW k).val=1 := rfl
@[simp] theorem val_lastW (k : ℕ) : (lastW k).val=2*k+2 := rfl

theorem refl_W {k : ℕ} {j : Fin (N k)} (dj : D k < j) (je : j < E k) :
    LeftW k j.rev := by
  have jl : 2*k+5 < j.val := dj
  have jr : j.val < 4*k+8 := je
  simp [LeftW,Fin.val_rev,N]
  omega

theorem C_not_before_B (k : ℕ) {j : Fin (N k)} (jb : j < B k) :
    ¬ Sees (roof k) (C k) j := by
  intro v
  have dj : D k < j.rev := by rw [←rev_B]; exact Fin.rev_lt_rev.mpr jb
  have e := (roof_sees_reflect k (C k) j).2 v
  rw [rev_C] at e
  exact C_not_after_D k dj e

theorem A_not_right_W (k : ℕ) {j : Fin (N k)} (dj : D k < j) (je : j < E k) :
    ¬ Sees (roof k) (A k) j := by
  intro v
  have w := (roof_sees_reflect k (A k) j).2 v
  rw [rev_A] at w
  apply W_not_after_B k (refl_W dj je) (show B k < E k by change 2*k+3 < 4*k+8; omega)
  exact sees_symm w

private theorem degree_from_set {n : ℕ} (h : Fin n → ℕ) (i : Fin n) (S : Finset (Fin n))
    (hi : i ∈ S) (vis : ∀ j, Sees h i j ↔ j ∈ S ∧ j ≠ i) :
    deg h i = S.card - 1 := by
  classical
  have e : (Finset.univ.filter (Sees h i)) = S.erase i := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase, vis, and_comm]
  rw [deg_filter_card,e,Finset.card_erase_of_mem hi]

theorem degree_A (k : ℕ) : deg (roof k) (A k) = peak k-1 := by
  classical
  let S := insert (E k) (insert (D k) (Finset.Iic (B k)))
  have ab : A k ≤ B k := by change 0 ≤ 2*k+3; omega
  have hA : A k ∈ S := by simp [S,ab]
  have ec := degree_from_set (roof k) (A k) S hA (by
    intro j
    have jm : j.val < 4*k+9 := j.isLt
    constructor
    · intro vis
      refine ⟨?_,vis.1.symm⟩
      simp only [S,Finset.mem_insert,Finset.mem_Iic]
      by_cases e : j=E k
      · exact Or.inl e
      by_cases d : j=D k
      · exact Or.inr (Or.inl d)
      right; right
      by_contra! bj
      have bv : 2*k+3 < j.val := bj
      have e' : j.val ≠ 4*k+8 := fun u => e (Fin.ext u)
      have d' : j.val ≠ 2*k+5 := fun u => d (Fin.ext u)
      by_cases c : j=C k
      · subst j
        exact C_not_before_B k (show A k < B k by change 0 < 2*k+3; omega) (sees_symm vis)
      · have c' : j.val ≠ 2*k+4 := fun u => c (Fin.ext u)
        have dj : D k < j := by change 2*k+5 < j.val; omega
        have je : j < E k := by change j.val < 4*k+8; omega
        exact A_not_right_W k dj je vis
    · rintro ⟨h,ne⟩
      simp only [S,Finset.mem_insert,Finset.mem_Iic] at h
      rcases h with rfl|rfl|jb
      · exact A_sees_E k
      · exact A_sees_D k
      · rcases lt_or_eq_of_le jb with e|rfl
        · have j0 : 0 < j.val := by
            have nv : j.val ≠ 0 := fun f => ne (Fin.ext f)
            omega
          exact A_sees_W k ⟨j0,e⟩
        · exact A_sees_B k)
  rw [ec]
  simp only [S]
  rw [Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,Fin.card_Iic]
  · dsimp [peak]
  · simp; change 2*k+3 < 2*k+5; omega
  · simp only [Finset.mem_insert,Finset.mem_Iic,not_or]
    refine ⟨?_,not_le_of_gt ?_⟩
    · intro e
      have v := congrArg Fin.val e
      simp at v
      omega
    · change 2*k+3 < 4*k+8
      omega

theorem degree_B (k : ℕ) : deg (roof k) (B k) = peak k := by
  classical
  let S := insert (E k) (Finset.Iic (D k))
  have bd : B k ≤ D k := by change 2*k+3 ≤ 2*k+5; omega
  have hB : B k ∈ S := by simp [S,bd]
  have ec := degree_from_set (roof k) (B k) S hB (by
    intro j
    have jm : j.val < 4*k+9 := j.isLt
    constructor
    · intro vis
      refine ⟨?_,vis.1.symm⟩
      simp only [S,Finset.mem_insert,Finset.mem_Iic]
      by_cases e : j=E k
      · exact Or.inl e
      right
      by_contra! dj
      have e' : j.val ≠ 4*k+8 := fun u => e (Fin.ext u)
      have je : j < E k := by change j.val < 4*k+8; omega
      exact B_not_right_W k dj je vis
    · rintro ⟨h,ne⟩
      simp only [S,Finset.mem_insert,Finset.mem_Iic] at h
      rcases h with rfl|jd
      · exact B_sees_E k
      · rcases lt_or_gt_of_ne ne with jb|bj
        · by_cases az : j=A k
          · subst j; exact sees_symm (A_sees_B k)
          · have j0 : 0 < j.val := by
              have nv : j.val ≠ 0 := fun f => az (Fin.ext f)
              omega
            exact B_sees_W k ⟨j0,jb⟩
        · have b' : 2*k+3 < j.val := bj
          have d' : j.val ≤ 2*k+5 := jd
          have q : j.val=2*k+4 ∨ j.val=2*k+5 := by omega
          rcases q with q|q
          · have e : j=C k := Fin.ext q; subst j; exact B_sees_C k
          · have e : j=D k := Fin.ext q; subst j; exact B_sees_D k)
  rw [ec]
  simp only [S]
  rw [Finset.card_insert_of_notMem,Fin.card_Iic]
  · dsimp [peak]
  · simp; change 2*k+5 < 4*k+8; omega

theorem degree_C (k : ℕ) : deg (roof k) (C k) = 2 := by
  classical
  let S : Finset (Fin (N k)) := {B k,C k,D k}
  have hC : C k ∈ S := by simp [S]
  have ec := degree_from_set (roof k) (C k) S hC (by
    intro j
    constructor
    · intro vis
      refine ⟨?_,vis.1.symm⟩
      simp only [S,Finset.mem_insert,Finset.mem_singleton]
      by_cases b : j=B k
      · exact Or.inl b
      by_cases d : j=D k
      · exact Or.inr (Or.inr d)
      have nv : j.val ≠ 2*k+3 := fun e => b (Fin.ext e)
      have nc : j.val ≠ 2*k+4 := fun e => vis.1.symm (Fin.ext e)
      have nd : j.val ≠ 2*k+5 := fun e => d (Fin.ext e)
      have e : j < B k ∨ D k < j := by
        change j.val < 2*k+3 ∨ 2*k+5 < j.val
        omega
      exact (e.elim (fun l => C_not_before_B k l vis) (fun r => C_not_after_D k r vis)).elim
    · rintro ⟨s,ne⟩
      simp only [S,Finset.mem_insert,Finset.mem_singleton] at s
      rcases s with rfl|rfl|rfl
      · exact sees_symm (B_sees_C k)
      · contradiction
      · exact C_sees_D k)
  rw [ec]
  have e₁ : B k ≠ C k := fun e => by have h:=congrArg Fin.val e; simp at h
  have e₂ : B k ≠ D k := fun e => by have h:=congrArg Fin.val e; simp at h
  have e₃ : C k ≠ D k := fun e => by have h:=congrArg Fin.val e; simp at h
  simp [S,e₁,e₂,e₃]

theorem degree_reflect (k : ℕ) (i : Fin (N k)) : deg (roof k) i.rev=deg (roof k) i := by
  apply Nat.card_congr
  exact
    { toFun := fun j => ⟨j.val.rev,by
        have e := (roof_sees_reflect k i j.val.rev).1
        apply e
        simpa only [Fin.rev_rev] using j.property⟩
      invFun := fun j => ⟨j.val.rev,(roof_sees_reflect k i j.val).2 j.property⟩
      left_inv := fun j => Subtype.ext (Fin.rev_rev j.val)
      right_inv := fun j => Subtype.ext (Fin.rev_rev j.val) }

theorem degree_D (k : ℕ) : deg (roof k) (D k) = peak k := by
  rw [← rev_B,degree_reflect,degree_B]
theorem degree_E (k : ℕ) : deg (roof k) (E k) = peak k-1 := by
  rw [← rev_A,degree_reflect,degree_A]

end SkylineTwoTail
