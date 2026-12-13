import SkylineTwoTailWDegrees

namespace SkylineTwoTail
open OMA.S_oeis_a401614 SkylineCut

def UH (k : ℕ) : Fin (N k) := (U k).rev
def VH (k : ℕ) : Fin (N k) := (V k).rev

@[simp] theorem val_UH (k : ℕ) : (UH k).val=3*k+7 := by
  rw [UH,Fin.val_rev,val_U]; dsimp [N]; omega
@[simp] theorem val_VH (k : ℕ) : (VH k).val=3*k+6 := by
  rw [VH,Fin.val_rev,val_V]; dsimp [N]; omega

private theorem neq_of_val_neq {n : ℕ} {i j : Fin n} (hne : i.val ≠ j.val) : i ≠ j :=
  fun e => hne (congrArg Fin.val e)

set_option maxRecDepth 800 in
set_option maxHeartbeats 1200000 in
theorem core_cost (k : ℕ) :
    (∑ i : Fin (N k), roof k i) = (peak k)*(peak k)-2*peak k+16 := by
  classical
  let R : Finset (Fin (N k)) := Finset.univ.erase (C k)
  let T : Finset (Fin (N k)) := {A k,E k}
  let P : Finset (Fin (N k)) := {B k,D k}
  let W : Finset (Fin (N k)) := {U k,V k,VH k,UH k}
  have cardR : R.card=4*k+8 := by
    simp [R,Finset.card_erase_of_mem,Finset.mem_univ,N]
  have cardT : T.card=2 := by
    have ne : A k ≠ E k := neq_of_val_neq (by simp <;> omega)
    simp [T,ne]
  have cardP : P.card=2 := by
    have ne : B k ≠ D k := neq_of_val_neq (by simp)
    simp [P,ne]
  have cardW : W.card=4 := by
    have e₁ : U k ≠ V k := neq_of_val_neq (by simp)
    have e₂ : U k ≠ VH k := neq_of_val_neq (by simp <;> omega)
    have e₃ : U k ≠ UH k := neq_of_val_neq (by simp <;> omega)
    have e₄ : V k ≠ VH k := neq_of_val_neq (by simp <;> omega)
    have e₅ : V k ≠ UH k := neq_of_val_neq (by simp <;> omega)
    have e₆ : VH k ≠ UH k := neq_of_val_neq (by simp)
    simp [W,e₁,e₂,e₃,e₄,e₅,e₆]
  have weighted (i : Fin (N k)) :
      roof k i = 2 + (if i∈R then k else 0) + (if i∈T then k+5 else 0)
       + (if i∈P then k+4 else 0) + (if i∈W then 1 else 0) := by
    have eR : i∈R ↔ i.val≠2*k+4 := by
      simp only [R,Finset.mem_erase,Finset.mem_univ,and_true,ne_eq,Fin.ext_iff,val_C]
    have eT : i∈T ↔ i.val=0 ∨ i.val=4*k+8 := by
      simp only [T,Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff,val_A,val_E]
    have eP : i∈P ↔ i.val=2*k+3 ∨ i.val=2*k+5 := by
      simp only [P,Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff,val_B,val_D]
    have eW : i∈W ↔ (i.val=k+1 ∨ i.val=k+2) ∨ (i.val=3*k+6 ∨ i.val=3*k+7) := by
      simp only [W,Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff,
        val_U,val_V,val_UH,val_VH]
      tauto
    simp only [roof,eR,eT,eP,eW,top,peak]
    split_ifs <;> omega
  have RS : (∑ i : Fin (N k), if i∈R then k else 0)=(4*k+8)*k := by
    rw [←Finset.sum_filter]; simp [cardR]
  have TS : (∑ i : Fin (N k), if i∈T then k+5 else 0)=2*(k+5) := by
    rw [←Finset.sum_filter]; simp [cardT]
  have PS : (∑ i : Fin (N k), if i∈P then k+4 else 0)=2*(k+4) := by
    rw [←Finset.sum_filter]; simp [cardP]
  have WS : (∑ i : Fin (N k), if i∈W then (1:ℕ) else 0)=4 := by
    rw [←Finset.sum_filter]; simp [cardW]
  rw [Finset.sum_congr rfl (fun i _ => weighted i)]
  simp only [Finset.sum_add_distrib,RS,TS,PS,WS,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  have sub : (peak k)*(peak k)-2*peak k+2*peak k=(peak k)*(peak k) := by
    apply Nat.sub_add_cancel
    have v : 2≤peak k := by dsimp [peak]; omega
    exact Nat.mul_le_mul_right _ v
  dsimp [N,peak] at *
  nlinarith only [sub]

theorem core_length (k : ℕ) : N k = 2*peak k-3 := by dsimp [N,peak]; omega

theorem core_saves (k : ℕ) :
    (∑ i : Fin (N k), roof k i)+(6*peak k-22) = peak k*top k+3*(peak k-2) := by
  rw [core_cost]
  have e₁ : peak k*peak k-2*peak k+2*peak k=peak k*peak k := by
    apply Nat.sub_add_cancel
    exact Nat.mul_le_mul_right _ (by dsimp [peak]; omega)
  have e₂ : 6*peak k-22+22=6*peak k := by dsimp [peak]; omega
  have e₃ : peak k-2+2=peak k := by dsimp [peak]; omega
  dsimp [top,peak] at *
  nlinarith only [e₁,e₂,e₃]

/-- The core is one vertex shorter, has matching two terminal local degrees,
all internal degrees are exact, and its cost saves 6p−22 from the old core. -/
theorem core_replacement_certificate (k : ℕ) :
    N k+1=2*peak k-2 ∧
    roof k (A k)=top k ∧ roof k (E k)=top k ∧
    deg (roof k) (A k)=top k-2 ∧ deg (roof k) (E k)=top k-2 ∧
    (∀ i, A k < i → i < E k → deg (roof k) i=roof k i) ∧
    (∑ i : Fin (N k), roof k i)+(6*peak k-22)=peak k*top k+3*(peak k-2) := by
  refine ⟨?_,roof_A k,roof_E k,?_,?_,roof_core_nonterminal_exact k,core_saves k⟩
  · rw [core_length]; dsimp [peak]; omega
  · rw [degree_A]; dsimp [peak,top]; omega
  · rw [degree_E]; dsimp [peak,top]; omega

end SkylineTwoTail
