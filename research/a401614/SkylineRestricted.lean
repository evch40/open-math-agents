import SkylineTopBudget
import SkylineComparison

namespace SkylineCut
open OMA.S_oeis_a401614

def flatSky (n : ℕ) : Fin n → ℕ := fun _ => n-1

theorem flatSky_valid (n : ℕ) : Valid (flatSky n) := by
  classical
  intro i
  change deg (flatSky n) i = n-1
  rw [deg_filter_card]
  have e : (Finset.univ.filter (Sees (flatSky n) i)) = Finset.univ.erase i := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase,and_true]
    exact ⟨fun v => v.1.symm,fun ne =>
      sees_of_topSites (M := n-1) (fun _ => le_rfl) rfl rfl ne.symm⟩
  rw [e,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]

theorem flatSky_cost (n : ℕ) : (∑ i, flatSky n i) = n*(n-1) := by simp [flatSky]

private def roof3 : Fin 3 → ℕ := ![1,2,1]

private theorem roof3_visible (i j : Fin 3) : Sees roof3 i j ↔ Nat.dist i.val j.val=1 := by
  fin_cases i <;> fin_cases j <;> unfold Sees roof3 <;> decide

private theorem roof3_valid : Valid roof3 := by
  classical
  intro i
  change deg roof3 i = roof3 i
  have e : (Finset.univ.filter (Sees roof3 i)) = if i=1 then {0,2} else {1} := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,roof3_visible]
    fin_cases i <;> fin_cases j <;> decide
  rw [deg_filter_card,e]
  fin_cases i <;> decide

private theorem roof3_cost : (∑ i, roof3 i) = 4 := by decide

private theorem size_comparison (n H : ℕ) (hn : 1≤n) (len : 2*n ≤ 3*H) :
    ∃ h : Fin n → ℕ, Valid h ∧ (∑ i,h i)+2 ≤ H*H+H := by
  have mono (K : ℕ) (he : K≤H) : K*K+K ≤ H*H+H :=
    Nat.add_le_add (Nat.mul_le_mul he he) he
  by_cases small : n≤4
  · have e : n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
    rcases e with rfl|rfl|rfl|rfl
    · refine ⟨flatSky 1,flatSky_valid 1,?_⟩
      rw [flatSky_cost]
      exact (show 1*(1-1)+2 ≤ 1*1+1 by decide).trans (mono 1 (by omega))
    · refine ⟨flatSky 2,flatSky_valid 2,?_⟩
      rw [flatSky_cost]
      exact (show 2*(2-1)+2 ≤ 2*2+2 by decide).trans (mono 2 (by omega))
    · refine ⟨roof3,roof3_valid,?_⟩
      rw [roof3_cost]
      exact (show 4+2 ≤ 2*2+2 by decide).trans (mono 2 (by omega))
    · refine ⟨@twoPeak 1 0,twoPeak_valid 1 0 le_rfl,?_⟩
      change (∑ i : Fin (2*1+0+2), @twoPeak 1 0 i)+2 ≤ _
      rw [twoPeak_cost 1 0]
      exact (show 2*1*1+0*(0+1)+2*(1+0+1)+2 ≤ 3*3+3 by decide).trans (mono 3 (by omega))
  · have hn₅ : 5≤n := by omega
    by_cases big : 5≤H
    · obtain ⟨h,hh,bnd⟩ := comparison_quadratic n hn₅
      refine ⟨h,hh,?_⟩
      have sq : (2*n)*(2*n) ≤ (3*H)*(3*H) := Nat.mul_le_mul len len
      have bigsq : 5*5 ≤ H*H := Nat.mul_le_mul big big
      have numeric : n*n+n+22 ≤ 3*(H*H+H) := by nlinarith only [len,sq,big,bigsq]
      omega
    · have HH : H=4 := by omega
      have nn : n=5 ∨ n=6 := by omega
      subst H
      rcases nn with rfl|rfl
      · refine ⟨@twoPeak 1 1,twoPeak_valid 1 1 le_rfl,?_⟩
        change (∑ i : Fin (2*1+1+2), @twoPeak 1 1 i)+2 ≤ _
        rw [twoPeak_cost 1 1]
        decide
      · refine ⟨@twoPeak 1 2,twoPeak_valid 1 2 le_rfl,?_⟩
        change (∑ i : Fin (2*1+2+2), @twoPeak 1 2 i)+2 ≤ _
        rw [twoPeak_cost 1 2]
        decide

theorem all_top_of_zero_budget {n H : ℕ} (h : Fin n → ℕ) (hv : Valid h)
    (hm : ∀ i,h i≤H) (present : ∃ p, h p=H) (budget : H+1=(topSites H h).card) :
    ∀ i, h i=H := by
  classical
  obtain ⟨p,hp⟩ := present
  have zero (i : Fin n) (hi : h i=H) : degIn h i (fun j => h j<H) = 0 := by
    have eq := degree_top_split h i hm hi
    have eq' : deg h i=h i := hv i
    rw [eq',hi,←budget] at eq
    omega
  have trans (i j : Fin n) (v : Sees h i j) (hi : h i=H) : h j=H := by
    by_contra! h'
    have lo := lt_of_le_of_ne (hm j) h'
    have eq := zero i hi
    rw [degIn_filter_card] at eq
    have mem : j ∈ Finset.univ.filter (fun j => Sees h i j ∧ h j<H) := by simp [v,lo]
    have e := Finset.card_pos.mpr ⟨j,mem⟩
    omega
  let start : Fin n := ⟨0,by have := p.isLt; omega⟩
  have propagate (m : ℕ) : ∀ j : Fin n, j.val=m → (h j=H ↔ h start=H) := by
    induction m with
    | zero =>
      intro j hj
      have e : j=start := Fin.ext hj
      rw [e]
    | succ m ih =>
      intro j hj
      let i : Fin n := ⟨m,by have := j.isLt; omega⟩
      have iv : Sees h i j := sees_adjacent h (by exact hj.symm)
      exact (Iff.intro (trans j i (sees_symm iv)) (trans i j iv)).trans (ih i rfl)
  have startTop := (propagate p.val p rfl).1 hp
  intro i
  exact (propagate i.val i rfl).2 startTop

/-- A401614's exact shortening assertion, for the restricted zero/one
lower-contact budget H − number_of_global_maxima + 1 ≤ 1. -/
theorem restricted_max_contact_shortening (n : ℕ) (hn : 1≤n) (s : Fin (n+1) → ℕ)
    (hs : Valid s) (H : ℕ) (hm : ∀ i,s i≤H) (present : ∃ p,s p=H)
    (budget : H≤(topSites H s).card) :
    ∃ h : Fin n → ℕ, Valid h ∧ (∑ i,h i)+2≤∑ i,s i := by
  obtain ⟨p,hp⟩ := present
  have eq := degree_top_split s p hm hp
  have vv : deg s p=s p := hs p
  rw [vv,hp] at eq
  have cases : H=(topSites H s).card ∨ H+1=(topSites H s).card := by omega
  rcases cases with he|he
  · have cnt := index_count_bound_at_equal s hs hm ⟨p,hp⟩ he (by omega)
    obtain ⟨h,v,b⟩ := size_comparison n H hn (by omega)
    have total := (low_count_and_total_at_equal s hs hm ⟨p,hp⟩ he).2
    exact ⟨h,v,by rwa [total]⟩
  · have every := all_top_of_zero_budget s hs hm ⟨p,hp⟩ he
    have tops : topSites H s = Finset.univ := by ext i; simp [every]
    rw [tops,Finset.card_univ,Fintype.card_fin] at he
    have eqn : H=n := by omega
    have seq : s = flatSky (n+1) := by
      funext i
      simp [every,flatSky,eqn]
    refine ⟨flatSky n,flatSky_valid n,?_⟩
    rw [seq,flatSky_cost,flatSky_cost]
    have hmul := congrArg (fun q : ℕ => n*q) (show n-1+1=n by omega)
    simp only [Nat.mul_add,Nat.mul_one] at hmul
    rw [show n+1-1=n by omega]
    nlinarith only [hmul,hn]

end SkylineCut
