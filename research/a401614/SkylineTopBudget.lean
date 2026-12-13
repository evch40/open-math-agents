import SkylineNoAdjacent

namespace SkylineCut
open OMA.S_oeis_a401614

theorem low_low_not_visible {n H : ℕ} (h : Fin n → ℕ) (hm : ∀ i, h i ≤ H)
    (nadj : ∀ {i j : Fin n}, i.val+1=j.val → h i<H → h j<H → False)
    {i j : Fin n} (hi : h i<H) (hj : h j<H) : ¬ Sees h i j := by
  have forward {u v : Fin n} (uv : u<v) (hu : h u<H) (hv : h v<H) : ¬ Sees h u v := by
    have ult : u.val<v.val := uv
    by_cases adj : u.val+1=v.val
    · exact fun _ => nadj adj hu hv
    let k : Fin n := ⟨u.val+1,by have := v.isLt; omega⟩
    have uk : u<k := by change u.val<u.val+1; omega
    have kv : k<v := by change u.val+1<v.val; omega
    have tk : h k=H := by
      have hk : h k≤H := hm k
      by_contra! ne
      have hkl : h k<H := lt_of_le_of_ne hk ne
      exact nadj (i:=u) (j:=k) rfl hu hkl
    exact blocked_by_maximum hm tk uk kv (Or.inl hu)
  intro v
  rcases lt_or_gt_of_ne v.1 with ij|ji
  · exact forward ij hi hj v
  · exact forward ji hj hi (sees_symm v)

private theorem degree_as_sum {n : ℕ} (h : Fin n → ℕ) (i : Fin n)
    [DecidablePred (Sees h i)] : deg h i = ∑ j, if Sees h i j then 1 else 0 := by
  rw [deg_filter_card]
  simp

private theorem degIn_as_sum {n : ℕ} (h : Fin n → ℕ) (i : Fin n) (P : Fin n → Prop)
    [DecidablePred (fun j => Sees h i j ∧ P j)] :
    degIn h i P = ∑ j, if Sees h i j ∧ P j then 1 else 0 := by
  rw [degIn_filter_card]
  simp

theorem low_sum_eq_top_contacts {n H : ℕ} (h : Fin n → ℕ) (hv : Valid h) (hm : ∀ i, h i≤H)
    (nadj : ∀ {i j : Fin n}, i.val+1=j.val → h i<H → h j<H → False) :
    (∑ j : Fin n, if h j<H then h j else 0) =
      ∑ i : Fin n, if h i=H then degIn h i (fun j => h j<H) else 0 := by
  classical
  let E (i j : Fin n) : ℕ := if h i=H ∧ h j<H ∧ Sees h i j then 1 else 0
  have rows (i : Fin n) : (∑ j, E i j) = if h i=H then degIn h i (fun j => h j<H) else 0 := by
    by_cases e : h i=H
    · simp only [e,if_true,degIn_as_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [E,e,true_and,and_comm]
    · simp [E,e]
  have cols (j : Fin n) : (∑ i, E i j) = if h j<H then h j else 0 := by
    by_cases e : h j<H
    · have hj : deg h j = h j := hv j
      rw [if_pos e,←hj,degree_as_sum]
      apply Finset.sum_congr rfl
      intro i _
      have iff : h i=H ∧ h j<H ∧ Sees h i j ↔ Sees h j i := by
        refine ⟨fun x => sees_symm x.2.2,fun vis => ⟨?_,e,sees_symm vis⟩⟩
        by_contra! hn
        have low : h i<H := lt_of_le_of_ne (hm i) hn
        exact low_low_not_visible h hm nadj e low vis
      simp only [E,iff]
    · simp [E,e]
  simp_rw [←cols,←rows]
  exact Finset.sum_comm

theorem top_budget_exhausted {n H : ℕ} (h : Fin n → ℕ) (hv : Valid h)
    (hm : ∀ k, h k ≤ H) (he : H = (topSites H h).card) (p : Fin n) (hp : h p=H) :
    degIn h p (fun j => h j<H) = 1 := by
  have e := degree_top_split h p hm hp
  have eh : deg h p = h p := hv p
  rw [eh,hp,←he] at e
  have pos : 0 < (topSites H h).card := Finset.card_pos.mpr ⟨p,(mem_topSites h p).2 hp⟩
  omega

theorem low_count_and_total_at_equal {n H : ℕ} (h : Fin n → ℕ)
    (hv : Valid h) (hm : ∀ i,h i≤H) (present : ∃ p, h p=H)
    (he : H = (topSites H h).card) :
    (∑ i : Fin n, if h i<H then h i else 0) = H ∧
    (∑ i : Fin n,h i) = H*H+H := by
  classical
  have low := low_sum_eq_top_contacts h hv hm
    (fun {_ _} adj hl hr => no_adjacent_lows h hv hm he.le present adj hl hr)
  have eq : (∑ i : Fin n, if h i=H then degIn h i (fun j => h j<H) else 0) = H := by
    calc
      _ = ∑ i : Fin n, if h i=H then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases e : h i=H
        · simp [e,top_budget_exhausted h hv hm he i e]
        · simp [e]
      _ = (topSites H h).card := by simp [topSites]
      _ = H := he.symm
  rw [eq] at low
  refine ⟨low,?_⟩
  have split (i : Fin n) : h i = (if h i=H then H else 0) + (if h i<H then h i else 0) := by
    have hi := hm i
    rcases lt_or_eq_of_le hi with e|e
    · simp [e,e.ne]
    · simp [e]
  have tops : (∑ i : Fin n, if h i=H then H else 0) = H*H := by
    rw [← Finset.sum_filter]
    change (∑ _i ∈ topSites H h, H) = H*H
    simp [←he]
  calc
    _ = (∑ i : Fin n, if h i=H then H else 0) +
        (∑ i : Fin n, if h i<H then h i else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => split i)
    _ = _ := by rw [tops,low]

private theorem endpoint_indicator_bound {n : ℕ} (S : Finset (Fin n)) (v : ℕ) :
    (∑ i ∈ S, if i.val=v then 1 else (0:ℕ)) ≤ 1 := by
  classical
  rw [← Finset.sum_filter]
  have hc : (S.filter fun i => i.val=v).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact Fin.ext ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
  simpa using hc

theorem index_count_bound_at_equal {n H : ℕ} (h : Fin n → ℕ)
    (hv : Valid h) (hm : ∀ i,h i≤H) (present : ∃ p, h p=H)
    (he : H = (topSites H h).card) (hn : 2≤n) : 2*(n-1) ≤ 3*H := by
  classical
  obtain ⟨low,_⟩ := low_count_and_total_at_equal h hv hm present he
  let S : Finset (Fin n) := Finset.univ.filter fun i => h i<H
  have sup : S.card + H = n := by
    have eq : (Finset.univ.filter fun i : Fin n => ¬ h i<H) = topSites H h := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_topSites]
      have hi := hm i
      omega
    have a := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (fun i => h i<H)
    rw [eq,←he] at a
    simpa [S] using a
  have endpoints (i : Fin n) : 2 ≤ h i + (if i.val=0 then 1 else 0)
      + (if i.val=n-1 then 1 else 0) := by
    by_cases first : i.val=0
    · have a := roof_ge_one h hv hn i
      simp [first]
      omega
    · by_cases last : i.val=n-1
      · have a := roof_ge_one h hv hn i
        simp [last,first]
        omega
      · have a := roof_ge_two_inside h hv i (by omega) (by have := i.isLt; omega)
        simpa [first,last] using a
  have sum := Finset.sum_le_sum (s:=S) (fun i _ => endpoints i)
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib] at sum
  have sl : (∑ i ∈ S,h i) = H := by
    rw [Finset.sum_filter]
    exact low
  rw [sl] at sum
  have l := endpoint_indicator_bound S 0
  have r := endpoint_indicator_bound S (n-1)
  have s₂ : 2*S.card ≤ H
      + (∑ i ∈ S, if i.val=0 then 1 else 0)
      + (∑ i ∈ S, if i.val=n-1 then 1 else 0) := by
    rw [Nat.mul_comm 2 S.card]
    exact sum
  have bound : 2*S.card ≤ H+2 := s₂.trans (by omega)
  have reduced : 2*(S.card+H-1) ≤ 3*H := by omega
  simpa only [sup] using reduced

end SkylineCut
