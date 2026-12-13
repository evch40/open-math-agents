import SkylineOneContact

namespace SkylineCut
open OMA.S_oeis_a401614

theorem sees_adjacent {n : ℕ} (h : Fin n → ℕ) {i j : Fin n}
    (e : i.val+1 = j.val) : Sees h i j := by
  refine ⟨fun he => by have := congrArg Fin.val he; omega, fun k hk => ?_⟩
  change (i.val < k.val ∧ k.val < j.val) ∨ (j.val < k.val ∧ k.val < i.val) at hk
  omega

theorem deg_lower_of_visible {n : ℕ} (h : Fin n → ℕ) (i : Fin n)
    (S : Finset (Fin n)) (hS : ∀ j ∈ S, Sees h i j) : S.card ≤ deg h i := by
  classical
  rw [deg_filter_card]
  apply Finset.card_le_card
  intro j hj
  simp [hS j hj]

theorem roof_ge_one {n : ℕ} (h : Fin n → ℕ) (hv : Valid h) (hn : 2 ≤ n) (i : Fin n) :
    1 ≤ h i := by
  let j : Fin n := if hi : i.val+1 < n then ⟨i.val+1,hi⟩ else ⟨i.val-1,by have := i.isLt; omega⟩
  have vis : Sees h i j := by
    dsimp only [j]
    split
    · exact sees_adjacent h rfl
    · have hi := i.isLt
      exact sees_symm (sees_adjacent h (by dsimp; omega))
  rw [← hv i]
  simpa [deg] using (deg_lower_of_visible h i {j} (fun k hk => by
    simpa only [Finset.mem_singleton.mp hk] using vis))

theorem roof_ge_two_inside {n : ℕ} (h : Fin n → ℕ) (hv : Valid h) (i : Fin n)
    (hi₁ : 0 < i.val) (hi₂ : i.val+1 < n) : 2 ≤ h i := by
  let l : Fin n := ⟨i.val-1,by have := i.isLt; omega⟩
  let r : Fin n := ⟨i.val+1,hi₂⟩
  have ne : l ≠ r := by
    intro e
    have v := congrArg Fin.val e
    change i.val-1 = i.val+1 at v
    omega
  have vl := sees_symm (sees_adjacent h (i := l) (j := i) (by dsimp [l]; omega))
  have vr := sees_adjacent h (i := i) (j := r) rfl
  have bound := deg_lower_of_visible h i {l,r} (fun k hk => by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl
    · exact vl
    · exact vr)
  rw [← hv i]
  simpa [ne,deg] using bound

theorem degree_le_interval {n : ℕ} (h : Fin n → ℕ) {a i b : Fin n}
    (ai : a ≤ i) (ib : i ≤ b)
    (hs : ∀ j, Sees h i j → a ≤ j ∧ j ≤ b) :
    deg h i ≤ b.val-a.val := by
  classical
  rw [deg_filter_card]
  have sub : (Finset.univ.filter (Sees h i)) ⊆ (Finset.Icc a b).erase i := by
    intro j hj
    have v := (Finset.mem_filter.mp hj).2
    exact Finset.mem_erase.mpr ⟨v.1.symm,Finset.mem_Icc.mpr (hs j v)⟩
  have bnd := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem (Finset.mem_Icc.2 ⟨ai,ib⟩),Fin.card_Icc] at bnd
  have ab : a.val ≤ b.val := ai.trans ib
  exact bnd.trans (by omega)

theorem lower_contact_card_le_one {n H : ℕ} (h : Fin n → ℕ) (p : Fin n)
    (hv : Valid h) (hm : ∀ k, h k ≤ H) (hp : h p = H)
    (budget : H ≤ (topSites H h).card) :
    degIn h p (fun j => h j < H) ≤ 1 := by
  have sum := degree_top_split h p hm hp
  have hvp : deg h p = h p := hv p
  rw [hvp,hp] at sum
  omega

/-- A capped low run immediately following a maximum contains only its
first vertex when every maximum has at most one lower contact. The cap is
either the array end or the immediately following maximum. -/
theorem short_low_run_after_top {n H : ℕ} (h : Fin n → ℕ) {p f j : Fin n}
    (hv : Valid h) (hm : ∀ k, h k ≤ H) (hp : h p = H)
    (budget : H ≤ (topSites H h).card)
    (hf : p.val+1 = f.val) (fj : f ≤ j)
    (hlo : ∀ k, f ≤ k → k ≤ j → h k < H)
    (cap : j.val+1=n ∨ ∃ q : Fin n, j.val+1=q.val ∧ h q=H) :
    j = f := by
  classical
  by_contra hne
  have fj' : f < j := lt_of_le_of_ne fj (fun e => hne e.symm)
  have pf : p < f := by change p.val < f.val; omega
  have pj : p < j := pf.trans fj'
  have hfl := hlo f le_rfl fj
  have hjl := hlo j fj le_rfl
  have visf := sees_adjacent h hf
  have one := lower_contact_card_le_one h p hv hm hp budget
  rw [degIn_filter_card] at one
  have no (x : Fin n) (fx : f < x) (xj : x ≤ j) : ¬ Sees h p x := by
    intro vx
    have memf : f ∈ (Finset.univ.filter fun y => Sees h p y ∧ h y < H) := by
      simp [visf,hfl]
    have memx : x ∈ (Finset.univ.filter fun y => Sees h p y ∧ h y < H) := by
      simp [vx,hlo x fx.le xj]
    exact fx.ne (Finset.card_le_one.mp one f memf x memx)
  have h1 : h f < h p := by rwa [hp]
  have n₂ : 2 ≤ n := by have := f.isLt; omega
  have hvf : deg h f = h f := hv f
  have col (x : Fin n) (v : Sees h f x) : p ≤ x := le_of_not_gt (fun xp =>
    blocked_by_maximum hm hp xp pf (Or.inr hfl) (sees_symm v))
  rcases cap with last | ⟨q,jq,hq⟩
  · have room : h f ≤ j.val-p.val := by
      rw [←hvf]
      apply degree_le_interval h pf.le fj
      intro x vx
      refine ⟨col x vx, ?_⟩
      change x.val ≤ j.val
      have := x.isLt
      omega
    have rz1 : (1 : ℤ) ≤ h f := by exact_mod_cast roof_ge_one h hv n₂ f
    have rzj : (1 : ℤ) ≤ h j := by exact_mod_cast roof_ge_one h hv n₂ j
    have plen : (h f : ℤ)-1+1 ≤ (j : ℤ)-p := by
      have pJ : p.val ≤ j.val := pj.le
      omega
    exact one_contact_obstruction h 1 hf.symm fj' no rz1 h1 plen rzj
  · have jq' : j < q := by change j.val < q.val; omega
    have fq : f < q := fj'.trans jq'
    have room : h f ≤ q.val-p.val := by
      rw [←hvf]
      apply degree_le_interval h pf.le fq.le
      intro x vx
      exact ⟨col x vx, le_of_not_gt (fun qx =>
        blocked_by_maximum hm hq fq qx (Or.inl hfl) vx)⟩
    have f₂ : 2 ≤ h f := roof_ge_two_inside h hv f (by omega)
      (by have := q.isLt; have h := f.isLt; change f.val < q.val at fq; omega)
    have j₂ : 2 ≤ h j := roof_ge_two_inside h hv j (by
      have u : f.val ≤ j.val := fj; omega) (by have := q.isLt; omega)
    have rz1 : (2 : ℤ) ≤ h f := by exact_mod_cast f₂
    have rzj : (2 : ℤ) ≤ h j := by exact_mod_cast j₂
    have plen : (h f : ℤ)-2+1 ≤ (j : ℤ)-p := by
      have pQ : p.val ≤ q.val := (pf.trans fq).le
      omega
    exact one_contact_obstruction h 2 hf.symm fj' no rz1 h1 plen rzj

end SkylineCut
